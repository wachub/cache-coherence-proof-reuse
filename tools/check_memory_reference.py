"""Independent reference-model litmus controls and macro sequentialization.

The litmus cases have explicit fixed actor/event schedules, not an
exhaustive enumeration of all schedules. Both allowed witnesses and
forbidden configurations exercise the independent reference semantics.
"""
import argparse,hashlib,json
from pathlib import Path
from collections import Counter
import architectural_memory_reference as F
from verify_integrated_totality import inst
from parameterized_progress import z3_eval

def static_declarations():
    return '\n'.join(
        [f'(declare-const {k} Int)' for k in ('N','L','Q','P','G')]+
        ['(declare-const pso Bool)',f'(declare-const trap_vector {F.INTS})']+
        [f'(declare-const prog_{k} {F.ROWS})' for k in F.PROGRAM])
def mapped(k,t):return F.state_name(k)+f'_t{t}'
def at_time(expr,t,tn=None):
    m={F.state_name(k):mapped(k,t) for k in F.FIELDS}
    if tn is not None:m.update({F.state_name(k,True):mapped(k,tn) for k in F.FIELDS})
    return inst(expr,m)
def macro_goals():
    # Construct the intermediate state for a publication followed by a
    # local instruction. The pub and instruction guards/effects must hold
    # separately for arbitrary valid core, line, and queue position.
    decl=(static_declarations()+'\n'+F.declarations()+'\n'+'\n'.join(
        f'(declare-const {F.state_name(k,True)} {ty})' for k,ty in F.FIELDS.items())+'\n'+
        '\n'.join(f'(declare-const {k} Int)' for k in ('u','c','ell','ref_pos','ref_pub_slot','ref_load_slot')))
    ctx=F.A(*(f'(>= {k} 1)' for k in ('N','L','Q','P','G')),
        F.domain('u','N'),F.domain('c','N'),F.domain('ell','L'),F.wellformed('u'),F.wellformed('c'))
    mid={k:F.state_name(k) for k in F.FIELDS}
    slot='ref_pub_slot'
    mid['memory']=F.put(mid['memory'],F.cell('addresses',slot),F.cell('values',slot))
    mid['size']=F.put(mid['size'],'u',F.sub(F.row('size'),'1'))
    for k in ('addresses','values'):
        row=f'(lambda ((mid_j Int)) {F.J(f"(>= mid_j {slot})",F.cell(k,F.add("mid_j","1")),F.cell(k,"mid_j"))})'
        mid[k]=F.put(mid[k],'u',row)
    from_pre={F.state_name(k,True):v for k,v in mid.items()}
    from_mid={F.state_name(k):v for k,v in mid.items()}
    pub,_=F.step('stutter',True)
    yield 'macro/intermediate_wellformed',decl,F.A(ctx,pub['guard'],
        F.N(inst(F.wellformed('c'),from_mid))),'unsat'
    for ins in F.LOCAL:
        macro,_=F.step(ins,True);pub,_=F.step('stutter',True);local,_=F.step(ins,False)
        pre=F.A(ctx,*macro.values())
        yield 'macro/'+ins+'/publication',decl,F.A(pre,F.N(inst(F.A(*pub.values()),from_pre))),'unsat'
        yield 'macro/'+ins+'/instruction',decl,F.A(pre,F.N(inst(F.A(*local.values()),from_mid))),'unsat'

def instr(op,ra=0,rb=0,rc=0,rd=0,imm=0):
    return (op,ra,rb,rc,rd,imm)
def setvalue(v,reg=1):return instr(5,rd=reg,imm=v)
def store(a,reg=1):return instr(2,rb=reg,imm=a)
def load(a,reg=2):return instr(1,rd=reg,imm=a)
def cas(a=0):return instr(3,rb=0,rc=1,rd=2,imm=a)
def fence():return instr(4)
def ret(c,kind,j=0):return (c,kind,False,j)
def pub(c,j=0):return (c,'stutter',True,j)
def r(c,reg):return F.cell('regs',str(reg),str(c))
def n(x):return str(x)
def eq(a,b):return F.E(a,n(b))
def litmus(name,programs,schedule,post,pso,expect,trap=0):
    cores=len(programs);lines=2;size=2;regs=4
    decl=static_declarations()+'\n'+'\n'.join(F.declarations(f'_t{t}') for t in range(len(schedule)+1))
    forms=[F.A(eq('N',cores),eq('L',lines),eq('Q',size),eq('G',regs),
                eq('P',max(len(p) for p in programs)), 'pso' if pso else F.N('pso'))]
    for c,prog in enumerate(programs):
        forms.append(eq(F.at('trap_vector',n(c)),trap))
        for pc,ins in enumerate(prog):
            for k,v in zip(F.PROGRAM,ins):forms.append(eq(F.at(F.at('prog_'+k,n(c)),n(pc)),v))
        for l in range(lines):forms.append(at_time(F.initial(n(c),n(l)),0))
    # Pointwise universal clauses enumerated only for these small control
    # cases. Full symbolic proof never uses these finite domains.
    for t,(actor,kind,publish,j) in enumerate(schedule):
        for c in range(cores):
            for l in range(lines):
                for pos in range(size):
                    obs,_=F.step(kind,publish,n(j),n(j),n(actor),n(c),n(l),n(pos))
                    forms.append(at_time(F.A(*obs.values()),t,t+1))
    forms.append(at_time(post,len(schedule)))
    return 'litmus/'+name,decl,F.A(*forms),expect

def litmus_goals():
    # Store buffering: both reads zero is intentionally allowed by TSO/PSO.
    sb=[[setvalue(1),store(0),load(1)],[setvalue(1),store(1),load(0)]]
    s=[ret(0,'alu'),ret(1,'alu'),ret(0,'store'),ret(1,'store'),ret(0,'load_memory'),ret(1,'load_memory')]
    bothzero=F.A(eq(r(0,2),0),eq(r(1,2),0))
    yield litmus('TSO_store_buffering_allowed',sb,s,bothzero,False,'sat')
    yield litmus('PSO_store_buffering_allowed',sb,s,bothzero,True,'sat')
    # Two different addresses: flag may publish first only with PSO.
    mp=[[setvalue(1),store(0),store(1)],[load(1),load(0,3)]]
    s=[ret(0,'alu'),ret(0,'store'),ret(0,'store'),pub(0,1),ret(1,'load_memory'),ret(1,'load_memory')]
    stale=F.A(eq(r(1,2),1),eq(r(1,3),0))
    yield litmus('PSO_unfenced_message_passing_allowed',mp,s,stale,True,'sat')
    yield litmus('TSO_unfenced_reordered_publication_rejected',mp,s,stale,False,'unsat')
    mpf=[[setvalue(1),store(0),fence(),store(1)],[load(1),fence(),load(0,3)]]
    proper=[ret(0,'alu'),ret(0,'store'),pub(0),ret(0,'fence'),ret(0,'store'),pub(0),
            ret(1,'load_memory'),ret(1,'fence'),ret(1,'load_memory')]
    yield litmus('PSO_fenced_message_passing_correct',mpf,proper,F.A(eq(r(1,2),1),eq(r(1,3),1)),True,'sat')
    yield litmus('PSO_fenced_message_passing_stale_rejected',mpf,proper,stale,True,'unsat')
    yield litmus('PSO_fence_cannot_pass_older_store',mpf,[ret(0,'alu'),ret(0,'store'),ret(0,'fence')],'true',True,'unsat')
    # Same-address FIFO publication and youngest own-write forwarding.
    own=[[setvalue(1),store(0),setvalue(2),store(0),load(0)]]
    before=[ret(0,'alu'),ret(0,'store'),ret(0,'alu'),ret(0,'store')]
    yield litmus('PSO_youngest_forwarding',own,before+[ret(0,'load_buffer',1)],eq(r(0,2),2),True,'sat')
    yield litmus('PSO_older_forwarding_rejected',own,before+[ret(0,'load_buffer',0)],'true',True,'unsat')
    yield litmus('PSO_same_address_reorder_rejected',own,before+[pub(0,1)],'true',True,'unsat')
    yield litmus('PSO_same_address_FIFO',own,before+[pub(0),pub(0)],eq(F.mem('0'),2),True,'sat')
    # A CAS observes reference memory and atomically updates it if equal.
    cp=[[setvalue(1),cas()],[setvalue(1),cas()]]
    cs=[ret(0,'alu'),ret(1,'alu'),ret(0,'cas'),ret(1,'cas')]
    correct=F.A(F.row('flag','0'),F.N(F.row('flag','1')),eq(r(0,2),0),eq(r(1,2),1),eq(F.mem('0'),1))
    yield litmus('CAS_unique_success',cp,cs,correct,True,'sat')
    yield litmus('CAS_double_success_rejected',cp,cs,F.A(F.row('flag','0'),F.row('flag','1')),True,'unsat')
    # Invalid address trap: prior committed store remains buffered,
    # younger store does not retire and trap does not write registers.
    tp=[[setvalue(1),store(0),load(3),store(1)]]
    ts=[ret(0,'alu'),ret(0,'store'),ret(0,'trap')]
    precise=F.A(eq(F.row('pc','0'),3),eq(F.row('epc','0'),2),eq(F.row('cause','0'),2),
        F.row('intrap','0'),eq(F.row('retired','0'),2),eq(F.row('traps','0'),1),eq(F.row('size','0'),1),
        eq(r(0,2),0),eq(F.mem('1'),0))
    yield litmus('precise_address_trap',tp,ts,precise,True,'sat',trap=3)
    yield litmus('faulting_load_retirement_rejected',tp,ts,eq(F.row('retired','0'),3),True,'unsat',trap=3)
    hp=[[setvalue(1),store(0),instr(8)]]
    hs=[ret(0,'alu'),ret(0,'store'),ret(0,'halt'),pub(0)]
    yield litmus('retired_store_publishes_after_halt',hp,hs,F.A(F.row('halted','0'),eq(F.mem('0'),1),eq(F.row('size','0'),0)),False,'sat')
def goals():
    yield from macro_goals()
    yield from litmus_goals()
def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--output-dir',type=Path,required=True)
    p.add_argument('--timeout-ms',type=int,default=15000);a=p.parse_args();d=a.output_dir;d.mkdir(parents=True,exist_ok=True)
    results=[]
    for name,decl,g,expected in goals():
        script=f'(set-option :timeout {a.timeout_ms})\n'+decl+'\n(assert '+g+')\n(check-sat)\n'
        path=d/(name+'.smt2');path.parent.mkdir(parents=True,exist_ok=True);path.write_text(script)
        status,version=z3_eval(script);path.with_suffix('.stdout').write_text(status+'\n')
        results.append(dict(name=name,status=status,expected=expected,passed=status==expected,
            sha256=hashlib.sha256(script.encode()).hexdigest(),solver=version))
        print(name,status,expected,flush=True)
    out=dict(passed=all(r['passed'] for r in results),results=results,queries=len(results),
        status_counts=dict(Counter(r['status'] for r in results)))
    (d/'summary.json').write_text(json.dumps(out,indent=2)+'\n');return 0 if out['passed'] else 1
if __name__=='__main__':raise SystemExit(main())
