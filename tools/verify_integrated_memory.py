"""All-case forward simulation of the frozen outer controller.

Reference semantics are constructed independently in
architectural_memory_reference.py. Only this adapter substitutes source
projections. C26's checked reachable invariant is reused; CAS operand
correspondence is a new proved auxiliary invariant, not an assumption.
"""
import argparse, concurrent.futures, hashlib, json, re
from pathlib import Path
from collections import Counter
import architectural_memory_reference as ARef
import verify_integrated_totality as T
import verify_integrated_induction as V
from verify_integrated_induction import C,X,S,W,M,B,A,O,neg,eq,imp,valid
from parameterized_progress import sel
I=C.I
DECL=C.declarations(True)+'\n(declare-const ref_pos Int)'
CAT=T.CAT
NORMAL=T.NORMAL
assert len(CAT)==87 and C.transition()==O(*CAT.values())

def project(n=False):
    suf='_n' if n else ''
    return {**{'am_'+k+suf:'s_'+k+suf for k in ARef.ARCH if k!='halted'},
        'am_halted'+suf:M.lam('ref_core',eq(S.s('stage','ref_core',n),'4')),
        'am_size'+suf:'w_len'+suf,'am_addresses'+suf:'w_addr'+suf,
        'am_values'+suf:'w_data'+suf,'am_memory'+suf:'w_ref'+suf}
PROJECTION={**project(),**project(True)}
def adapt(f,extra=None):return T.inst(f,{**PROJECTION,**(extra or {})})

def cas_operands(c='u',n=False):
    # Reference operands from the actual architectural PC/registers,
    # *not* from the latched backend data.
    o=ARef.operands(c)
    subst=project(n)
    if n:subst={k.removesuffix('_n'):v for k,v in subst.items()}
    vals={k:T.inst(v,subst) for k,v in o.items()}
    return imp(A(eq(S.s('stage',c,n),'2'),eq(vals['op'],'3')),
        A(eq(W.f('expected',c,n),vals['data']),eq(W.f('new',c,n),vals['replacement'])))

def context():
    return A(C.pre(),V.CORE['cpu_wellformedness']('u'),V.CORE['cpu_wellformedness']('c'),
             W.cpuinv('u'),W.cpuinv('c'),X.inv('u'),X.inv('c'),
             M.at(B.invariant(),'x'),W.meminv('x'))

def classify(label):
    if label not in NORMAL:
        assert label in {'spec_issue','spec_ask_rqR','spec_complete_read','spec_cpu_idle',
            'start_wait_drain_issue','start_wait_load_issue','start_wait_cas_issue','start_wait_spec_issue','wait','flush'}
        return 'stutter',False
    name,v=NORMAL[label]
    ev=v[3]
    mapping={'stutter':'stutter','alu':'alu','branch':'branch','trap':'trap','halt':'halt','eret':'eret',
             'forward_load':'load_buffer','load_complete':'load_memory',
             'enqueue':'store','cas_success':'cas','cas_failure':'cas','fence':'fence'}
    return mapping[ev],name=='store_publish'

def goals():
    p=C.pre()
    # Static context differs from per-transition/event observation domains.
    # Establish that the latter are legitimate arbitrary valid selections,
    # rather than restricting the reachable system by accident.
    yield 'domain/static_context',neg(eq(p,A(T.static(),valid('u'),valid('c'),M.line('x'),M.line('ell')))),'unsat'
    assert 'u' not in T.free(T.parse(CAT['flush'])), 'flush actor witness must be immaterial'
    yield 'initial/reference',A(p,C.full_initial(),neg(adapt(ARef.initial()))),'unsat'
    yield 'initial/reference_wellformed',A(p,C.full_initial(),neg(adapt(ARef.wellformed()))),'unsat'
    yield 'initial/cas_operand_binding',A(p,C.full_initial(),neg(cas_operands('c'))),'unsat'
    yield 'projection/reference_wellformed',A(p,W.cpuinv('c'),neg(adapt(ARef.wellformed()))),'unsat'
    yield 'initial/nonvacuity',A(p,C.full_initial(),*(eq(k,'1') for k in ('N','L','D','Q','R','C','P','G')),eq('K','0')),'sat'
    ctx=context()
    for label,t in CAT.items():
        ins,pub=classify(label)
        # Flush has no core witness at all. Choose u=0 without losing
        # any source state/successor; N>=1. All other cases supply u,x.
        domain=M.line('x') if label=='flush' else A(valid('u'),M.line('x'))
        yield 'domain/'+label,A(T.static(),t,neg(domain)),'unsat'
        # Auxiliary invariant: proves operands remain those of the
        # architectural head through every actual transition.
        yield 'aux/'+label,A(ctx,cas_operands('u'),cas_operands('c'),t,
                                 neg(cas_operands('c',True))),'unsat'
        goals,events=ARef.step(ins,pub)
        extra={'ref_pub_slot':W.f('slot'),'ref_load_slot':'idx'}
        # Every source step matches an explicit independent abstract rule.
        # No reference guard is added as a hypothesis.
        common=A(ctx,cas_operands('u'),t)
        for part,f in goals.items():
            yield 'ref/'+label+'/'+part,A(common,neg(adapt(f,extra))),'unsat'
        # Audit concrete event identity, even if a data value happens to
        # equal the previous one and equality of projected memory is vacuous.
        actual={}
        if pub:actual.update(pub_addr='x',pub_value=W.at('data',W.f('slot')))
        if ins=='store':actual.update(address='input_addr',data='input_data')
        if ins=='load_buffer':actual.update(address='input_addr',result=W.f('result',n=True))
        if ins=='load_memory':actual.update(address='x',result=W.f('result',n=True))
        if ins=='cas':
            success='true' if NORMAL[label][0]=='cas_success' else 'false'
            actual.update(address='x',expected=W.f('expected'),replacement=W.f('new'),
                          result=W.f('result',n=True),success=success)
        assert set(actual)==set(events),(label,actual,events)
        if actual:
            terms=[eq(actual[k],adapt(v,extra)) for k,v in events.items()]
            if ins=='cas':terms.append(eq(W.f('success',n=True),actual['success']))
            yield 'event/'+label,A(common,neg(A(*terms))),'unsat'

def mutation(label,field,replacement):
    # Proof-only mutant: replace exactly one actual top-level
    # post-state assignment, leaving other guards/effects unchanged.
    atoms=list(T.flat(T.parse(CAT[label])))
    found=[i for i,a in enumerate(atoms) if isinstance(a,list) and len(a)==3 and a[:2]==['=',field]]
    assert len(found)==1,(label,field,found)
    atoms[found[0]]=['=',field,T.parse(replacement)]
    return A(*(T.fmt(a) for a in atoms))

def mutant_goals():
    # Check that an actual source-derived stale-data mutant violates
    # the independently defined abstract instruction or publication.
    # These SAT controls are local invariant-context counterexamples,
    # not counterexamples to the unchanged initialized controller.
    small=A(*(eq(k,'1') for k in ('N','L','D','Q','R','C')),
             eq('P','3'),eq('G','2'),eq('K','0'),eq('u','0'),eq('c','0'),eq('x','0'),eq('ell','0'),
             neg('pso'),neg('moesi'))
    label='load_complete'
    goals,_=ARef.step('load_memory')
    t=mutation(label,'s_regs_n','s_regs')
    yield 'mutant/stale_load_rejected',A(small,context(),cas_operands('u'),t,
        neg(adapt(goals['architectural_state']))),'sat'
    # Fix an invariant-level one-core M-owner with a committed
    # buffered value of 1 and authoritative value 0. The source
    # store can complete even after architectural HALT.
    label='store_publish/halted'
    goals,_=ARef.step('stutter',True)
    t=mutation(label,'w_ref_n','w_ref')
    initial={a[1]:T.fmt(a[2]) for a in T.flat(T.parse(C.full_initial()))
        if isinstance(a,list) and len(a)==3 and a[0]=='=' and isinstance(a[1],str)}
    def array(n):return M.const(W.AI,str(n))
    def row(n):return M.const(W.AA,array(n))
    initial.update(g_busy=M.const(W.AB,'true'),g_op=array(2),g_mode=row(2),
        g_owner=array(0),w_len=array(1),w_data=row(1),i_next=array(1),
        s_stage=array(4),s_pc=array(2),s_retired=array(2),r_pc=row(2),
        cap_tag=row(0))
    witness=A(*(eq(k,v) for k,v in initial.items()),neg('l1_wt'),
        eq('wt',M.const(W.AB,'false')),eq('trap_vector',array(0)))
    yield 'mutant/lost_publication_rejected',A(small,witness,V.full_inv(),context(),cas_operands('u'),t,
        neg(adapt(goals['memory'],{'ref_pub_slot':W.f('slot')}))),'sat'
def all_goals():
    yield from goals()
    yield from mutant_goals()

def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()
def bindings(ind):
    digest=T.induction_binding(ind)
    d=json.loads(ind.read_text())
    root=Path(__file__).parent
    assert all(sha(root/k)==v for k,v in d['proof_sha256'].items()),'C26 proof generator mismatch'
    return digest
def source_manifest():return {p.name:sha(p) for p in sorted(Path(__file__).parent.glob('parameterized_*.py'))}
def proof_manifest():
    root=Path(__file__).parent
    return {k:sha(root/k) for k in ('architectural_memory_reference.py','verify_integrated_memory.py',
         'verify_integrated_induction.py','verify_integrated_totality.py')}
def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--output-dir',type=Path,required=True);p.add_argument('--jobs',type=int,default=5)
    p.add_argument('--timeout-ms',type=int,default=5000);p.add_argument('--filter',default='')
    p.add_argument('--induction-evidence',type=Path,default=Path(__file__).resolve().parents[1]/'proofs/evidence/frozen-integrated-induction/integrated-coverage.json')
    a=p.parse_args();digest=bindings(a.induction_evidence);d=a.output_dir;d.mkdir(parents=True,exist_ok=True)
    tasks=[(n,g,e,DECL,str(d),a.timeout_ms) for n,g,e in all_goals() if re.search(a.filter,n)]
    print('cases',len(CAT),'obligations',len(tasks),flush=True)
    rs=[]
    with concurrent.futures.ProcessPoolExecutor(max_workers=a.jobs) as pool:
        for r in pool.map(V.run_one,tasks,chunksize=1):
            rs.append(r)
            if not r['passed'] or len(rs)%50==0:print(len(rs),r['name'],r['status'],r['seconds'],flush=True)
    out=dict(passed=not a.filter and all(r['passed'] for r in rs),complete=not a.filter,
        queries=len(rs),status_counts=dict(Counter(r['status'] for r in rs)),results=rs,
        induction_sha256=digest,source_sha256=source_manifest(),proof_sha256=proof_manifest(),
        cases=list(CAT),scope='forward step/stutter simulation of independent TSO/PSO mini-ISA reference')
    (d/'summary.json').write_text(json.dumps(out,indent=2)+'\n')
    print({k:out[k] for k in ('passed','queries','status_counts')},flush=True)
    return 0 if all(r['passed'] for r in rs) else 1
if __name__=='__main__':raise SystemExit(main())
