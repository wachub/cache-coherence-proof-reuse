"""Direct-mapped finite private L1 caches with automatic replacement.

C positive slots/core, line a maps to a mod C. Before issuing any demand,
store drain or speculative read, reserve its slot. A conflicting valid
copy is removed by a mandatory directory prelude at its next idle
transaction boundary, with dirty writeback. A stalled issuer holds its
exact operation and cannot admit new work until replacement completes.
The original coherent backing hierarchy remains resident.
"""
import argparse,hashlib,json
from pathlib import Path
import parameterized_speculative_backend as X
import parameterized_rob as R
import parameterized_eviction_service as E
import parameterized_miniisa as S
import parameterized_instruction as I
import parameterized_weak_memory as W
import parameterized_hierarchy as H
import parameterized_multiline as M
import parameterized_line as B
import parameterized_refinement as F
from parameterized_progress import A,O,neg,eq,imp,ite,sel,store,valid,NONE,ZERO,z3_eval

CF={'cap_tag':W.AA,'cap_wait':W.AB,**{'cap_'+k:W.AI for k in ('want','kind','idx','pa','pb')}}
MID={M.g(k):'cap_mid_'+k for k in ('mode','share','owner','mem')}
MID['hv']='cap_mid_hv'
KINDS={'drain_issue':1,'load_issue':2,'cas_issue':3,'spec_issue':4}
def c(k,u='u',n=False): return sel('cap_'+k+('_n' if n else ''),u)
def slot(a): return f'(mod {a} C)'
def tag(a,u='u',n=False): return sel(c('tag',u,n),slot(a))
def mode(a,u='u',n=False): return sel(sel(M.g('mode',n),a),u)
def resident(a,u='u',n=False): return neg(eq(mode(a,u,n),'0'))
def conflict(a,u='u'):
    t=tag(a,u)
    return A(M.line(t),neg(eq(t,a)),resident(t,u))
def planmatch(kind,a='x'):
    return A(eq(c('kind'),str(KINDS[kind])),eq(c('want'),a),
             eq(c('idx'),'idx' if kind=='drain_issue' else 'exec_j') if kind in ('drain_issue','spec_issue') else 'true',
             A(eq(c('pa'),'prod_a'),eq(c('pb'),'prod_b')) if kind=='spec_issue' else 'true')
def patchrel(p):
    return A(*(eq(k+'_n',store(k,'u',p[k[4:]]) if k[4:] in p else k) for k in CF))
def reserve(kind):
    return A(neg(conflict('x')),O(neg(c('wait')),planmatch(kind)),
             patchrel({'tag':store(c('tag'),slot('x'),'x'),'wait':'false'}))
def initial():
    return A(X.initial(),*(eq(k,M.const(t,M.const(W.AI,NONE) if t==W.AA else 'false' if t==W.AB else '0')) for k,t in CF.items()))
def full_initial(): return A(initial(),*(eq(k,W.zero(k)) for k in W.CT))
def inv(u='u',n=False):
    t=c('tag',u,n); a=c('want',u,n)
    return A(M.forall('ci',A('(<= 0 ci)','(< ci C)'),O(eq(sel(t,'ci'),NONE),
                 A(M.line(sel(t,'ci')),eq(slot(sel(t,'ci')),'ci')))),
        M.forall('cl',M.line('cl'),imp(resident('cl',u,n),eq(tag('cl',u,n),'cl'))),
        imp(W.b(u,n),eq(tag(W.target(u,n),u,n),W.target(u,n))),
        imp(c('wait',u,n),A(neg(W.b(u,n)),neg(X.sp('active',u,n)),M.line(a),B.is_(c('kind',u,n),1,2,3,4))))
def chosen(u):
    a=c('want',u)
    return A(c('wait',u),eq(tag(a,u),'x'),neg(eq(a,'x')))
def evict_patch():
    own=sel('g_owner','x')
    mask=lambda k:M.lam('cv',ite(A(valid('cv'),chosen('cv')),'0' if k=='mode' else 'false',sel(sel(M.g(k),'x'),'cv')))
    drop=A(valid(own),chosen(own))
    return {'g_mode':store('g_mode','x',mask('mode')),'g_share':store('g_share','x',mask('share')),
            'g_owner':store('g_owner','x',ite(drop,NONE,own)),
            'g_mem':store('g_mem','x',ite(drop,sel('g_latest','x'),sel('g_mem','x')))}
def prelude():
    p=evict_patch()
    p['hv']=store('hv','x',H.push(H.row('x'),'0',sel(p['g_mem'],'x')))
    idle=eq(sel('g_tx','x'),NONE)
    return A(*(eq(mid,ite(idle,p[k],k)) for k,mid in MID.items()))
def atmid(f): return B.repl(f,MID)
def normal(name,variant,scheduled=False):
    t=X.normal(name,variant,scheduled)
    if E.isdir(name): return A(prelude(),atmid(t),patchrel({}))
    if name in KINDS: return A(t,reserve(name))
    if name in I.CPU_NAMES: return A(t,neg(c('wait')),patchrel({}))
    return A(t,patchrel({}))
def spec_issue(scheduled=False): return A(X.spec_issue(scheduled),reserve('spec_issue'))
def spec_step(name,scheduled=False): return A(X.spec_step(name,scheduled),neg(c('wait')),patchrel({}))
def flush(scheduled=False): return A(X.flush(scheduled),patchrel({}))
def intended(kind):
    # This describes the exact pending operation before consuming a CPU
    # issue tick. The old frontend operands are stable during the stall.
    a='want_line'
    if kind=='spec_issue':
        return A(X.eligible(),eq(a,R.address('exec_j')))
    base,guard,_=W.CASES[kind]
    opcode='2' if kind=='drain_issue' else '1' if kind=='load_issue' else '3'
    # Avoid substituting idx inside the backend lambda binders.
    mapping={'x':a,'newop':opcode}
    return A(neg(X.sp('active')),B.repl(M.global_rule(base)[0],mapping),
             B.repl(A(guard,I.policy(kind)),mapping))
def plan_guard(kind,observed='u',n=False):
    # All operands used by the planned issue are local immutable state
    # during a stall. The only cache predicate is the speculative miss.
    a=c('want',observed,n); j=c('idx',observed,n)
    if kind=='spec_issue':
        expr=A(X.eligible(),eq('want_line',R.address('exec_j')))
        mapping={'want_line':a,'exec_j':j,'prod_a':c('pa',observed,n),'prod_b':c('pb',observed,n)}
    else:
        _,guard,_=W.CASES[kind]
        opcode='2' if kind=='drain_issue' else '1' if kind=='load_issue' else '3'
        expr=A(neg(X.sp('active')),neg(W.b()),guard,I.policy(kind))
        mapping={'x':a,'newop':opcode,'idx':j,
                 'input_addr':I.v('addr',observed,n),'input_data':I.v('data',observed,n),
                 'input_expected':I.v('expected',observed,n)}
    # Replace original symbols simultaneously, never replacing inside a
    # generated expression. In particular, idx here is only a free slot
    # parameter: the backend issue guard is proved separately.
    mapping['u']=observed
    if n:
        mapping.update({k:k+'_n' for k in {**M.F,**W.WF,**I.IF,**S.SF,**R.RF,**X.XF,**CF}})
    return B.repl(expr,mapping)
def plan_inv(observed='u',n=False):
    return imp(c('wait',observed,n),O(*(A(eq(c('kind',observed,n),str(code)),plan_guard(k,observed,n))
                                       for k,code in KINDS.items())))
def start_wait(kind,scheduled=False):
    return A(neg(c('wait')),M.line('want_line'),intended(kind),conflict('want_line'),
      X.base('cpu_idle',scheduled),R.patchrel({}),X.patchrel({}),
      patchrel({'wait':'true','want':'want_line','kind':str(KINDS[kind]),
                 'idx':'idx' if kind=='drain_issue' else 'exec_j','pa':'prod_a','pb':'prod_b'}))
def wait(scheduled=False):
    return A(c('wait'),conflict(c('want')),X.base('cpu_idle',scheduled),
        R.patchrel({}),X.patchrel({}),patchrel({}))
def normal_cases():
    """One shared catalogue for the actual transition and proof coverage."""
    for name in W.CASES:
        for i,v in enumerate(S.variants(name)):
            yield name if i==0 else name+'/'+v[0],name,v

def transition():
    return O(*(normal(n,v,True) for _,n,v in normal_cases()),
       spec_issue(True),*(spec_step(n,True) for n in ('ask_rqR','complete_read','cpu_idle')),
       *(start_wait(k,True) for k in KINDS),wait(True),flush(True))
def declarations(scheduled=False):
    types={**M.F,'hv':H.HT}
    return X.declarations(scheduled)+'\n'+'\n'.join(
       ['(declare-const C Int)','(declare-const want_line Int)','(declare-const alt_line Int)']+
       [f'(declare-const {k}{s} {t})' for k,t in CF.items() for s in ('','_n')]+
       [f'(declare-const {mid} {types[k]})' for k,mid in MID.items()])
def pre(): return A(X.pre(),'(>= C 1)')
def goals():
    p=pre();ctx=A(p,M.cpu_inv(),inv(),inv('c'),R.inv(),X.inv(),W.cpuinv(),M.at(B.invariant(),'x'))
    out={
      'initial':(A(p,initial(),neg(inv('c'))),'unsat'),
      'capacity/no_two_resident_lines_per_slot':(A(ctx,M.line('alt_line'),resident('x','c'),resident('alt_line','c'),
          eq(slot('x'),slot('alt_line')),neg(eq('x','alt_line'))),'unsat'),
      'capacity/reservation_unique':(A(ctx,W.b('c'),resident('x','c'),eq(slot('x'),slot(W.target('c'))),
          neg(eq('x',W.target('c')))),'unsat'),
      'prelude/invariant':(A(ctx,prelude(),neg(atmid(M.at(B.invariant(),'x')))),'unsat'),
      'prelude/other_line_frame':(A(ctx,prelude(),neg(eq('x','ell')),neg(A(*(eq(v,atmid(v)) for v in M.project('ell').values())))),'unsat'),
      'prelude/progress_projection':(A(ctx,prelude(),neg(A(*(eq(M.at(v,'x'),atmid(M.at(v,'x'))) for v in F.project().values())))),'unsat'),
      'prelude/dirty_owner_writeback':(A(ctx,prelude(),eq(sel('g_tx','x'),NONE),valid(sel('g_owner','x')),chosen(sel('g_owner','x')),
          neg(A(eq(atmid(sel('g_owner','x')),NONE),eq(atmid(sel('g_mem','x')),sel('g_latest','x'))))),'unsat'),
      'prelude/monotone_backing_version':(A(ctx,prelude(),f'(< {atmid(sel("g_mem","x"))} {sel("g_mem","x")})'),'unsat'),
      'prelude/wt_currency':(A(ctx,prelude(),eq(sel('g_mem','x'),sel('g_latest','x')),neg(eq(atmid(sel('g_mem','x')),sel('g_latest','x')))),'unsat'),
      'prelude/mandatory_victim_invalidation':(A(ctx,prelude(),eq(sel('g_tx','x'),NONE),chosen('c'),neg(eq(atmid(mode('x','c')),'0'))),'unsat'),
      'prelude/does_not_allocate':(A(ctx,prelude(),M.line('ell'),neg(resident('ell','c')),atmid(resident('ell','c'))),'unsat'),
      'prelude/reservation_invariant':(A(ctx,prelude(),neg(atmid(inv('c')))),'unsat'),
    }
    for kind in KINDS:
        t=start_wait(kind)
        out[kind+'/stall_induction']=(A(ctx,t,neg(inv('c',True))),'unsat')
        out[kind+'/stall_frames_architecture']=(A(ctx,t,neg(X.frames({**S.SF,**W.WF,**I.IF,**R.RF}))),'unsat')
        out[kind+'/stall_keeps_exact_target']=(A(ctx,t,neg(A(c('wait',n=True),eq(c('want',n=True),'want_line'),
            eq(c('kind',n=True),str(KINDS[kind]))))),'unsat')
        out[kind+'/reservation_other_core_frame']=(A(ctx,reserve(kind),neg(eq('u','c')),
            neg(eq(c('tag','c'),c('tag','c',True)))),'unsat')
    out['wait/induction']=(A(ctx,wait(),neg(inv('c',True))),'unsat')
    out['wait/does_not_change_plan']=(A(ctx,wait(),neg(patchrel({}))),'unsat')
    out['wait/cannot_idle_after_victim_invalid']=(A(ctx,wait(),neg(conflict(c('want')))),'unsat')
    # Actual transitions, pointwise in arbitrary observed line/core.
    # Every actual variant, not just the first representative.
    for label,name,variant in normal_cases():
        t=normal(name,variant)
        out[label+'/actual_capacity_induction']=(A(ctx,M.at(B.invariant(),'ell'),t,neg(inv('c',True))),'unsat')
        if name not in KINDS and name in I.CPU_NAMES:
            out[label+'/waiting_issuer_not_bypassed']=(A(ctx,c('wait'),t),'unsat')
        if E.isdir(name):
            out[label+'/eviction_victim_stays_invalid']=(A(ctx,t,eq(sel('g_tx','x'),NONE),chosen('c'),
              neg(eq(mode('x','c',True),'0'))),'unsat')
    out['spec_issue/actual_capacity_induction']=(A(ctx,M.at(B.invariant(),'ell'),spec_issue(),neg(inv('c',True))),'unsat')
    for name in ('ask_rqR','complete_read','cpu_idle'):
        out['spec_'+name+'/actual_capacity_induction']=(A(ctx,M.at(B.invariant(),'ell'),spec_step(name),neg(inv('c',True))),'unsat')
    out['flush/induction']=(A(ctx,flush(),neg(inv('c',True))),'unsat')
    # Progress premises: a blocked issuer retains exactly the operation
    # that was enabled when it requested replacement. Check the plan on
    # the actual integrated transition, not a surrogate queue.
    pcx=A(ctx,plan_inv(),plan_inv('c'),M.at(B.invariant(),'ell'),
          imp(c('wait','c'),M.at(B.invariant(),c('want','c'))),imp(c('wait'),M.at(B.invariant(),c('want'))))
    out['plan/initial']=(A(p,initial(),neg(plan_inv('c'))),'unsat')
    for k in KINDS:
        out[k+'/plan_established']=(A(ctx,start_wait(k),neg(plan_inv(n=True))),'unsat')
        out[k+'/other_core_plan_frame']=(A(pcx,start_wait(k),neg(eq('u','c')),neg(plan_inv('c',True))),'unsat')
    out['plan/stalled_cpu_retains_plan']=(A(pcx,wait(),neg(plan_inv('c',True))),'unsat')
    out['plan/stalled_cpu_does_not_advance_head']=(A(pcx,wait(),R.advanced()),'unsat')
    out['plan/flush_preserves']=(A(pcx,flush(),neg(plan_inv('c',True))),'unsat')
    for label,name,v in normal_cases():
        t=normal(name,v)
        out[label+'/plan_induction']=(A(pcx,t,neg(plan_inv('c',True))),'unsat')
        # A waiting core is idle; no remote action may allocate its old
        # victim after it has become invalid.
        victim=tag(c('want','c'),'c')
        out[label+'/waiting_victim_invalid_stable']=(A(pcx,t,c('wait','c'),c('wait','c',True),
            M.line(victim),neg(resident(victim,'c')),resident(victim,'c',True)),'unsat')
    out['spec_issue/plan_induction']=(A(pcx,spec_issue(),neg(plan_inv('c',True))),'unsat')
    for name in ('ask_rqR','complete_read','cpu_idle'):
        out['spec_'+name+'/plan_induction']=(A(pcx,spec_step(name),neg(plan_inv('c',True))),'unsat')
    # From the retained operand plan, the actual unmodified backend issue
    # guard is available for the reserved target when the victim is gone.
    for k,code in KINDS.items():
        opcode='2' if k=='drain_issue' else '3' if k=='cas_issue' else '1'
        actual=B.repl(M.global_rule('issue')[0],{'x':c('want'),'newop':opcode})
        out[k+'/planned_backend_issue_enabled']=(A(pcx,c('wait'),eq(c('kind'),str(code)),
            neg(conflict(c('want'))),neg(actual)),'unsat')
    # While waiting the CPU is idle: the only permitted stall transition
    # consumes an existing legal idle CPU tick, and is disabled after
    # replacement. The earlier held-grant invariant supplies availability.
    idle=B.repl(M.global_rule('cpu_idle')[0],{'x':W.target()})
    out['plan/wait_idle_guard_available']=(A(pcx,c('wait'),M.at(B.invariant(),W.target()),neg(idle)),'unsat')
    # Witness that a dirty conflict can force replacement, not merely a
    # cache with enough slots for every modeled line.
    out['dirty_conflict_possible']=(A('(= N 1)','(= u 0)','(= C 1)','(= L 2)',eq('want_line','1'),
        eq(tag('want_line'),'0'),eq(mode('0'),'2'),eq(mode('1'),'0'),
        eq(sel('g_owner','0'),'0'),eq(sel('g_mem','0'),'0'),eq(sel('g_latest','0'),'1'),
        conflict('want_line')),'sat')
    return out
def run(output,timeout):
    out=Path(output);out.mkdir(parents=True,exist_ok=True);results=[]
    for name,(goal,expected) in goals().items():
        script=f'(set-option :timeout {timeout})\n'+declarations()+f'\n(assert {goal})\n(check-sat)\n'
        p=out/(name+'.smt2');p.parent.mkdir(parents=True,exist_ok=True);p.write_text(script)
        print('checking',name,flush=True);status,version=z3_eval(script);p.with_suffix('.stdout').write_text(status+'\n')
        results.append(dict(name=name,status=status,expected=expected,passed=status==expected,sha256=hashlib.sha256(script.encode()).hexdigest()))
        if status!=expected: print('FAILED',name,status,expected,flush=True)
    labels=[label for label,_,_ in normal_cases()]
    if len(labels)!=len(set(labels)): raise RuntimeError('duplicate normal transition label')
    checked={r['name']:r['passed'] for r in results}
    coverage=[dict(variant=label,capacity=checked[label+'/actual_capacity_induction'],
                   retained_plan=checked[label+'/plan_induction'],
                   victim_stability=checked[label+'/waiting_victim_invalid_stable']) for label in labels]
    report=dict(passed=all(r['passed'] for r in results),checks=results,normal_variant_coverage=coverage,solver=version,scope='Symbolic direct-mapped private L1 capacity, automatic writeback replacement')
    (out/'summary.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(dict(passed=report['passed'],checks=len(results),normal_variants=len(coverage),solver=version)),flush=True);return report
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--output-dir',type=Path,required=True);p.add_argument('--timeout-ms',type=int,default=10000);args=p.parse_args();raise SystemExit(0 if run(args.output_dir,args.timeout_ms)['passed'] else 1)
