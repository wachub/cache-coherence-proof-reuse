"""Pointwise invariant induction on the unchanged outermost capacity model.

Every actual scheduled outer transition is included.  A finite conjunction of
instances of the universally quantified pre-invariant is sufficient: UNSAT
under that weaker antecedent implies the desired universal induction.  SAT
under a weakened antecedent is NOT automatically a reachable bug.
"""
import argparse, concurrent.futures, hashlib, json, re, time
from pathlib import Path
import parameterized_capacity as C
import parameterized_speculative_backend as X
import parameterized_rob as R
import parameterized_eviction_service as E
import parameterized_miniisa as S
import parameterized_weak_memory as W
import parameterized_hierarchy as H
import parameterized_multiline as M
import parameterized_line as B
from parameterized_progress import A,O,neg,eq,imp,sel,valid,z3_eval

def cpu_wf(c,n=False):
    b=M.cpu('busy',c,n);op=M.cpu('op',c,n)
    return A(M.line(M.cpu('target',c,n)),imp(b,B.is_(op,1,2,3)),imp(neg(b),eq(op,'0')))
def hierarchy(l,n=False):
    return A(H.invrow(H.row(l,n),sel(M.g('mem',n),l)),imp('l1_wt',eq(sel(M.g('mem',n),l),sel(M.g('latest',n),l))))
CORE={'cpu_wellformedness':cpu_wf,'store_buffer':W.cpuinv,'architectural_speculation':X.inv,
      'rob':R.inv,'capacity':C.inv,'replacement_plan':C.plan_inv}
LINE={'coherence':lambda l,n=False:M.at(B.invariant(),l,n),
      'hierarchy':hierarchy,'payload_reference':W.meminv,'eviction_interface':E.einv}
def clock_inv(n=False):return neg(W.all_seen('_n' if n else ''))
def full_inv(n=False):
    return A(*(M.forall('obs_c',valid('obs_c'),f('obs_c',n)) for f in CORE.values()),
             *(M.forall('obs_l',M.line('obs_l'),f('obs_l',n)) for f in LINE.values()),clock_inv(n))
def instances():
    # All instances are justified by the full source invariant; explicit
    # validity conditions on additional (possibly inactive) indices avoid
    # assuming irrelevant values outside symbolic finite domains.
    cores=[f(q) for q in ('u','c') for f in CORE.values()]
    lines=[f(q) for q in ('x','ell') for f in LINE.values()]
    for q in ('u','c'):
        for l in (W.target(q),C.c('want',q),C.tag(C.c('want',q),q)):
            lines.extend(imp(M.line(l),f(l)) for f in LINE.values())
    return A(*cores,*lines,clock_inv())
def catalogue():
    for label,n,v in C.normal_cases():yield label,C.normal(n,v,True)
    yield 'spec_issue',C.spec_issue(True)
    for n in ('ask_rqR','complete_read','cpu_idle'):yield 'spec_'+n,C.spec_step(n,True)
    for k in C.KINDS:yield 'start_wait_'+k,C.start_wait(k,True)
    yield 'wait',C.wait(True)
    yield 'flush',C.flush(True)
def goals():
    cat=list(catalogue())
    assert C.transition()==O(*(t for _,t in cat)),'actual transition catalogue changed'
    assert len({k for k,_ in cat})==len(cat),'duplicate transition label'
    targets={**{k:(f('c'),f('c',True)) for k,f in CORE.items()},
             **{k:(f('ell'),f('ell',True)) for k,f in LINE.items()},
             'clock':(clock_inv(),clock_inv(True))}
    for k,(inv,_) in targets.items():yield 'init/'+k,A(C.pre(),C.full_initial(),neg(inv)),'unsat'
    # Nonvacuity is checked for a legal initialized finite configuration;
    # all inductive UNSAT checks leave every parameter symbolic.
    init_small=A(C.pre(),C.full_initial(),*(eq(k,'1') for k in ('N','L','D','Q','R','C','P','G')),eq('K','0'))
    yield 'init/nonvacuity',init_small,'sat'
    pre=A(C.pre(),instances())
    for label,t in cat:
        for k,(_,post) in targets.items():yield label+'/'+k,A(pre,t,neg(post)),'unsat'
def run_one(task):
    name,goal,expected,decl,out,timeout=task
    script=f'(set-option :timeout {timeout})\n'+decl+'\n(assert '+goal+')\n(check-sat)\n'
    p=Path(out)/(name+'.smt2');p.parent.mkdir(parents=True,exist_ok=True);p.write_text(script)
    start=time.perf_counter();status,version=z3_eval(script);elapsed=time.perf_counter()-start
    p.with_suffix('.stdout').write_text(status+'\n')
    return dict(name=name,status=status,expected=expected,passed=status==expected,seconds=round(elapsed,5),sha256=hashlib.sha256(script.encode()).hexdigest(),solver=version)
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--output-dir',required=True);ap.add_argument('--timeout-ms',type=int,default=3000);ap.add_argument('--jobs',type=int,default=4);ap.add_argument('--filter',default='');args=ap.parse_args()
    d=C.declarations(True);out=Path(args.output_dir);out.mkdir(parents=True,exist_ok=True)
    jobs=[(name,goal,expected,d,str(out),args.timeout_ms) for name,goal,expected in goals() if re.search(args.filter,name)]
    print('transitions',len(list(catalogue())),'queries',len(jobs),flush=True)
    results=[]
    with concurrent.futures.ProcessPoolExecutor(max_workers=args.jobs) as pool:
        for r in pool.map(run_one,jobs,chunksize=1):
            results.append(r)
            if not r['passed'] or len(results)%50==0:print(len(results),r['name'],r['status'],r['seconds'],flush=True)
    summary=dict(passed=all(r['passed'] for r in results),queries=len(results),status_counts={s:sum(r['status']==s for r in results) for s in set(r['status'] for r in results)},results=results,
                 scope='pointwise induction under explicitly instantiated global pre-invariant on the unchanged scheduled capacity relation',
                 transitions=[k for k,_ in catalogue()],source_sha256={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(Path(__file__).parent.glob('parameterized_*.py'))})
    (out/'summary.json').write_text(json.dumps(summary,indent=2)+'\n');print({k:summary[k] for k in ('passed','queries','status_counts')},flush=True)
    return 0 if summary['passed'] else 1
if __name__=='__main__':raise SystemExit(main())
