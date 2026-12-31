"""Sufficient reduced-premise/split proofs for hard integrated induction cases.

Each reduced premise is a logical consequence of the global invariant and
static context. For directory coherence, the two intermediate relations are
the actual nested capacity/explicit-eviction preludes in C.normal. Each
prelude preserves pointwise coherence; its result feeds the next stage.
"""
import argparse, concurrent.futures,json
from pathlib import Path
import verify_integrated_induction as V
from verify_integrated_induction import C,X,R,E,S,W,H,M,B,A,neg,eq,imp
def tasks(pending):
    cat=dict(V.catalogue())
    line=lambda l:M.at(B.invariant(),l)
    # Exactly the globally justified premises of the capacity plan induction.
    # Conditional target instances use wait -> valid target, from C.inv.
    p=A(C.pre(),M.cpu_inv(),C.inv(),C.inv('c'),R.inv(),X.inv(),W.cpuinv(),line('x'),line('ell'),
        C.plan_inv(),C.plan_inv('c'),
        imp(C.c('wait','c'),line(C.c('want','c'))),imp(C.c('wait'),line(C.c('want'))))
    for name in pending:
        case,family=name.rsplit('/',1)
        t=cat[case]
        if family=='replacement_plan':
            yield name+'/reduced',A(p,t,neg(C.plan_inv('c',True))),'unsat'
        elif family=='coherence':
            # Same actual case, with less precondition clutter, partitioning
            # arbitrary observation into affected and unaffected line.
            p2=A(C.pre(),M.cpu_inv(),line('x'),line('ell'),E.einv('x'))
            for tag,part in [('affected',eq('x','ell')),('unaffected',neg(eq('x','ell')))]:
                yield name+'/'+tag,A(p2,t,part,neg(M.at(B.invariant(),'ell',True))),'unsat'
        else:raise ValueError(name)
def main():
    p=argparse.ArgumentParser();p.add_argument('--input-dir',required=True);p.add_argument('--output-dir',required=True);p.add_argument('--timeout-ms',type=int,default=20000);p.add_argument('--jobs',type=int,default=4);a=p.parse_args()
    pending=[r['name'] for r in json.loads((Path(a.input_dir)/'summary.json').read_text())['results'] if r['status']=='unknown']
    out=Path(a.output_dir);out.mkdir(parents=True,exist_ok=True)
    d=C.declarations(True)
    j=[(n,g,e,d,str(out),a.timeout_ms) for n,g,e in tasks(pending)]
    results=[]
    with concurrent.futures.ProcessPoolExecutor(max_workers=a.jobs) as pool:
        fs=[pool.submit(V.run_one,t) for t in j]
        for f in concurrent.futures.as_completed(fs):
            r=f.result();results.append(r);print(r,flush=True)
    (out/'summary.json').write_text(json.dumps(dict(queries=len(results),passed=all(r['passed'] for r in results),results=results),indent=2)+'\n')
if __name__=='__main__':main()
