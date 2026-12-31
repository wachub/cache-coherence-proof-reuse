"""Prove directory-case coherence by exact transition factorization.

For each hard directory case, check that the actual outer transition entails
its two prelude relations and the final backend step. Prove the two preludes
preserve coherence, then prove the final step preserves coherence, using
the intermediate invariant rather than the entire nested relation.
"""
import argparse, concurrent.futures,json
from pathlib import Path
import verify_integrated_induction as V
from verify_integrated_induction import C,X,R,E,S,W,H,M,B,A,neg,eq
def goals():
    # CPU fields are unchanged by either prelude, so the global source CPU
    # wellformedness is also valid at both intermediate states.
    p=C.pre()
    line=lambda l:M.at(B.invariant(),l)
    # Universal CPU wellformedness is available from the global invariant.
    ctx=A(p,M.cpu_inv(),line('x'),line('ell'),E.einv('x'))
    p1=C.prelude();p2=C.atmid(E.prelude())
    # Split affected and unaffected observation. Frame the *entire* projected
    # line off x, avoiding nested quantifier reasoning in the frame proof.
    for l in ('x','ell'):
        part='true' if l=='x' else neg(eq('ell','x'))
        for label,s,pre,post in (
            ('capacity',p1,line(l),C.atmid(line(l))),
            ('eviction',p2,C.atmid(line(l)),E.atmid(line(l)))):
            if l=='x':
                yield 'prelude/'+label+'/affected',A(p,M.cpu_inv(),E.einv('x'),pre,s,neg(post)),'unsat'
            else:
                mapping=C.MID if label=='capacity' else E.MID
                old=M.project(l) if label=='capacity' else {k:C.atmid(v) for k,v in M.project(l).items()}
                new={k:B.repl(v,mapping) for k,v in M.project(l).items()}
                yield 'prelude/'+label+'/unaffected_projection_frame',A(p,part,s,neg(A(*(eq(old[k],new[k]) for k in old)))),'unsat'
    catalogue=dict(V.catalogue())
    for label,name,variant in C.normal_cases():
        if not E.isdir(name):continue
        # This is an implication checked against the actual scheduled outer
        # relation; no manual assumption about wrapper expansion is needed.
        step=E.atmid(H.backend(W.CASES[name][0]))
        yield label+'/wiring',A(p,catalogue[label],neg(A(p1,p2,step))),'unsat'
        yield label+'/affected',A(p,M.cpu_inv(),E.atmid(line('x')),step,neg(M.at(B.invariant(),'x',True))),'unsat'
        projection={k:E.atmid(v) for k,v in M.project('ell').items()}
        after=M.project('ell',True)
        yield label+'/unaffected_projection_frame',A(p,neg(eq('ell','x')),step,neg(A(*(eq(projection[k],after[k]) for k in projection)))),'unsat'
def main():
    p=argparse.ArgumentParser();p.add_argument('--output-dir',required=True);p.add_argument('--timeout-ms',type=int,default=15000);p.add_argument('--jobs',type=int,default=3);a=p.parse_args()
    out=Path(a.output_dir);out.mkdir(parents=True,exist_ok=True)
    jobs=[(n,g,e,C.declarations(True),str(out),a.timeout_ms) for n,g,e in goals()]
    results=[]
    with concurrent.futures.ProcessPoolExecutor(max_workers=a.jobs) as pool:
        fs=[pool.submit(V.run_one,t) for t in jobs]
        for f in concurrent.futures.as_completed(fs):
            r=f.result();results.append(r);print(r,flush=True)
    (out/'summary.json').write_text(json.dumps(dict(queries=len(results),passed=all(r['passed'] for r in results),results=results),indent=2)+'\n')
if __name__=='__main__':main()
