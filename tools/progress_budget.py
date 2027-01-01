"""SMT arithmetic certificate for conservative end-to-end episode bounds."""
import argparse, json, hashlib
from pathlib import Path
from parameterized_progress import A,O,neg,eq,z3_eval
from verify_integrated_induction import run_one

DECL='\n'.join('(declare-const '+x+' Int)' for x in (
    'N','L','D','Q','K','B','W','T','h','p','m','b','w','i','r','d','a','s',
    'bt','wt','it','total','rank0','rank1','z','visits',
    'cat','catn','length','lengthn','used','usedn','stage','stagen','credit','creditn',
    'dc','dcn','dr','drn','ar','arn','sp','spn','wa','wan','id','idn','ri','rin','tick'))
def goals():
    params=A('(>= N 1)','(>= L 1)','(>= D 1)','(>= Q 1)','(>= K 0)',
        eq('T','(+ N L (* N L) (* L D))'),eq('B','(+ (* 8 N) 13)'),eq('W','13'))
    # Each full uncompleted pending window drops rank by >=1. At most
    # B_rank+1 full windows plus at most one partial window. Two CPU gaps
    # of <=2 round lengths for ask/hit and held completion.
    yield 'round/positive',A(params,neg('(> T 0)')),'unsat'
    yield 'round/pending_budget',A(params,neg(eq('B','(+ 2 (+ (* 8 N) 7 2) 2)'))),'unsat'
    yield 'round/residual_and_wait_budget',A(params,neg(eq('W','(+ 7 2 2 2)'))),'unsat'
    # The finite-prefix ghost tally follows from per-step classified
    # intervals: every completed drain decrements len, no growth before
    # head advance; at most one terminal incomplete drain/arch/spec.
    count=A(params,*(f'(>= {x} 0)' for x in ('d','a','s','b','w','i','r')),
        '(<= d (+ Q 1))','(<= a 1)','(<= s 1)',eq('b','(+ d a s)'),
        '(<= w (+ b 1))','(<= i (+ b w 1))','(<= r 3)')
    yield 'head/count_busy',A(count,'(> b (+ Q 3))'),'unsat'
    yield 'head/count_wait',A(count,'(> w (+ Q 4))'),'unsat'
    yield 'head/count_idle_windows',A(count,'(> (+ i r) (+ (* 2 Q) 11))'),'unsat'
    # Arithmetic factorization into scalar coefficients and multiply by
    # positive tick width. Strict slack of one full round eliminates
    # inclusive endpoint/partial-interval off-by-one.
    limits=A(params,'(>= b 0)','(>= w 0)','(>= i 0)','(>= r 0)',
        '(<= b (+ Q 3))','(<= w (+ Q 4))','(<= (+ i r) (+ (* 2 Q) 11))')
    head='(+ (* (+ Q 3) B) (* (+ Q 4) W) (* 2 (+ (* 2 Q) 11)) 1)'
    yield 'head/round_budget',A(limits,f'(>= (+ (* b B) (* w W) (* 2 (+ i r))) {head})'),'unsat'
    # Independent buffered store: no publication means at most one drain
    # episode, two non-drain episodes (initial and one spent credit), at
    # most four wait intervals, eight idle intervals and one credit spend.
    interval=A(params,*(f'(>= {x} 0)' for x in ('d','a','b','w','i','r')),
        '(<= d 1)','(<= a 2)',eq('b','(+ d a)'),'(<= w (+ b 1))','(<= i (+ b w 1))','(<= r 1)')
    yield 'publication/count_busy',A(interval,'(> b 3)'),'unsat'
    yield 'publication/count_wait',A(interval,'(> w 4)'),'unsat'
    yield 'publication/count_idle_windows',A(interval,'(> (+ i r) 9)'),'unsat'
    pub='(+ (* 3 B) (* 4 W) 18 1)'
    yield 'publication/round_budget',A(interval,f'(>= (+ (* b B) (* w W) (* 2 (+ i r))) {pub})'),'unsat'
    # After Q(K+1) other publications the strict rank-decrease and
    # initial ceiling are contradictory. Arithmetic of the tally.
    yield 'publication/other_rank_count',A(params,'(>= rank1 0)','(>= rank0 0)',
        '(< rank0 (* Q (+ K 1)))','(>= m (* Q (+ K 1)))','(<= (+ rank1 m) rank0)'),'unsat'
    # Round-count composition and positive tick metric.
    yield 'combined/positive_bounds',A(params,neg(A(f'(> {head} 0)',f'(> {pub} 0)', '(> (* Q (+ K 1)) 0)'))),'unsat'
    # Algebraic simplified display formulas.
    yield 'combined/head_formula',A(params,neg(eq(head,'(+ (* (+ Q 3) (+ (* 8 N) 13)) (* 17 Q) 75)'))),'unsat'
    yield 'combined/pub_formula',A(params,neg(eq(pub,'(+ (* 24 N) 110)'))),'unsat'
    yield from ghost_goals()

def ghost_goals():
    # Ghost-only tally over actual episode categories, not new model state:
    # 0 idle, 1 waiting, 2 drain-busy, 3 architectural-busy, 4 spec-busy.
    # All conditions in step_head/step_pub follow from the checked
    # per-case contracts plus the C26 source invariant.
    def ind(g):return f'(ite {g} 1 0)'
    def cat(k,n=False):return eq('catn' if n else 'cat',str(k))
    def busy(n=False):return f'(>= {"catn" if n else "cat"} 2)'
    def ent(k):return A(neg(cat(k)),cat(k,True))
    def leave(k):return A(cat(k),neg(cat(k,True)))
    static='(>= Q 1)'
    def domain(n=False):
        x=lambda k:k+'n' if n else k
        return A(f'(<= 0 {x("cat")})',f'(<= {x("cat")} 4)',f'(<= 0 {x("length")})',f'(<= {x("length")} Q)',
                 f'(<= 0 {x("stage")})',f'(<= {x("stage")} 3)',
                 O(eq(x('used'),'0'),eq(x('used'),'1')),O(eq(x('credit'),'0'),eq(x('credit'),'1')),
                 f'(=> {cat(4,n)} (= {x("used")} 1))')
    def count(k,n=False):return k+'n' if n else k
    def tally(n=False):
        c=lambda k:count(k,n);bc=f'(+ {c("dr")} {c("ar")} {c("sp")})'
        return A(*(f'(>= {c(k)} 0)' for k in ('dc','dr','ar','sp','wa','id','ri')),
            f'(<= {c("wa")} (+ {bc} {ind(cat(1,n))}))',
            f'(<= {c("id")} (+ {bc} {c("wa")} {ind(cat(0,n))}))')
    init=A(static,domain(),eq('dc','0'),eq('ri','0'),*(eq(k,ind(cat(j))) for j,k in enumerate(('id','wa','dr','ar','sp'))))
    step=A(static,domain(),domain(True),O(eq('tick','0'),eq('tick','1')),
        f'(=> {A(busy(),busy(True))} (= cat catn))',
        f'(=> {leave(1)} {busy(True)})',f'(=> {ent(1)} {cat(0)})',
        *(eq(k+'n',f'(+ {k} {ind(ent(j))})') for j,k in enumerate(('id','wa','dr','ar','sp'))),
        eq('dcn',f'(+ dc {ind(leave(2))})'),
        eq('rin',f'(+ ri {ind(A(cat(0),cat(0,True),eq("tick","1")))})'))
    def head(n=False):
        c=lambda k:count(k,n)
        return A(tally(n),eq(c('dr'),f'(+ {c("dc")} {ind(cat(2,n))})'),eq(c('ar'),ind(cat(3,n))),
                 f'(<= (+ {c("dc")} {c("length")}) Q)',f'(<= {c("sp")} {c("used")})',
                 f'(<= (+ {c("ri")} {c("stage")}) 3)')
    hstep=A(step,'(<= lengthn length)','(<= stagen stage)','(<= used usedn)',neg(leave(3)),
         f'(=> {leave(2)} (= lengthn (- length 1)))',
         f'(=> {ent(4)} (and (= used 0) (= usedn 1)))',
         f'(=> {A(cat(0),cat(0,True),eq("tick","1"))} (< stagen stage))')
    yield 'ghost/head_initial',A(init,neg(head())),'unsat'
    yield 'ghost/head_step',A(head(),hstep,neg(head(True))),'unsat'
    # No-publication interval: drain cannot leave, at most one optional
    # credit-consuming non-drain start and possibly an initial non-drain.
    def pub(n=False):
        c=lambda k:count(k,n)
        return A(tally(n),eq(c('dr'),ind(cat(2,n))),f'(<= (+ {c("ar")} {c("sp")} {c("credit")}) 2)',
                 f'(<= (+ {c("ri")} {c("credit")}) 1)')
    pstep=A(step,neg(leave(2)),'(<= creditn credit)',
        f'(=> {O(ent(3),ent(4))} (and (= credit 1) (= creditn 0)))',
        f'(=> {A(cat(0),cat(0,True),eq("tick","1"))} (and (= credit 1) (= creditn 0)))')
    yield 'ghost/publication_initial',A(init,neg(pub())),'unsat'
    yield 'ghost/publication_step',A(pub(),pstep,neg(pub(True))),'unsat'

def main():
    p=argparse.ArgumentParser();p.add_argument('--output-dir',type=Path,required=True);p.add_argument('--timeout-ms',type=int,default=10000);a=p.parse_args()
    a.output_dir.mkdir(parents=True,exist_ok=True)
    r=[run_one((n,g,e,DECL,str(a.output_dir),a.timeout_ms)) for n,g,e in goals()]
    for x in r:print(x,flush=True)
    (a.output_dir/'summary.json').write_text(json.dumps(dict(passed=all(x['passed'] for x in r),queries=len(r),results=r),indent=2)+'\n')
    return 0 if all(x['passed'] for x in r) else 1
if __name__=='__main__':raise SystemExit(main())
