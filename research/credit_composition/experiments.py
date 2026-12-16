"""Independent abstract credit/progress laboratory. No main protocol imports.
A saturated finite credit pool, bounded bypass, work transfer, and cost refinement.
"""
import argparse,ctypes,hashlib,json,itertools
from pathlib import Path

def A(*x): return '(and '+' '.join(x)+')' if x else 'true'
def O(*x): return '(or '+' '.join(x)+')' if x else 'false'
def neg(x): return f'(not {x})'
def eq(x,y): return f'(= {x} {y})'
def ite(c,x,y): return f'(ite {c} {x} {y})'
def add(*x): return '(+ '+' '.join(map(str,x))+')' if len(x)>1 else str(x[0]) if x else '0'
def dec(names,sort='Int'): return '\n'.join(f'(declare-const {k} {sort})' for k in names.split())
def z3(script):
    lib=ctypes.CDLL('libz3.so.4');lib.Z3_get_full_version.restype=ctypes.c_char_p
    lib.Z3_mk_config.restype=ctypes.c_void_p
    lib.Z3_mk_context.argtypes=[ctypes.c_void_p];lib.Z3_mk_context.restype=ctypes.c_void_p
    lib.Z3_eval_smtlib2_string.argtypes=[ctypes.c_void_p,ctypes.c_char_p];lib.Z3_eval_smtlib2_string.restype=ctypes.c_char_p
    lib.Z3_del_context.argtypes=[ctypes.c_void_p];lib.Z3_del_config.argtypes=[ctypes.c_void_p]
    cfg=lib.Z3_mk_config();ctx=lib.Z3_mk_context(cfg)
    try: return lib.Z3_eval_smtlib2_string(ctx,script.encode()).decode().strip(),lib.Z3_get_full_version().decode()
    finally: lib.Z3_del_context(ctx);lib.Z3_del_config(cfg)

def local_credit():
    # q is a nonnegative quota of future slot releases counted toward target.
    # While target remains waiting, all completed slots are refilled immediately.
    # A quota of zero contributes no deadline obligation.
    d=dec('H B r r1 q q1 done')
    pre=A('(>= H 1)','(>= B 1)','(<= 1 r)','(<= r H)','(<= 1 r1)','(<= r1 H)','(>= q 0)',
        '(=> (> q 0) (<= (+ r (* (- q 1) H)) B))',
        eq('done',ite('(= r 1)','1','0')),
        eq('q1',ite(A('(= done 1)','(> q 0)'),'(- q 1)','q')),
        '(=> (= done 0) (= r1 (- r 1)))')
    yield 'quota/pointwise_deadline_preserved',d,A(pre,'(> q1 0)','(> (+ r1 (* (- q1 1) H)) (- B 1))'),'unsat',''
    yield 'quota/nonnegative',d,A(pre,'(< q1 0)'),'unsat',''
    yield 'quota/consumes_at_most_one_release',d,A(pre,'(> (- q q1) done)'),'unsat',''
    yield 'quota/no_positive_quota_at_zero_budget',d,A('(>= H 1)','(<= 1 r)','(>= q 1)','(<= (+ r (* (- q 1) H)) 0)'),'unsat',''
    yield 'quota/nonvacuous_refill',d,A(pre,'(= H 3)','(= B 7)','(= r 1)','(= q 3)','(= r1 3)'),'sat','H B r r1 q q1 done'
    # Pure aggregate arithmetic. k releases, y bypasses by younger work.
    d=dec('p b p1 b1 k y Q Q1 lost')
    pre=A('(>= p 0)','(>= b 0)','(>= p1 0)','(>= b1 0)','(>= k 0)','(<= 0 y)','(<= y k)','(<= y b)',
        eq('p1','(- p (- k y))'),eq('b1','(- b y)'),
        '(>= Q (+ p b 1))','(<= 0 lost)','(<= lost k)',eq('Q1','(- Q lost)'))
    yield 'quota/aggregate_coverage_preserved',d,A(pre,'(< Q1 (+ p1 b1 1))'),'unsat',''
    yield 'quota/every_nontarget_release_spends_rank',d,A(pre,'(not (= (+ p1 b1) (- (+ p b) k)))'),'unsat',''
    yield 'quota/too_many_releases_forces_target',d,A(pre,'(> k (+ p b))'),'unsat',''
    # Weakening bypass charge admits an infinite repeat of one active job.
    yield 'quota/mutant_unpaid_bypass',dec('p p1 b b1 k y'),A('(= p 0)','(= p1 p)','(= b 0)','(= b1 b)','(= k 1)','(= y 1)'),'sat','p p1 b b1 k y'
    # A delayed credit return is not a service opportunity.
    yield 'quota/mutant_reserved_but_idle',dec('r r1 p b'),A('(= r 1)','(= r1 r)','(= p 0)','(= b 0)'),'sat','r r1 p b'
    # State-dependent quotas express order-statistic supply without division.
    # Conservative uniform bound with q_i <= ceil((p+b+1)/T).
    d=dec('H r q M B')
    yield 'quota/uniform_quota_fits',d,A('(>= H 1)','(<= 1 r)','(<= r H)','(<= 1 q)','(<= q M)',eq('B','(* H M)'),'(> (+ r (* (- q 1) H)) B)'),'unsat',''

def bound(H,res,p,b):
    # kth earliest pessimistic release. At ties each slot contributes one.
    k=p+b+1
    times=sorted(r+j*H for r in res for j in range(k))
    return times[k-1]

def prefix(H,res,p,b,h):
    T=len(res)
    def r(i,j): return f'r{i}_{j}'
    def P(i): return f'p{i}'
    def B(i): return f'b{i}'
    def y(i): return f'y{i}'
    names=[r(i,j) for i in range(h+1) for j in range(T)]+[f(i) for i in range(h+1) for f in (P,B)]+[y(i) for i in range(h)]
    terms=[eq(P(0),p),eq(B(0),b)]+[eq(r(0,j),v) for j,v in enumerate(res)]
    for i in range(h+1):
        terms.extend([f'(>= {P(i)} 0)',f'(>= {B(i)} 0)'])
        for j in range(T):
            terms.extend([f'(<= 1 {r(i,j)})',f'(<= {r(i,j)} {H})'])
        if i==h: continue
        k=add(*(ite(eq(r(i,j),1),1,0) for j in range(T)))
        terms.extend([f'(<= 0 {y(i)})',f'(<= {y(i)} {k})',f'(<= {y(i)} {B(i)})',
             eq(P(i+1),f'(- {P(i)} (- {k} {y(i)}))'),eq(B(i+1),f'(- {B(i)} {y(i)})')])
        for j in range(T):
            terms.append(f'(=> (> {r(i,j)} 1) (= {r(i+1,j)} (- {r(i,j)} 1)))')
    return dec(' '.join(names)),A(*terms),' '.join(P(i) for i in range(h+1))+' '+' '.join(B(i) for i in range(h+1))

def credit_prefixes():
    # Every residual vector for two slots of maximum service 3, p+b=3;
    # plus varied slot counts, ranks, bypass split, and asynchronous residuals.
    cases=[(3,rs,p,3-p) for rs in itertools.product(range(1,4),repeat=2) for p in (0,1,3)]
    cases += [(2,(2,),3,2),(3,(3,3,3),5,1),(4,(1,3,4),2,1),
              (4,(1,1,4),0,0),(4,(4,4,4),0,0),(3,(1,2,3,3),7,2)]
    for H,res,p,b in cases:
        limit=bound(H,res,p,b)
        name=f'H{H}_r'+''.join(map(str,res))+f'_p{p}_b{b}'
        for h,expected in ((limit-1,'sat'),(limit,'unsat')):
            d,g,v=prefix(H,res,p,b,h)
            yield 'credit_prefix/'+name+f'_h{h}',d,g,expected,v if expected=='sat' else ''

def transfer():
    # Integer batch rewrites: a X -> b Y, c Y -> d X.
    # Existence of positive linear strict ranks iff ac>bd.
    # Test both symbolic algebraic certificate and concrete examples.
    d=dec('a b c d')
    p=A('(>= a 1)','(>= c 1)','(>= b 0)','(>= d 0)','(> (* a c) (* b d))')
    wx='(+ c b)';wy='(+ a d)'
    yield 'transfer/symbolic_constructive_weights',d,A(p,O(f'(< (- (* a {wx}) (* b {wy})) 1)',f'(< (- (* c {wy}) (* d {wx})) 1)')),'unsat',''
    # Necessary condition by adding the two inequalities after multiplying by c,b.
    # Split b=0, for which ac<=bd is already impossible.
    d=dec('a b c d wx wy')
    p=A('(>= a 1)','(>= c 1)','(>= b 0)','(>= d 0)','(>= wx 1)','(>= wy 1)',
        '(>= (- (* a wx) (* b wy)) 1)','(>= (- (* c wy) (* d wx)) 1)')
    yield 'transfer/noncontractive_impossible',d,A(p,'(<= (* a c) (* b d))'),'unsat',''
    for a,b,c,dd in [(2,1,2,1),(3,4,3,2),(1,1,1,1),(1,2,1,2),(4,0,1,7),(3,5,5,2),(2,3,3,2)]:
        gain=a*c-b*dd
        d=dec('wx wy')
        p=A('(>= wx 1)','(>= wy 1)',f'(>= (- (* {a} wx) (* {b} wy)) 1)',f'(>= (- (* {c} wy) (* {dd} wx)) 1)')
        name=f'{a}_{b}_{c}_{dd}'
        yield 'transfer/weights_'+name,d,p,'sat' if gain>0 else 'unsat','wx wy' if gain>0 else ''
        if gain>0:
            d=dec('x y x1 y1');wx=c+b;wy=a+dd
            t=O(A(f'(>= x {a})',eq('x1',f'(- x {a})'),eq('y1',f'(+ y {b})')),
                A(f'(>= y {c})',eq('y1',f'(- y {c})'),eq('x1',f'(+ x {dd})')))
            yield 'transfer/all_counts_'+name,d,A('(>= x 0)','(>= y 0)',t,
                f'(>= (+ (* {wx} x1) (* {wy} y1)) (+ (* {wx} x) (* {wy} y)))'),'unsat',''
    # Three-node cycle with contraction. 2X -> Y, 2Y -> Z, 2Z -> X.
    d=dec('wx wy wz')
    p=A('(>= wx 1)','(>= wy 1)','(>= wz 1)','(>= (- (* 2 wx) wy) 1)',
        '(>= (- (* 2 wy) wz) 1)','(>= (- (* 2 wz) wx) 1)')
    yield 'transfer/cyclic_but_contracting',d,A(p,'(= wx 1)','(= wy 1)','(= wz 1)'),'sat','wx wy wz'
    # Important: no enabled rewrite is not equivalent to all work completed.
    yield 'transfer/strict_rank_does_not_imply_totality',dec('x y z'),A('(= x 1)','(= y 1)','(= z 1)','(< x 2)','(< y 2)','(< z 2)'),'sat','x y z'
    # Guarded cycle: X -> Y only before flag, Y -> X sets flag.
    # Count-only linear weights fail, but phase-sensitive rank 2*flagDebt+X indicator
    # (actually ranks 3,2,1 for X1,Y1,X0; terminal X0 can then respond).
    yield 'transfer/guarded_cycle_count_template_fails',dec('wx wy'),A('(>= (- wx wy) 1)','(>= (- wy wx) 1)'),'unsat',''
    d=dec('x f x1 f1')
    # x=1 means X, x=0 means Y; f=1 means return is still allowed.
    # X1 -> Y1 -> X0; X0 is response-ready, not an internal rewrite.
    t=O(A('(= x 1)','(= f 1)','(= x1 0)','(= f1 1)'),
        A('(= x 0)','(= f 1)','(= x1 1)','(= f1 0)'))
    yield 'transfer/guarded_cycle_phase_rank',d,A(t,'(>= (+ (* 2 f1) x1) (+ (* 2 f) x))'),'unsat',''

def composition():
    # Amortized concrete cost <= scale * abstract potential descent + debt spend.
    d=dec('v v1 debt debt1 scale cost')
    pre=A('(>= v 0)','(>= v1 0)','(>= debt 0)','(>= debt1 0)','(>= scale 1)','(>= cost 1)',
        '(<= cost (+ (* scale (- v v1)) (- debt debt1)))')
    yield 'composition/cost_potential_descent',d,A(pre,'(< (- (+ (* scale v) debt) (+ (* scale v1) debt1)) cost)'),'unsat',''
    yield 'composition/stutter_spends_debt',d,A(pre,eq('v','v1'),'(>= debt1 debt)'),'unsat',''
    yield 'composition/abstract_rank_increase_can_be_paid',d,A(pre,'(= v 1)','(= v1 2)','(= scale 3)','(= debt 4)','(= debt1 0)','(= cost 1)'),'sat','v v1 scale debt debt1 cost'
    # Compose two affine contracts. Same semantic event identity is a separate premise.
    d=dec('v v1 d d1 e e1 a b middle concrete')
    p=A('(>= a 1)','(>= b 1)','(>= concrete 1)','(>= middle 0)',
        '(<= middle (+ (* a (- v v1)) (- d d1)))',
        '(<= concrete (+ (* b middle) (- e e1)))')
    yield 'composition/two_layers_symbolic',d,A(p,'(> concrete (+ (* (* a b) (- v v1)) (* b (- d d1)) (- e e1)))'),'unsat',''
    yield 'composition/mutant_forget_inner_debt',d,A(p,'(= a 1)','(= b 2)','(= v 2)','(= v1 2)','(= d 1)','(= d1 0)','(= e 0)','(= e1 0)','(= middle 1)','(= concrete 2)',
        '(> concrete (+ (* (* a b) (- v v1)) (- e e1)))'),'sat','v v1 d d1 e e1 a b middle concrete'
    # Request may disappear without the correct event even though descent holds.
    yield 'composition/mutant_unsound_response',dec('pending pending1 abstract_response concrete_response','Bool'),A('pending','(not pending1)','abstract_response','(not concrete_response)'),'sat','pending pending1 abstract_response concrete_response'


def escape_pool():
    # Two resources, opposing acquisition orders. x holds A only,
    # y holds B only, z holds both. Complete means release both.
    d=dec('C D x y z x1 y1 z1 b b1')
    def inv(x,y,z):
        return A(f'(>= {x} 0)',f'(>= {y} 0)',f'(>= {z} 0)',
                 f'(<= (+ {x} {z}) C)',f'(<= (+ {y} {z}) D)')
    def escape(x,y,z):
        return O(f'(> {z} 0)',f'(< (+ {x} {z}) C)',f'(< (+ {y} {z}) D)')
    def work(x,y,z): return f'(+ (* 2 {x}) (* 2 {y}) {z})'
    pre=A('(>= C 1)','(>= D 1)',inv('x','y','z'))
    gX=A('(> x 0)','(< (+ y z) D)')
    gY=A('(> y 0)','(< (+ x z) C)')
    gZ='(> z 0)'
    nonempty='(> (+ x y z) 0)'
    dr=O(gX,gY,gZ)
    yield 'escape/exact_deadlock_characterization',d,A(pre,nonempty,
        f'(xor {neg(dr)} {neg(escape("x","y","z"))})'),'unsat',''
    yield 'escape/conservation_alone_deadlock',d,A(pre,'(= C 2)','(= D 2)','(= x C)','(= y D)','(= z 0)',neg(dr)),'sat','C D x y z'
    yield 'escape/safe_nonempty_has_drain',d,A(pre,escape('x','y','z'),nonempty,neg(dr)),'unsat',''
    # Every actual productive step. No fairness assumption in these local checks.
    rules=[
        ('promote_x',A(gX,eq('x1','(- x 1)'),eq('y1','y'),eq('z1','(+ z 1)'))),
        ('promote_y',A(gY,eq('x1','x'),eq('y1','(- y 1)'),eq('z1','(+ z 1)'))),
        ('finish',A(gZ,eq('x1','x'),eq('y1','y'),eq('z1','(- z 1)'))),
        ('admit_x',A('(< (+ x z) C)',eq('x1','(+ x 1)'),eq('y1','y'),eq('z1','z'))),
        ('admit_y',A('(< (+ y z) D)',eq('x1','x'),eq('y1','(+ y 1)'),eq('z1','z')))]
    for name,t in rules:
        ctx=A(pre,escape('x','y','z'),t)
        yield 'escape/'+name+'_capacity',d,A(ctx,neg(inv('x1','y1','z1'))),'unsat',''
        if name.startswith('admit'):
            # Admission policy is exactly the poststate escape guard;
            # the unguarded version can produce a deadlock.
            yield 'escape/'+name+'_unguarded_mutant',d,A(ctx,neg(escape('x1','y1','z1')),
                 '(= C 2)','(= D 2)'),'sat','C D x y z x1 y1 z1'
            ctx=A(ctx,escape('x1','y1','z1'),'(>= b 1)',eq('b1','(- b 1)'))
        else:
            yield 'escape/'+name+'_escape_preserved',d,A(ctx,neg(escape('x1','y1','z1'))),'unsat',''
            yield 'escape/'+name+'_exact_drain_work',d,A(ctx,neg(eq(work('x1','y1','z1'),f'(- {work("x","y","z")} 1)'))),'unsat',''
            ctx=A(ctx,'(>= b 0)',eq('b1','b'))
        yield 'escape/'+name+'_arrival_credit_descent',d,A(ctx,
            f'(>= (+ {work("x1","y1","z1")} (* 3 b1)) (+ {work("x","y","z")} (* 3 b)))'),'unsat',''
    yield 'escape/closed_work_ceiling',d,A(pre,f'(> {work("x","y","z")} (* 2 (+ C D)))'),'unsat',''
    # If x/y are single holds and z=0, the only unsafe admission is
    # consuming the last free unit when the opposite pool is saturated.
    yield 'escape/admit_x_guard_equivalence',d,A(pre,escape('x','y','z'),'(< (+ x z) C)',
        eq('x1','(+ x 1)'),eq('y1','y'),eq('z1','z'),
        f'(xor {neg(escape("x1","y1","z1"))} (and (= z 0) (= (+ x 1) C) (= y D)))'),'unsat',''


def run(out,timeout):
    out=Path(out);out.mkdir(parents=True,exist_ok=True);results=[]
    for name,d,g,expected,values in itertools.chain(local_credit(),credit_prefixes(),transfer(),composition(),escape_pool()):
        script=f'(set-option :timeout {timeout})\n(set-option :smt.random_seed 0)\n{d}\n(assert {g})\n(check-sat)\n'
        p=out/(name+'.smt2');p.parent.mkdir(parents=True,exist_ok=True);p.write_text(script)
        status,version=z3(script);p.with_suffix('.stdout').write_text(status+'\n')
        row=dict(name=name,status=status,expected=expected,passed=status==expected,sha256=hashlib.sha256(script.encode()).hexdigest())
        if status=='sat' and values:
            witness,_=z3(script+f'(get-value ({values}))\n')
            row['witness']=witness;p.with_suffix('.model.txt').write_text(witness+'\n')
        results.append(row);print(name,status,'expected',expected,flush=True)
    report=dict(solver=version,passed=all(r['passed'] for r in results),checks=results,
        expected_sat=sum(r['expected']=='sat' for r in results),expected_unsat=sum(r['expected']=='unsat' for r in results),
        scope='Independent abstract credit-pool, work-transfer and weighted refinement theory')
    (out/'summary.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:v for k,v in report.items() if k!='checks'}),flush=True)
    return report
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--output-dir',required=True);p.add_argument('--timeout-ms',type=int,default=10000);args=p.parse_args()
    raise SystemExit(0 if run(args.output_dir,args.timeout_ms)['passed'] else 1)
