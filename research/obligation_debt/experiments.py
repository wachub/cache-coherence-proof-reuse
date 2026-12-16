"""Isolated SMT experiments: deadline debt, controlled obligation churn,
and resource-production ranks. No imports from the processor/protocol.

Python 3 + libz3.so.4. Emits exact SMT-LIB, results, SAT valuations.
Expected SAT cases are witnesses, not proof obligations.
"""
import argparse
import ctypes
import hashlib
import json
from pathlib import Path

def AND(*a): return '(and '+' '.join(a)+')' if a else 'true'
def OR(*a): return '(or '+' '.join(a)+')' if a else 'false'
def NOT(a): return f'(not {a})'
def EQ(a,b): return f'(= {a} {b})'
def IMP(a,b): return f'(=> {a} {b})'
def declare(names,sort='Int'):
    return '\n'.join(f'(declare-const {n} {sort})' for n in names.split())
def z3(script):
    lib=ctypes.CDLL('libz3.so.4')
    lib.Z3_get_full_version.restype=ctypes.c_char_p
    lib.Z3_mk_config.restype=ctypes.c_void_p
    lib.Z3_mk_context.argtypes=[ctypes.c_void_p]
    lib.Z3_mk_context.restype=ctypes.c_void_p
    lib.Z3_eval_smtlib2_string.argtypes=[ctypes.c_void_p,ctypes.c_char_p]
    lib.Z3_eval_smtlib2_string.restype=ctypes.c_char_p
    lib.Z3_del_context.argtypes=[ctypes.c_void_p]
    lib.Z3_del_config.argtypes=[ctypes.c_void_p]
    cfg=lib.Z3_mk_config()
    ctx=lib.Z3_mk_context(cfg)
    try:
        return lib.Z3_eval_smtlib2_string(ctx,script.encode()).decode().strip(),lib.Z3_get_full_version().decode()
    finally:
        lib.Z3_del_context(ctx)
        lib.Z3_del_config(cfg)

def obligations():
    # Arbitrary positive actor count n and deadlines bounded by W.
    # d0/d1 are the maximum remaining deadline of a needed actor,
    # represented by upper bounds and a witness attaining each maximum.
    decl=declare('n W a j0 j1 d0 d1')+'\n'+declare('need0 need1','(Array Int Bool)')+'\n'+declare('rem0 rem1','(Array Int Int)')
    def valid(i): return AND(f'(<= 0 {i})',f'(< {i} n)')
    def maximum(t):
        return AND(valid('j'+str(t)),f'(select need{t} j{t})',
            EQ(f'(select rem{t} j{t})',f'd{t}'),f'(<= 1 d{t})',f'(<= d{t} W)',
            f'(forall ((i Int)) {IMP(AND(valid("i"),f"(select need{t} i)"),AND(f"(<= 1 (select rem{t} i))",f"(<= (select rem{t} i) d{t})"))})')
    surviving=f'(forall ((i Int)) {IMP(AND(valid("i"),"(select need1 i)"),AND("(select need0 i)","(distinct i a)","(= (select rem1 i) (- (select rem0 i) 1))"))})'
    prem=AND('(>= n 1)','(>= W 1)',valid('a'),maximum(0),maximum(1))
    yield 'deadline/flat_rank_strict_max_descent',decl,AND(prem,surviving,'(>= d1 d0)'),'unsat',''
    # Nonvacuity: at least two actors, one surviving need with debt 2->1.
    yield 'deadline/flat_rank_nonvacuity',decl,AND(prem,surviving,'(= n 2)','(= W 3)','(= a 0)','(= j0 1)','(= j1 1)','(= d0 2)','(= d1 1)'),'sat','n W a j0 j1 d0 d1'
    ar=declare('r r1 W d d1')
    p=AND('(>= r 0)','(>= r1 0)','(>= W 1)','(<= 1 d)','(<= d W)','(<= 1 d1)','(<= d1 W)')
    bad='(>= (+ (* W r1) d1) (+ (* W r) d))'
    yield 'deadline/strict_primary_drop',ar,AND(p,'(< r1 r)',bad),'unsat',''
    yield 'deadline/equal_primary_debt_drop',ar,AND(p,'(= r1 r)','(< d1 d)',bad),'unsat',''
    yield 'deadline/mutant_free_deadline_reset',ar,AND(p,'(= r1 r)','(= r 0)','(= W 3)','(= d 1)','(= d1 3)',bad),'sat','r r1 W d d1'
    # Rank-dependent budget: prefix(r) = sum_{h<r} W_h.
    # The actual prefix inequality is a mathematical premise here.
    decl=declare('p0 p1 W0 W1 d0 d1')
    yield 'deadline/phase_weighted_prefix_drop',decl,AND('(>= p1 0)','(>= W0 1)','(>= W1 1)',
        '(<= 1 d0)','(<= d0 W0)','(<= 1 d1)','(<= d1 W1)','(>= p0 (+ p1 W1))',
        '(>= (+ p1 d1) (+ p0 d0))'),'unsat',''

    # Credit can be replenished by primary progress; K is symbolic.
    # F=(K+1)*r+c. At a primary drop, bounded refill still reduces F.
    decl=declare('r r1 c c1 K')
    p=AND('(>= r 0)','(>= r1 0)','(>= c 0)','(>= c1 0)','(>= K 0)','(<= r1 r)')
    credit='(<= c1 (+ c (* K (- r r1))))'
    bad='(>= (+ (* (+ K 1) r1) c1) (+ (* (+ K 1) r) c))'
    yield 'churn/bounded_refill_primary_drop',decl,AND(p,credit,'(< r1 r)',bad),'unsat',''
    yield 'churn/flat_primary_spends_credit',decl,AND(p,'(= r1 r)','(< c1 c)',bad),'unsat',''
    yield 'churn/mutant_excess_refill',decl,AND(p,'(= K 2)','(= r 1)','(= r1 0)','(= c 0)','(= c1 3)',bad),'sat','r r1 c c1 K'
    # Reusable one-step potential when credit/primary rank decrease or
    # when both are equal and the deadline debt strictly decreases.
    decl=declare('f f1 W d d1')
    p=AND('(>= f 0)','(>= f1 0)','(>= W 1)','(<= 1 d)','(<= d W)','(<= 1 d1)','(<= d1 W)')
    yield 'churn/combined_debt_descent',decl,AND(p,OR('(< f1 f)',AND('(= f1 f)','(< d1 d)')),
         '(>= (+ (* W f1) d1) (+ (* W f) d))'),'unsat',''

def bounded_prefix(B,W,d,h):
    """All states through h remain pending; no response in h ticks.
    Cyclic actor service, with the first required actor W-1 due in d ticks.
    Generic rank/Need transition premises, not a hard-coded execution path.
    """
    def r(i): return f'r_{i}'
    def b(i,a): return f'b_{i}_{a}'
    decl=declare(' '.join(r(i) for i in range(h+1)))+'\n'+declare(' '.join(b(i,a) for i in range(h+1) for a in range(W)),'Bool')
    terms=[EQ(r(0),B)]
    terms += [b(0,a) if a==W-1 else NOT(b(0,a)) for a in range(W)]
    for i in range(h+1):
        terms += [f'(<= 0 {r(i)})',OR(*(b(i,a) for a in range(W)))]
        if i<h:
            selected=(W-d+i)%W
            equal=EQ(r(i+1),r(i))
            terms.append(f'(<= {r(i+1)} {r(i)})')
            for a in range(W):
                terms.append(IMP(equal,IMP(b(i+1,a),b(i,a))))
            terms.append(IMP(equal,NOT(b(i+1,selected))))
    return decl,AND(*terms),' '.join(r(i) for i in range(h+1))

def prefix_checks():
    # With a continuously covering cyclic schedule, deadline bound
    # BW+d is tight in the abstract contract, not necessarily in a cache.
    cases=[(b,w,w) for b in range(3) for w in range(1,5)]+[(2,4,d) for d in (1,2,3)]
    for B,W,d in cases:
        bound=B*W+d
        for h,expected in ((bound-1,'sat'),(bound,'unsat')):
            decl,g,values=bounded_prefix(B,W,d,h)
            yield f'tight/B{B}_W{W}_d{d}_h{h}',decl,g,expected,values if expected=='sat' else ''

def migration_lasso():
    # Two actors visited in cyclic order. A missing no-new-Need premise
    # permits the needed actor to move away from the next service.
    decl=declare('n0 n1') # single needed actor per state; cardinality=1
    dom=AND('(<= 0 n0)','(< n0 2)','(<= 0 n1)','(< n1 2)')
    # If chosen actor is needed it must be removed. All ranks are 0.
    base=AND(dom,IMP('(= n0 0)','(distinct n1 0)'),IMP('(= n1 1)','(distinct n0 1)'),
        '(distinct n0 0)','(distinct n1 1)')
    yield 'migration/constant_cardinality_fair_lasso',decl,base,'sat','n0 n1'
    # No new need at equal rank means the singleton cannot change.
    yield 'migration/no_new_need_blocks_lasso',decl,AND(base,'(= n0 n1)'),'unsat',''
    # The same witness is a dynamic wait-for graph: at tick 0 actor 0
    # waits for 1; at tick 1 actor 1 waits for 0. Each graph is acyclic.
    yield 'migration/acyclic_each_state_but_no_service',decl,AND(base,'(= n0 1)','(= n1 0)'),'sat','n0 n1'
    # A fixed two-vertex topological order for both dependency edges is
    # impossible. This is a necessary obstruction, not a progress proof.
    yield 'migration/no_common_dependency_order',declare('h0 h1'),AND('(< h0 h1)','(< h1 h0)'),'unsat',''

def resource_weights():
    # A request consumes one Q and creates at most K shared-copy tokens.
    # Invalidating a shared copy creates one acknowledgement; ack consumes it.
    # Solve strict linear weight constraints for fixed K, then validate
    # actual transition effects at arbitrary nonnegative counts.
    for K in (0,1,2,4,8):
        decl=declare('wq ws wa')
        p=AND('(>= wa 1)','(>= (- ws wa) 1)',f'(>= (- wq (* {K} ws)) 1)')
        target=(2*K+1,2,1)
        yield f'weights/K{K}_minimal_witness',decl,AND(p,*(EQ(k,v) for k,v in zip(('wq','ws','wa'),target))),'sat','wq ws wa'
        yield f'weights/K{K}_no_smaller_component',decl,AND(p,OR(*(f'(< {k} {v})' for k,v in zip(('wq','ws','wa'),target)))),'unsat',''
        decl=declare('q s a q1 s1 a1 made')
        domain=AND(*(f'(>= {k} 0)' for k in 'q s a q1 s1 a1 made'.split()))
        transitions=[
            AND('(> q 0)','(= q1 (- q 1))',f'(<= made {K})','(= s1 (+ s made))','(= a1 a)'),
            AND('(> s 0)','(= q1 q)','(= s1 (- s 1))','(= a1 (+ a 1))'),
            AND('(> a 0)','(= q1 q)','(= s1 s)','(= a1 (- a 1))')]
        bad=f'(>= (+ (* {target[0]} q1) (* 2 s1) a1) (+ (* {target[0]} q) (* 2 s) a))'
        yield f'weights/K{K}_all_symbolic_counts',decl,AND(domain,OR(*transitions),bad),'unsat',''
    yield 'weights/symbolic_K_lower_bound',declare('K wq ws wa'),AND('(>= K 0)','(>= wa 1)','(>= (- ws wa) 1)','(>= (- wq (* K ws)) 1)','(< wq (+ (* 2 K) 1))'),'unsat',''
    yield 'weights/mutant_ack_recreates_shared',declare('ws wa'),AND('(>= (- ws wa) 1)','(>= (- wa ws) 1)'),'unsat',''
    # A small 4-node branching grammar. Q -> 2S+O OR 3A; S/O -> A; A -> empty.
    decl=declare('wq ws wo wa')
    p=AND('(>= wa 1)','(>= (- ws wa) 1)','(>= (- wo wa) 1)','(>= (- wq (+ (* 2 ws) wo)) 1)','(>= (- wq (* 3 wa)) 1)')
    yield 'weights/branching_grammar_witness',decl,AND(p,'(= wq 7)','(= ws 2)','(= wo 2)','(= wa 1)'),'sat','wq ws wo wa'
    yield 'weights/branching_grammar_minimal',decl,AND(p,OR('(< wq 7)','(< ws 2)','(< wo 2)','(< wa 1)')),'unsat',''


def round_debt():
    # Arbitrary order inside each round, not necessarily cyclic.
    # s is remaining ticks of current round, z=1 iff Need intersects seen.
    decl=declare('W r r1 s s1 z z1')
    p=AND('(>= W 1)','(>= r 0)','(>= r1 0)','(<= r1 r)','(<= 1 s)','(<= s W)',
        '(<= 1 s1)','(<= s1 W)','(<= 0 z)','(<= z 1)','(<= 0 z1)','(<= z1 1)')
    bad='(>= (+ (* W r1) s1 (* W z1)) (+ (* W r) s (* W z)))'
    nonreset=AND('(> s 1)','(= s1 (- s 1))')
    reset=AND('(= s 1)','(= s1 W)','(= z1 0)')
    for name,g in [
        ('equal_no_reset',AND(nonreset,'(= r1 r)','(<= z1 z)')),
        ('rank_drop_no_reset',AND(nonreset,'(< r1 r)')),
        ('equal_reset',AND(reset,'(= r1 r)','(= z 1)')),
        ('rank_drop_reset',AND(reset,'(< r1 r)'))]:
        yield 'round_debt/'+name,decl,AND(p,g,bad),'unsat',''
    yield 'round_debt/mutant_reset_without_debt',decl,AND(p,reset,'(= r1 r)','(= z 0)','(= W 3)',bad),'sat','W r r1 s s1 z z1'
    # Pointwise arbitrary-actor mask bridge; j is any successor need.
    decl=declare('n a j')+'\n'+declare('seen need need1','(Array Int Bool)')
    valid=lambda i: AND(f'(<= 0 {i})',f'(< {i} n)')
    p=AND('(>= n 1)',valid('a'),valid('j'),NOT('(select seen a)'),
        '(select need1 j)',
        f'(forall ((i Int)) {IMP(AND(valid("i"),"(select need1 i)"),AND("(select need i)","(distinct i a)"))})')
    no_debt=f'(forall ((i Int)) {IMP(valid("i"),NOT(AND("(select need i)","(select seen i)")))})'
    all_marked=f'(forall ((i Int)) {IMP(valid("i"),OR("(select seen i)","(= i a)"))})'
    yield 'round_debt/no_new_seen_debt_at_equal_rank',decl,AND(p,no_debt,OR('(select seen j)','(= j a)')),'unsat',''
    yield 'round_debt/equal_rank_reset_requires_old_seen_debt',decl,AND(p,no_debt,all_marked),'unsat',''

def round_prefix(B,W,s,z,h):
    """Exact finite visitation mask, nondeterministic permutation per round.
    Request persists in every state; rank/Need are otherwise unconstrained.
    Start with first W-s actors marked, and one need of chosen debt class.
    """
    def r(i): return f'r_{i}'
    def n(i,a): return f'n_{i}_{a}'
    def m(i,a): return f'm_{i}_{a}'
    def a(i): return f'a_{i}'
    decl=declare(' '.join([r(i) for i in range(h+1)]+[a(i) for i in range(h)]))+'\n'+declare(' '.join(f(i,j) for f in (n,m) for i in range(h+1) for j in range(W)),'Bool')
    needed=0 if z else W-1
    terms=[EQ(r(0),B)]
    for j in range(W):
        terms.extend([m(0,j) if j<W-s else NOT(m(0,j)),n(0,j) if j==needed else NOT(n(0,j))])
    for i in range(h+1):
        terms.extend([f'(<= 0 {r(i)})',OR(*(n(i,j) for j in range(W)))])
        if i==h: continue
        terms.extend([f'(<= 0 {a(i)})',f'(< {a(i)} {W})',f'(<= {r(i+1)} {r(i)})'])
        mark=[OR(m(i,j),EQ(a(i),j)) for j in range(W)]
        reset=AND(*mark)
        same=EQ(r(i+1),r(i))
        for j in range(W):
            terms.extend([IMP(EQ(a(i),j),NOT(m(i,j))),
                EQ(m(i+1,j),AND(NOT(reset),mark[j])),
                IMP(same,IMP(n(i+1,j),AND(n(i,j),NOT(EQ(a(i),j)))))])
    vals=' '.join([r(i) for i in range(h+1)]+[a(i) for i in range(h)])
    return decl,AND(*terms),vals

def round_prefix_checks():
    cases=[(B,W,s,z) for B,W in ((0,2),(1,2),(1,3),(2,3))
        for s in range(1,W+1) for z in (0,1) if z==0 or s<W]
    for B,W,s,z in cases:
        bound=B*W+s+W*z
        for h,expected in ((bound-1,'sat'),(bound,'unsat')):
            decl,g,vals=round_prefix(B,W,s,z,h)
            yield f'round_tight/B{B}_W{W}_s{s}_z{z}_h{h}',decl,g,expected,vals if expected=='sat' else ''

def schedule_realizability():
    # Known pinwheel scheduling obstruction (2,3,k) for finite k.
    # Any interior C forces both neighboring slots to be A (period 2),
    # violating B's period-3 window. This is a horizon-independent proof.
    decl=declare('left center right')
    dom=AND(*(AND(f'(<= 0 {k})',f'(< {k} 3)') for k in ('left','center','right')))
    local=AND(dom,OR('(= left 0)','(= center 0)'),OR('(= center 0)','(= right 0)'),
              OR('(= left 1)','(= center 1)','(= right 1)'))
    yield 'schedule/no_interior_C_with_periods_2_3',decl,AND(local,'(= center 2)'),'unsat',''
    yield 'schedule/A_B_local_window_is_feasible',decl,local,'sat','left center right'
    def periodic(periods,P):
        names=[f't_{i}' for i in range(P)]
        terms=[AND(f'(<= 0 {k})',f'(< {k} {len(periods)})') for k in names]
        for a,w in enumerate(periods):
            for i in range(P):
                terms.append(OR(*(EQ(names[(i+j)%P],a) for j in range(w))))
        return declare(' '.join(names)),AND(*terms),' '.join(names)
    for periods,P,expected in [((2,3,7),7,'unsat'),((2,4,4),4,'sat'),
                               ((2,4,5),4,'sat'),((3,3,3),3,'sat'),((2,4,4),3,'unsat')]:
        decl,g,vals=periodic(periods,P)
        yield 'schedule/periods_'+'_'.join(map(str,periods))+f'_P{P}',decl,g,expected,vals if expected=='sat' else ''


def run(output,timeout):
    out=Path(output);out.mkdir(parents=True,exist_ok=True)
    results=[]
    queries=list(obligations())+list(prefix_checks())+list(migration_lasso())+list(resource_weights())+list(round_debt())+list(round_prefix_checks())+list(schedule_realizability())
    for name,decl,goal,expected,values in queries:
        base=f'(set-option :timeout {timeout})\n(set-option :smt.random_seed 0)\n{decl}\n(assert {goal})\n(check-sat)\n'
        path=out/(name+'.smt2');path.parent.mkdir(parents=True,exist_ok=True)
        path.write_text(base)
        status,version=z3(base)
        witness=None
        if status=='sat' and values:
            modelscript=base+f'(get-value ({values}))\n'
            witness,_=z3(modelscript)
            path.with_suffix('.model.txt').write_text(witness+'\n')
        path.with_suffix('.stdout').write_text(status+'\n')
        result=dict(name=name,status=status,expected=expected,passed=status==expected,sha256=hashlib.sha256(base.encode()).hexdigest())
        if witness is not None: result['witness']=witness
        results.append(result)
        print(name,status,'expected',expected,flush=True)
    report=dict(solver=version,passed=all(r['passed'] for r in results),checks=results,
        expected_sat=sum(r['expected']=='sat' for r in results),expected_unsat=sum(r['expected']=='unsat' for r in results),
        scope='Isolated abstract theory experiments; not a processor proof')
    (out/'summary.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:v for k,v in report.items() if k!='checks'}),flush=True)
    return report

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output-dir',required=True)
    parser.add_argument('--timeout-ms',type=int,default=5000)
    args=parser.parse_args()
    raise SystemExit(0 if run(args.output_dir,args.timeout_ms)['passed'] else 1)
