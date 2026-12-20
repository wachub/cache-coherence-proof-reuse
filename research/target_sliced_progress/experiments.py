"""Research-only SMT and exact finite-graph checks for target-relative deadline budgets.
No imports from the processor/proof models. Requires Python 3 and libz3.so.4.
"""
import argparse, ctypes, hashlib, json, platform
from pathlib import Path
from collections import Counter

def conj(*xs):
    return '(and ' + ' '.join(xs) + ')'

def neg(x): return f'(not {x})'
def dec(names, sort='Int'): return '\n'.join(f'(declare-const {x} {sort})' for x in names.split())

def solve(script):
    lib = ctypes.CDLL('libz3.so.4')
    lib.Z3_get_full_version.restype = ctypes.c_char_p
    lib.Z3_mk_config.restype = ctypes.c_void_p
    lib.Z3_mk_context.argtypes = [ctypes.c_void_p]
    lib.Z3_mk_context.restype = ctypes.c_void_p
    lib.Z3_eval_smtlib2_string.argtypes = [ctypes.c_void_p, ctypes.c_char_p]
    lib.Z3_eval_smtlib2_string.restype = ctypes.c_char_p
    lib.Z3_del_context.argtypes = [ctypes.c_void_p]
    lib.Z3_del_config.argtypes = [ctypes.c_void_p]
    cfg = lib.Z3_mk_config()
    ctx = lib.Z3_mk_context(cfg)
    try:
        return lib.Z3_eval_smtlib2_string(ctx, script.encode()).decode().strip(), lib.Z3_get_full_version().decode()
    finally:
        lib.Z3_del_context(ctx)
        lib.Z3_del_config(cfg)

def queries():
    # A successor maximum witness suffices: no cardinality or quantifier over actor count.
    d = dec('D D1 t t1 U W') + '\n' + dec('refresh', 'Bool')
    premise = conj('(>= D 1)', '(>= D1 1)', '(<= 0 t)', '(<= t D)',
                   '(= D1 t1)', '(>= U 0)', '(>= W 1)',
                   '(=> refresh (and (<= t1 W) (<= W U)))',
                   '(=> (not refresh) (<= t1 (ite (> t 0) (- t 1) 0)))')
    yield 'deadline/max_witness_descent', d, conj(premise, '(> (+ D1 1) (+ D U))'), 'unsat', ''
    yield 'deadline/positive_reset_nonvacuous', d, conj(premise, 'refresh', '(= D 1)', '(= D1 5)', '(= W 5)', '(= U 5)', '(= t 1)'), 'sat', 'D D1 t t1 U W refresh'
    yield 'deadline/no_reset_at_zero_charge', d, conj(premise,'(= U 0)','(>= D1 D)'), 'unsat',''
    yield 'deadline/unpaid_activation_mutant', d, conj('(= D 1)','(= t 0)','(= D1 5)','(= t1 5)','(= W 5)','(= U 0)','refresh','(> (+ D1 1) (+ D U))'), 'sat', 'D D1 t t1 U W refresh'
    yield 'deadline/free_stutter_mutant', dec('D D1 U'), conj('(= D 1)','(= D1 D)','(= U 0)','(> (+ D1 1) (+ D U))'),'sat','D D1 U'
    yield 'deadline/no_cover_mutant', dec('D D1 U'), conj('(= D 0)','(= D1 0)','(= U 0)','(> (+ D1 1) (+ D U))'),'sat','D D1 U'
    # Scalar telescoping lift. L,L1 are the aggregate weighted credit potential,
    # paid is the event-count charge; no need to materialize unbounded sums.
    d = dec('D D1 L L1 U paid')
    p = conj('(>= D 1)','(>= D1 1)','(>= L 0)','(>= L1 0)','(>= U 0)',
             '(<= U paid)','(<= (+ D1 1) (+ D U))','(<= (+ L1 paid) L)')
    yield 'composition/potential_descent',d,conj(p,'(> (+ D1 L1 1) (+ D L))'),'unsat',''
    # Fixed rational count system: x <= b+y/2, y <= b+x/2.
    # z,w form a lossless irrelevant SCC and receive inflow from x.
    d = dec('b x y z w')
    p = conj('(>= b 0)','(>= x 0)','(>= y 0)','(>= z 0)','(>= w 0)',
             '(<= (* 2 x) (+ (* 2 b) y))','(<= (* 2 y) (+ (* 2 b) x))',
             '(<= z (+ w x))','(<= w z)')
    yield 'slice/bounded_charge_despite_irrelevant_cycle',d,conj(p,'(> (+ (* 3 x) (* 5 y)) (* 16 b))'),'unsat',''
    yield 'slice/dual_bound_attained_in_count_relaxation',d,conj(p,'(= b 2)','(= x 4)','(= y 4)','(= z 0)','(= w 0)'),'sat','b x y z w'
    yield 'slice/irrelevant_counts_can_exceed_arbitrary_ceiling',d+'\n'+dec('M'),conj(p,'(>= M 0)','(= b 0)','(= x 0)','(= y 0)','(= z (+ M 1))','(= w z)'),'sat','b x y z w M'
    # The preceding SAT query is a concrete witness template. Universal algebraic direction:
    yield 'slice/irrelevant_ray_valid_for_any_nonnegative_M',dec('M'),conj('(>= M 0)',neg(conj('(>= (+ M 1) 0)','(<= (+ M 1) (+ M 1))'))),'unsat',''
    # Cost-relevant path from unit-gain SCC to x: x <= z, z <= w, w <= z.
    d = dec('M x z w')
    p = conj('(>= M 0)','(= x (+ M 1))','(= z x)','(= w z)')
    yield 'slice/relevant_lossless_ray_arbitrary_M',d,conj(p,neg(conj('(<= x z)','(<= z w)','(<= w z)','(> x M)'))),'unsat',''
    yield 'slice/relevant_lossless_cycle_has_no_dual',dec('lx lz lw'),conj('(>= lx 1)','(>= lz (+ lx lw))','(>= lw lz)'),'unsat',''
    # Explicit dual for two types and an irrelevant SCC. λ_x=22/3, λ_y=26/3.
    yield 'slice/dual_constraints_exact',dec('lx ly lz lw'),conj('(= lx 22)','(= ly 26)','(= lz 0)','(= lw 0)',neg(conj('(>= (* 2 lx) (+ 18 ly (* 2 lz)))','(>= (* 2 ly) (+ 30 lx))','(>= lz lw)','(>= lw lz)'))),'unsat',''
    # Concrete two-controller ledger. Credit balances cA,cB; a refresh consumes two
    # destination credits and returns one to the other controller.
    d = dec('Wa Wb D D1 a b a1 b1') + '\n' + dec('active active1','Bool')
    inv=conj('(>= Wa 1)','(>= Wb 1)','(>= a 0)','(>= b 0)','(>= D 1)','(<= D (ite active Wa Wb))')
    nextinv=conj('(>= a1 0)','(>= b1 0)','(>= D1 1)','(<= D1 (ite active1 Wa Wb))')
    P='(+ (* 3 D) (* (+ (* 2 Wa) Wb) a) (* (+ Wa (* 2 Wb)) b))'
    P1='(+ (* 3 D1) (* (+ (* 2 Wa) Wb) a1) (* (+ Wa (* 2 Wb)) b1))'
    rules = {
        'wait':conj('(> D 1)','(= D1 (- D 1))','(= a1 a)','(= b1 b)','(= active1 active)'),
        'switch_to_A':conj('(not active)','active1','(>= a 2)','(= a1 (- a 2))','(= b1 (+ b 1))','(= D1 Wa)'),
        'switch_to_B':conj('active','(not active1)','(>= b 2)','(= b1 (- b 2))','(= a1 (+ a 1))','(= D1 Wb)'),
    }
    for name,t in rules.items():
        yield 'toy/'+name+'_invariant',d,conj(inv,t,neg(nextinv)),'unsat',''
        yield 'toy/'+name+'_scaled_rank_descends',d,conj(inv,t,f'(> (+ {P1} 3) {P})'),'unsat',''
    yield 'toy/switch_witness',d,conj(inv,rules['switch_to_B'],'(= Wa 3)','(= Wb 5)','(= D 1)','(= a 2)','(= b 2)'),'sat','Wa Wb D D1 a b a1 b1 active active1'
    # An unpaid refresh (consume only one and produce one) can increase the weighted rank.
    bad=conj(inv,'active','(not active1)','(>= b 1)','(= a1 (+ a 1))',
             '(= b1 (- b 1))','(= D1 Wb)','(= Wa 3)','(= Wb 5)','(= D 1)','(= a 2)','(= b 2)')
    yield 'toy/lossless_transfer_mutant',d,conj(bad,f'(> (+ {P1} 3) {P})'),'sat','Wa Wb D D1 a b a1 b1 active active1'

def successors(s, wa, wb, spend=2, produce=1):
    active,d,a,b=s
    # A matching response is available exactly at deadline. It is terminal.
    if d == 1:
        yield 'matching_response', None
    else:
        yield 'wait', (active,d-1,a,b)
    if active == 0 and b >= spend:
        yield 'switch_to_B', (1,wb,a+produce,b-spend)
    if active == 1 and a >= spend:
        yield 'switch_to_A', (0,wa,a-spend,b+produce)

def exact(wa, wb, initial, spend=2, produce=1):
    visiting, done, path, actions = {}, {}, [], []
    class Recurring(Exception): pass
    recurrent=None
    def visit(s):
        nonlocal recurrent
        if s in visiting:
            start=visiting[s]
            recurrent={'stem_states':path[:start], 'stem_actions':actions[:start],
                       'cycle_states':path[start:]+[s], 'cycle_actions':actions[start:]}
            raise Recurring
        if s in done: return done[s]
        visiting[s]=len(path);path.append(s)
        options=[]
        for label,t in successors(s,wa,wb,spend,produce):
            actions.append(label)
            options.append(1 if t is None else 1+visit(t))
            actions.pop()
        path.pop();del visiting[s]
        if not options: raise AssertionError('unexpected deadlock')
        done[s]=max(options)
        return done[s]
    try: value=visit(initial)
    except Recurring: return {'bound':None,'lasso':recurrent,'finished_states':len(done)}
    return {'bound':value,'states':len(done)}

def main(out, timeout):
    out=Path(out);out.mkdir(parents=True,exist_ok=True);results=[]
    for name,declarations,assertion,expected,witnesses in queries():
        script=f'(set-option :timeout {timeout})\n(set-option :smt.random_seed 0)\n{declarations}\n(assert {assertion})\n(check-sat)\n'
        path=out/(name+'.smt2');path.parent.mkdir(parents=True,exist_ok=True);path.write_text(script)
        status,version=solve(script);path.with_suffix('.stdout').write_text(status+'\n')
        r=dict(name=name,status=status,expected=expected,passed=(status==expected),query_sha256=hashlib.sha256(script.encode()).hexdigest())
        if status=='sat' and witnesses:
            r['witness'],_=solve(script+f'(get-value ({witnesses}))\n')
            path.with_suffix('.model.txt').write_text(r['witness']+'\n')
        results.append(r)
        print(name,status,'expected',expected,flush=True)
    cases=[]
    # Distinct deadline pairs, both initial helpful actors, multiple symbolic-budget instantiations.
    for wa in range(1,6):
        for wb in range(1,6):
            for budget in range(5):
                for active in (0,1):
                    D0=(wa,wb)[active]
                    init=(active,D0,2*budget,2*budget)
                    result=exact(wa,wb,init)
                    predicted=D0+max(0,2*budget-1)*(wa+wb)
                    dual=D0+2*budget*(wa+wb)
                    passed=(result['bound']==predicted and predicted<=dual)
                    cases.append(dict(wa=wa,wb=wb,budget=budget,start=active,
                                      dual_bound=dual,exact_formula=predicted,passed=passed,**result))
    mutant=exact(3,5,(0,3,1,1),spend=1,produce=1)
    assert mutant['lasso']['cycle_states'][0]==mutant['lasso']['cycle_states'][-1]
    passed=all(x['passed'] for x in results+cases) and mutant['bound'] is None
    report=dict(scope='Standalone abstract deadline/credit composition; not the coherence controller',
                python=platform.python_version(),solver=version,timeout_ms=timeout,
                source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                passed=passed,smt_counts=dict(Counter(r['status'] for r in results)),
                smt_checks=results,finite_cases=len(cases),finite_states_total=sum(c['states'] for c in cases),
                finite_cases_passed=sum(c['passed'] for c in cases),finite_checks=cases,
                lossless_mutant=mutant)
    (out/'results.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:v for k,v in report.items() if k not in ('smt_checks','finite_checks')},indent=2),flush=True)
    return passed

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--output-dir',required=True)
    p.add_argument('--timeout-ms',type=int,default=5000);args=p.parse_args()
    raise SystemExit(0 if main(args.output_dir,args.timeout_ms) else 1)
