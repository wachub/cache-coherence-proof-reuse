"""Independent credit-pool toy model. Python 3 + local libz3 (no bindings).
Run: python research/slack_reachability/experiments.py
No cache protocol imports. SMT uses unbounded integer capacities/counts at fixed n.
"""
import ctypes as C
import ctypes.util
import hashlib
from functools import lru_cache
from itertools import product
import json
import platform

def row_counts(n, cap):
    return [r for r in product(range(cap+1), repeat=n) if sum(r) <= cap]

def slack(c, s):
    return tuple(c[i]-sum(s[i]) for i in range(len(c)))

def dist(c, s):
    f=slack(c,s)
    d=[0 if x>0 else None for x in f]
    for k in range(1,len(c)):
        old=d[:]
        for i,row in enumerate(s):
            if d[i] is None and any(x and old[j] is not None for j,x in enumerate(row)):
                d[i]=k
    return tuple(d)

def mutate(s,i,j,delta):
    return tuple(tuple(x+(delta if (a,b)==(i,j) else 0) for b,x in enumerate(row))
                 for a,row in enumerate(s))

def enabled(c,s):
    f=slack(c,s)
    return [(i,j) for i,row in enumerate(s) for j,x in enumerate(row) if x and f[j]>0]

def exhaustive(c):
    n=len(c)
    @lru_cache(None)
    def drains(s):
        if not any(map(sum,s)): return True
        return any(drains(mutate(s,i,j,-1)) for i,j in enabled(c,s))
    @lru_cache(None)
    def target_min(s,a,b):
        # A distinguished instance among identical (a,b) requests.
        if not s[a][b]: raise AssertionError("target missing")
        e=enabled(c,s)
        if (a,b) in e: return 1
        costs=[t+1 for i,j in e if (t:=target_min(mutate(s,i,j,-1),a,b)) is not None]
        return min(costs,default=None)
    stats=dict(capacities=c,states=0,safe=0,unsafe=0,completion_edges=0,admissions=0,
               last_credit_admissions=0,rejected_last_credit=0,target_checks=0)
    for s in product(*(row_counts(n,x) for x in c)):
        stats['states']+=1
        d=dist(c,s)
        safe=all(x is not None for x in d)
        assert safe == drains(s), (c,s,d)
        stats['safe' if safe else 'unsafe']+=1
        if safe:
            for i,j in enabled(c,s):
                ns=mutate(s,i,j,-1)
                assert drains(ns)
                nd=dist(c,ns)
                # Completion cannot increase distance, despite deleting its edge.
                assert all(y is not None and y<=x for x,y in zip(d,nd))
                stats['completion_edges']+=1
            for i,row in enumerate(s):
                for j,x in enumerate(row):
                    if x:
                        assert target_min(s,i,j)==d[j]+1,(c,s,i,j,d)
                        stats['target_checks']+=1
            f=slack(c,s)
            for i in range(n):
                if f[i]==0: continue
                for j in range(n):
                    ns=mutate(s,i,j,1)
                    verdict=f[i]>=2 or dist(c,ns)[i] is not None
                    assert verdict==drains(ns),(c,s,i,j)
                    stats['admissions']+=1
                    if f[i]==1:
                        stats['last_credit_admissions']+=1
                        stats['rejected_last_credit']+=int(not verdict)
    return stats

def smt_tests():
    lib=C.CDLL(ctypes.util.find_library('z3') or 'libz3.so.4')
    for name,args,result in [
        ('Z3_mk_config',[],C.c_void_p),
        ('Z3_mk_context',[C.c_void_p],C.c_void_p),
        ('Z3_del_config',[C.c_void_p],None),
        ('Z3_del_context',[C.c_void_p],None),
        ('Z3_eval_smtlib2_string',[C.c_void_p,C.c_char_p],C.c_char_p),
        ('Z3_get_full_version',[],C.c_char_p),
    ]:
        fn=getattr(lib,name); fn.argtypes=args; fn.restype=result
    def AND(xs): return '(and '+' '.join(xs)+')' if xs else 'true'
    def OR(xs): return '(or '+' '.join(xs)+')' if xs else 'false'
    def NOT(x): return f'(not {x})'
    def IMP(x,y): return f'(=> {x} {y})'
    def eq(x,y): return f'(= {x} {y})'
    def pos(x): return f'(> {x} 0)'
    def ge(x,y): return f'(>= {x} {y})'
    def define(name,body,typ='Bool'): return f'(define-fun {name} () {typ} {body})'
    results=[]
    for n in (2,3,4):
        decl=[]; bounds=[]
        for i in range(n):
            decl.append(f'(declare-const c{i} Int)'); bounds.append(pos(f'c{i}'))
            for j in range(n):
                decl.append(f'(declare-const x{i}_{j} Int)'); bounds.append(ge(f'x{i}_{j}',0))
            decl.append(define(f'f{i}',f'(- c{i} (+ 0 '+' '.join(f'x{i}_{j}' for j in range(n))+'))','Int'))
            bounds.append(ge(f'f{i}',0))
        def graph(prefix,delta=0,a=0,b=1):
            lines=[]
            for i in range(n):
                lines.append(define(f'{prefix}f{i}',f'(- f{i} {delta})' if i==a else f'f{i}','Int'))
                for j in range(n):
                    lines.append(define(f'{prefix}x{i}_{j}',f'(+ x{i}_{j} {delta})' if (i,j)==(a,b) and delta>=0 else f'(- x{i}_{j} {-delta})' if (i,j)==(a,b) else f'x{i}_{j}','Int'))
                lines.append(define(f'{prefix}r0_{i}',pos(f'{prefix}f{i}')))
            for k in range(1,n):
                for i in range(n):
                    lines.append(define(f'{prefix}r{k}_{i}',OR([f'{prefix}r{k-1}_{i}']+[
                        AND([pos(f'{prefix}x{i}_{j}'),f'{prefix}r{k-1}_{j}']) for j in range(n)])))
            lines.append(define(f'{prefix}safe',AND([f'{prefix}r{n-1}_{i}' for i in range(n)])))
            return lines
        base=decl+graph('o')
        def check(name,extra,formula,expect):
            query='\n'.join(['(set-option :timeout 5000)']+base+extra+
                  [f'(assert {AND(bounds)})',f'(assert {formula})','(check-sat)'])
            cfg=lib.Z3_mk_config(); ctx=lib.Z3_mk_context(cfg); lib.Z3_del_config(cfg)
            try:
                answer=lib.Z3_eval_smtlib2_string(ctx,query.encode()).decode().strip()
            finally: lib.Z3_del_context(ctx)
            assert answer==expect,(name,answer)
            results.append(dict(n=n,name=name,status=answer,sha256=hashlib.sha256(query.encode()).hexdigest()))
        cuts=[]
        for mask in range(1,1<<n):
            subset=[i for i in range(n) if mask>>i&1]
            cuts.append(AND([eq(f'f{i}',0) for i in subset]+
                            [eq(f'x{i}_{j}',0) for i in subset for j in range(n) if j not in subset]))
        check('closed_saturated_cut_equivalence',[],NOT(eq('osafe',NOT(OR(cuts)))),'unsat')
        # Arbitrary distinct indices by symmetry, plus self-target case.
        for a,b in ((0,1),(0,0)):
            p=graph('p',1,a,b)
            guard=OR([ge(f'f{a}',2),f'pr{n-1}_{a}'])
            check(f'local_admission_iff_{a}_{b}',p,AND(['osafe',pos(f'f{a}'),NOT(eq('psafe',guard))]),'unsat')
            check(f'completion_distance_monotone_{a}_{b}',graph('p',-1,a,b),
                  AND([pos(f'x{a}_{b}'),pos(f'f{b}'),OR([AND([f'or{k}_{i}',NOT(f'pr{k}_{i}')])
                       for i in range(n) for k in range(n)])]),'unsat')
        check('safe_state_has_enabled_if_nonempty',[],AND(['osafe',
              OR([pos(f'x{i}_{j}') for i in range(n) for j in range(n)]),
              NOT(OR([AND([pos(f'x{i}_{j}'),pos(f'f{j}')]) for i in range(n) for j in range(n)]))]),'unsat')
        check('cycle_safe_witness',[],AND(['osafe',pos('x0_1'),pos('x1_0')]),'sat')
        check('unsafe_admission_mutant',graph('p',1),AND(['osafe',eq('f0',1),NOT('psafe')]),'sat')
        if n>=3: check('global_slack_insufficient',[],AND([pos('f2'),eq('f0',0),eq('f1',0),
             pos('x0_1'),pos('x1_0'),NOT('osafe')]),'sat')
    return lib.Z3_get_full_version().decode(),results

def main():
    runs=[exhaustive(c) for c in [(1,1),(2,2),(1,1,1),(1,2,2),(2,2,2),(1,1,1,1)]]
    # Explicit reachable starvation lasso: target A->B remains, rival B->A
    # repeatedly completes and re-enters. Both states stay drainable.
    c=(2,1); initial=((0,0),(0,0)); target=mutate(initial,0,1,1)
    both=mutate(target,1,0,1)
    assert all(x is not None for x in dist(c,target)+dist(c,both))
    assert (0,1) not in enabled(c,both) and (1,0) in enabled(c,both)
    assert (0,1) in enabled(c,target) and mutate(both,1,0,-1)==target
    assert mutate(target,1,0,1)==both
    version,checks=smt_tests()
    print(json.dumps(dict(python=platform.python_version(),z3=version,finite_runs=runs,
        totals={k:sum(r[k] for r in runs) for k in runs[0] if k!='capacities'},
        starvation_lasso=dict(capacity=c,initial=initial,prefix=[target,both],cycle=[both,target,both]),
        smt_counts={s:sum(r['status']==s for r in checks) for s in ('unsat','sat')},
        smt_checks=checks),indent=2))

if __name__=='__main__': main()
