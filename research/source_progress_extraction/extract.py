"""Infer and independently recheck target-relative event ledgers from actual
symbolic-N progress rule formulas. Research-only; Python + libz3.so.4.
Does not import or use the hand-written rank for extraction/checking; the
separately timed historical baseline explicitly invokes P.goals().
"""
import argparse
import hashlib
import json
import re
import sys
import time
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
import parameterized_progress as P
from parameterized_progress import A, O, neg, eq, ite, valid, sel

S, SN = P.S, P.SN
# Explicit feature vocabulary, not learned from arbitrary SMT syntax.
# Stage labels are extracted semantically (numeric ordering is NOT used).
LABELS = tuple(range(8))
PRE = A('(>= N 1)', valid('c'), valid('u'), valid('j'),
        '(<= 0 actor)', '(<= actor 2)')
VICTIM = A(O(eq('victim_owner', P.NONE), valid('victim_owner')),
           P.imp(valid('victim_owner'), neg(sel('victims', 'victim_owner'))))
DECL = P.declarations()
ST, STN = P.stage(S), P.stage(SN)
def queue(s):
    return ite(sel(s['q'], 'c'), f'(+ {P.dist(s["rr"], "c")} 1)', '0')
Q, QN = queue(S), queue(SN)
PEND, PENDN = P.pending(S,'c'), P.pending(SN,'c')
I = P.inv(S)
NEED, NEEDN = P.need(S,'actor','j'), P.need(SN,'actor','j')
INIT = A(eq('busy',P.ZERO),eq('q',P.ZERO),eq('iv',P.ZERO),eq('ak',P.ZERO),
         eq('rec',P.NONE),eq('wb',P.NONE),eq('tx',P.NONE),eq('rr','0'),eq('ph','0'))

def source_hashes():
    return {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
            for p in (ROOT/'tools/parameterized_progress.py',)}

def source_rules(mutant=False):
    for name,kind,guard,patch in P.rules(S):
        # Negative control: change one bulk acknowledgement into single
        # acknowledgement by a directory actor, preserving everything else.
        # Never written into or used by the production source.
        if mutant and name=='bulk_ack':
            guard=A(eq('ph','1'),sel('ak','u'))
            patch={'ak':P.store('ak','u','false')}
        yield name,kind,A(guard,*(eq(SN[k],patch.get(k,k)) for k in P.FIELDS))

class Runner:
    def __init__(self,path,timeout):
        self.path=Path(path);self.path.mkdir(parents=True,exist_ok=True)
        self.timeout=timeout;self.records=[];self.version=None
    def check(self,name,goal,expected=None,decl=DECL,values=None):
        script=f'(set-option :timeout {self.timeout})\n(set-option :smt.random_seed 0)\n{decl}\n(assert {goal})\n(check-sat)\n'
        p=self.path/(name+'.smt2');p.parent.mkdir(parents=True,exist_ok=True)
        p.write_text(script)
        t=time.perf_counter();status, self.version=P.z3_eval(script)
        elapsed=time.perf_counter()-t
        if status not in ('sat','unsat','unknown'):
            raise RuntimeError(f'bad SMT result {name}: {status}')
        rec=dict(name=name,status=status,expected=expected,seconds=round(elapsed,6),
                 sha256=hashlib.sha256(script.encode()).hexdigest(),
                 passed=status in ('sat','unsat') if expected is None else status==expected)
        p.with_suffix('.stdout').write_text(status+'\n')
        if status=='sat' and values:
            witness,_=P.z3_eval(script+f'(get-value ({values}))\n')
            if not witness.startswith('sat\n'): raise RuntimeError(f'bad witness {name}: {witness}')
            rec['witness']=witness;p.with_suffix('.model.txt').write_text(witness+'\n')
        self.records.append(rec)
        if status=='unknown' or not rec['passed']:
            print('FAILED',name,status,expected,flush=True)
        return rec

def height_from_edges(edges):
    # Collapse mutual reachability classes: every equal-queue cycle must
    # receive the same phase height. The checker separately requires local
    # no-new-need and discharge on all such zero-cost edges.
    reach={i:{i} for i in LABELS}
    for i,j in edges: reach[i].add(j)
    for k in LABELS:
        for i in LABELS:
            if k in reach[i]: reach[i]|=reach[k]
    group={i:min(j for j in LABELS if j in reach[i] and i in reach[j]) for i in LABELS}
    dag={g:set() for g in group.values()}
    for i,j in edges:
        if group[i]!=group[j]:dag[group[i]].add(group[j])
    h={}
    def visit(i):
        if i not in h:h[i]=max((1+visit(j) for j in dag[i]),default=0)
        return h[i]
    return {i:visit(group[i]) for i in LABELS}

def discover(run):
    edges=set();discovery=[]
    alias=DECL+'\n(declare-const a_stage Int)\n(declare-const b_stage Int)'
    # Counterexample-guided edge enumeration; no assumed ordering of labels.
    # N=4 discovery only; symbolic checker is independent of the training instance.
    # Per-rule exclusions accumulate across rules. Each UNSAT terminates one
    # enumeration and says all of its distinct equal-Q edges are covered.
    for name,kind,T in source_rules():
        while True:
            outside=neg(O(*(A(eq('a_stage',str(a)),eq('b_stage',str(b))) for a,b in sorted(edges))))
            goal=A(PRE,'(= N 4)',VICTIM,I,T,PEND,PENDN,eq(Q,QN),eq('a_stage',ST),eq('b_stage',STN),
                   neg(eq('a_stage','b_stage')),outside)
            r=run.check(f'extraction/{name}/{len(discovery)}',goal,decl=alias,values='a_stage b_stage')
            if r['status']=='unsat':break
            if r['status']!='sat':raise RuntimeError('inconclusive edge discovery: '+name)
            m={k:int(v) for k,v in re.findall(r'\((a_stage|b_stage)\s+(\d+)\)',r['witness'])}
            if set(m)=={'a_stage','b_stage'}:
                pair=(m['a_stage'],m['b_stage'])
            else:
                # Quantified-array models may not simplify get-value to numerals.
                # Locate a feasible finite pair by a verified partition search.
                candidates=[(a,b) for a in LABELS for b in LABELS if a!=b and (a,b) not in edges]
                iteration=0
                while len(candidates)>1:
                    half=candidates[:len(candidates)//2]
                    restrict=O(*(A(eq('a_stage',str(a)),eq('b_stage',str(b))) for a,b in half))
                    probe=run.check(f'extraction/{name}/{len(discovery)}_split{iteration}',A(goal,restrict),decl=alias)
                    if probe['status']=='unknown':raise RuntimeError('inconclusive partition')
                    candidates=half if probe['status']=='sat' else candidates[len(half):]
                    iteration+=1
                pair=candidates[0]
                run.check(f'extraction/{name}/{len(discovery)}_pair',A(goal,eq('a_stage',str(pair[0])),eq('b_stage',str(pair[1]))),'sat',decl=alias)
            if pair in edges or any(x not in LABELS for x in pair):raise RuntimeError(f'invalid edge {pair}')
            edges.add(pair);discovery.append(dict(rule=name,edge=pair))
    h=height_from_edges(edges)
    return dict(schema='target-credit/v1',source_sha256=source_hashes(),
                phase_height={str(k):v for k,v in h.items()},maximum_height=max(h.values()),
                discovery_N=4,equal_queue_edges=sorted(edges),discovery=discovery,
                feature_scope='fixed P.stage, RR distance and queue flag, P.need; stage height/edges inferred')

def validate_shape(cert):
    if cert.get('schema')!='target-credit/v1' or cert.get('source_sha256')!=source_hashes():
        raise ValueError('wrong schema or source hash; regenerate on changed source')
    h=cert['phase_height']
    if set(h)!=set(map(str,LABELS)) or any(type(v)!=int or v<0 for v in h.values()):
        raise ValueError('malformed height map')
    if max(h.values())!=cert['maximum_height']:raise ValueError('incorrect height maximum')
    return h,cert['maximum_height']

def height_expr(stage,h):
    s='(- 1)' # fail if labels outside supplied vocabulary
    for i in reversed(LABELS):s=ite(eq(stage,str(i)),str(h[str(i)]),s)
    return s

def checker(run,cert,mutant=False):
    """Reconstruct actual guarded assignments; never trust extracted edge set,
    discovery log, SAT assignments, or historical rank. Check all families."""
    h,H=validate_shape(cert)
    X,XN=height_expr(ST,h),height_expr(STN,h)
    if not mutant:
        out=run.check('checker/ranges',A(PRE,I,PEND,neg(A(f'(<= 0 {Q})',f'(<= {Q} N)',
                                  f'(<= 0 {X})',f'(<= {X} {H})'))),'unsat')
        run.check('checker/initial',A(PRE,INIT,neg(I)),'unsat')
        run.check('checker/initial_sat',A(PRE,INIT,I),'sat')
        run.check('checker/coverage',A(PRE,I,PEND,neg(O(P.need(S,'0','0'),
        f'(exists ((k Int)) {A(valid("k"),O(P.need(S,"1","k"),P.need(S,"2","k")))})'))),'unsat')
    for name,kind,T in source_rules(mutant):
        if mutant and name!='bulk_ack':continue
        ctx=A(PRE,VICTIM,I,T);both=A(ctx,PEND,PENDN)
        same=A(both,eq(Q,QN),eq(X,XN))
        selected=A(eq('actor',kind),O(eq(kind,'0'),eq('j','u')))
        grant=A(eq('c','u'),'true' if name=='deliver_grant' else 'false')
        # Pair of local resource ledger inequalities. The event counts
        # increase on Q drop or (equal Q and h decrease), never both.
        checks={
          'induction':A(ctx,neg(P.inv(SN))),
          'matching_departure':A(ctx,PEND,neg(PENDN),neg(grant)),
          'queue_nonincrease':A(both,f'(> {QN} {Q})'),
          'equal_queue_phase_nonincrease':A(both,eq(Q,QN),f'(> {XN} {X})'),
          'no_new_need_without_charge':A(same,neg(NEED),NEEDN),
          'selected_discharge_without_charge':A(same,selected,NEED,NEEDN),
        }
        for key,g in checks.items():
            expected='sat' if mutant and name=='bulk_ack' and key=='selected_discharge_without_charge' else 'unsat'
            run.check(f'{"mutant" if mutant else "checker"}/{name}/{key}',g,expected,
                      values='N c u actor j ph ph_n q q_n ak ak_n' if expected=='sat' else None)
    if mutant:return
    # Universal scalar ghosts: z_Q>=Q, z_H>=h, e's exact definitions.
    # Algebraic dual uses W=1 normalized (multiply by service window W).
    d='\n'.join(f'(declare-const {v} Int)' for v in 'q q1 h h1 zq zh dq dh H'.split())
    premise=A('(<= 0 H)','(<= 0 q1)','(<= q1 q)','(<= 0 h)','(<= h H)','(<= 0 h1)','(<= h1 H)',
              '(=> (= q q1) (<= h1 h))','(<= q zq)','(<= h zh)',
              '(= dq (ite (< q1 q) 1 0))','(= dh (ite (and (= q1 q) (< h1 h)) 1 0))')
    run.check('checker/ledger_induction',A(premise,neg(A('(<= q1 (- zq dq))','(<= h1 (- (+ zh (* H dq)) dh))'))),'unsat',decl=d)
    run.check('checker/dual_decrease',A(premise,neg('(= (+ (* (+ H 1) (- zq dq)) (- (+ zh (* H dq)) dh)) (- (+ (* (+ H 1) zq) zh) (+ dq dh)))')),'unsat',decl=d)
    # Unit tick / clock arithmetic. All real masks are connected separately
    # by the source multiline clock proof. Reset iff remaining==1, selected
    # actor was unseen, reset completes all actors. For an old and new needed
    # actor without refresh, it must not be the selected one.
    d='\n'.join(f'(declare-const {v} Int)' for v in 'M r r1 t t1'.split())+'\n'+ '\n'.join(f'(declare-const {v} Bool)' for v in 'seen seen1 picked reset'.split())
    a=A('(>= M 1)','(<= 1 r)','(<= r M)','(=> seen (< r M))','(= reset (= r 1))',
        '(=> picked (not seen))','(=> reset (or seen picked))','(= seen1 (and (not reset) (or seen picked)))',
        '(= r1 (ite reset M (- r 1)))','(= t (+ r (ite seen M 0)))','(= t1 (+ r1 (ite seen1 M 0)))')
    run.check('checker/clock_countdown_unselected',A(a,'(not picked)',neg('(<= t1 (- t 1))')),'unsat',decl=d)
    run.check('checker/clock_window',A(a,neg(A('(<= 1 t)','(<= t (- (* 2 M) 1))','(<= 1 t1)','(<= t1 (- (* 2 M) 1))'))),'unsat',decl=d)
    # Sharper COMMON-clock refresh charge M, not the individual window
    # 2M-1. The Boolean represents existence of a needed seen actor.
    d='\n'.join(f'(declare-const {v} Int)' for v in 'M r r1 D D1'.split())+'\n'+ '\n'.join(f'(declare-const {v} Bool)' for v in 'has_seen_need has_seen_need1 reset'.split())
    a=A('(>= M 1)','(<= 1 r)','(<= r M)','(=> has_seen_need (< r M))',
        '(= reset (= r 1))','(= r1 (ite reset M (- r 1)))','(=> reset (not has_seen_need1))',
        '(= D (+ r (ite has_seen_need M 0)))','(= D1 (+ r1 (ite has_seen_need1 M 0)))')
    run.check('checker/common_clock_charge',A(a,neg('(<= (+ D1 1) (+ D M))')),'unsat',decl=d)


def baseline(run):
    # Identical symbolic rule set, old manually weighted rank only.
    # Exclude common induction and identity obligations from timing comparison.
    for name,(g,e) in P.goals().items():
        if name=='rank_range' or name.endswith(('/rank_nonincrease','/no_new_need','/selected_discharge')):
            run.check('baseline/'+name,g,e)

def source_trace(run):
    # Concrete initialized abstract-control witness: 3 cores, target core 0
    # queues, starts, two invalidations delivered; single ack leaves need.
    # Also a full matching grant path with the original bulk rule.
    normal={n:t for n,k,t in source_rules()}
    mut={n:t for n,k,t in source_rules(True)}
    def build(name,actions,finish):
        import parameterized_line as B
        decl=['(declare-const N Int)']
        for i in range(len(actions)+1):
            decl.extend(f'(declare-const {k}_{i} {typ})' for k,typ in P.FIELDS.items())
        decl.extend(['(declare-const victims (Array Int Bool))','(declare-const victim_owner Int)'])
        parts=['(= N 3)',B.repl(INIT,{k:f'{k}_0' for k in P.FIELDS}),
               '(= victim_owner (- 1))','(= victims (store (store ((as const (Array Int Bool)) false) 1 true) 2 true))']
        for i,(n,u,usemut) in enumerate(actions):
            mapping={**{k:f'{k}_{i}' for k in P.FIELDS},**{k+'_n':f'{k}_{i+1}' for k in P.FIELDS},'u':str(u)}
            parts.append(B.repl((mut if usemut else normal)[n],mapping))
            parts.append(B.repl(I,{k:f'{k}_{i}' for k in P.FIELDS}))
        k=len(actions);parts.append(B.repl(I,{f:f'{f}_{k}' for f in P.FIELDS}))
        parts.append(finish(k))
        run.check('trace/'+name,A(*parts),'sat',decl='\n'.join(decl),
                  values=f'ph_{k} tx_{k} ak_{k} busy_{k} q_{k}')
    steps=[('issue',0,False),('ask',0,False),('start',0,False),
           ('deliver_inv',1,False),('deliver_inv',2,False)]
    build('positive_matching_grant',steps+[('bulk_ack',0,False),('grant',0,False),('deliver_grant',0,False)],
          lambda k:A(f'(= ph_{k} 3)',f'(= tx_{k} 0)',f'(select busy_{k} 0)'))
    build('initialized_single_ack_zero_charge',steps+[('bulk_ack',1,True)],
          lambda k:A(f'(= ph_{k} 1)',f'(= tx_{k} 0)',f'(not (select ak_{k} 1))',f'(select ak_{k} 2)'))

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--output-dir',required=True)
    p.add_argument('--timeout-ms',type=int,default=10000)
    p.add_argument('--certificate',help='skip synthesis, independently check this JSON')
    p.add_argument('--skip-baseline',action='store_true');p.add_argument('--skip-mutant',action='store_true')
    args=p.parse_args();run=Runner(args.output_dir,args.timeout_ms)
    cert=json.loads(Path(args.certificate).read_text()) if args.certificate else discover(run)
    (run.path/'certificate.json').write_text(json.dumps(cert,indent=2)+'\n')
    print('certificate',json.dumps(cert),flush=True)
    checker(run,cert)
    if not args.skip_baseline:baseline(run)
    if not args.skip_mutant:
        checker(run,cert,mutant=True);source_trace(run)
    counts={}
    for r in run.records:
        k=r['name'].split('/')[0]
        v=counts.setdefault(k,dict(checks=0,statuses=Counter(),seconds=0,passed=True))
        v['checks']+=1;v['statuses'][r['status']]+=1;v['seconds']+=r['seconds'];v['passed'] &= r['passed']
    report=dict(passed=all(r['passed'] for r in run.records),scope='symbolic-N control abstraction; source bridge and clock are separate fresh gates',
                solver=run.version,timeout_ms=args.timeout_ms,source_sha256=source_hashes(),
                generator_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                groups=counts,checks=run.records)
    (run.path/'results.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:v for k,v in report.items() if k!='checks'},indent=2),flush=True)
    return 0 if report['passed'] else 1
if __name__=='__main__':raise SystemExit(main())
