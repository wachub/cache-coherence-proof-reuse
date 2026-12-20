"""Research-only phase/service composition over unchanged version-token source.
Actual hierarchical scheduler wrapper, symbolic gates and initialized traces.
Run from repository root with Python 3 and libz3.so.4.
"""
import argparse, hashlib, itertools, json, sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'research/source_progress_extraction'))
import extract as E
from extract import P,A,O,neg,eq,ite,sel,valid
import parameterized_multiline as M
import parameterized_line as B
from parameterized_progress import store
EDGES=((1,0),(2,1),(3,2),(4,3),(5,4),(6,5),(7,5),(7,6))
# Directory, network, CPU roles. We verify this template against Need.
ROLES={0:0,1:0,2:2,3:1,4:0,5:0,6:0,7:1}
SC={'sr':'Int','sdptr':'Int','snline':'Int','sncore':'(Array Int Int)','scptr':'Int'}
DECL=M.declarations()+'\n'+'\n'.join(f'(declare-const {k}{s} {t})' for k,t in SC.items() for s in ('','_n'))
DECL+='\n(declare-const al Int)\n(declare-const ac Int)'
PARAM=A('(>= N 1)','(>= L 1)')
def rng(v,n):return A(f'(<= 0 {v})',f'(< {v} {n})')
def inc(v,n):return ite(eq(v,f'(- {n} 1)'),'0',f'(+ {v} 1)')
def dist(v,t,n):return ite(f'(>= {t} {v})',f'(- {t} {v})',f'(+ (- {t} {v}) {n})')
def inv(s=''):
    return A(rng('sr'+s,'3'),M.line('sdptr'+s),M.line('snline'+s),valid('scptr'+s),
             M.forall('k',M.line('k'),valid(sel('sncore'+s,'k'))))
def init():
    return A(*(eq(k,'((as const (Array Int Int)) 0)' if k=='sncore' else '0') for k in SC))
def patches(freeze=False):
    return {'sr':inc('sr','3'),'sdptr':ite(eq('sr','0'),inc('sdptr','L'),'sdptr'),
            'snline':ite(eq('sr','1'),inc('snline','L'),'snline'),
            'sncore':ite(eq('sr','1'),store('sncore','snline',inc(sel('sncore','snline'),'N')),'sncore') if not freeze else 'sncore',
            'scptr':ite(eq('sr','2'),inc('scptr','N'),'scptr')}
def clock(freeze=False):
    return A(*(eq(k+'_n',v) for k,v in patches(freeze).items()))
def chosen(kind,line,core,s=''):
    role=eq('sr'+s,str(kind))
    if kind==0:return A(role,eq(line,'sdptr'+s))
    if kind==1:return A(role,eq(line,'snline'+s),eq(core,sel('sncore'+s,line)))
    return A(role,eq(core,'scptr'+s))
def role(n):
    if n in M.DIR+['dir_idle']:return 0
    if n in M.NET+['net_idle']:return 1
    if n in M.CPU_RULES+['cpu_idle']:return 2
    raise ValueError('unclassified source rule '+n)
def scheduled(n,freeze=False):
    return A(PARAM,M.line('x'),valid('u'),chosen(role(n),'x','u'),M.global_rule(n)[1],clock(freeze))
def deadline(kind,s=''):
    rd=dist('sr'+s,str(kind),'3')
    if kind==0:cd=dist('sdptr'+s,'al','L')
    elif kind==1:cd=f'(+ {dist("snline"+s,"al","L")} (* L {dist(sel("sncore"+s,"al"),"ac","N")}))'
    else:cd=dist('scptr'+s,'ac','N')
    return f'(+ 1 {rd} (* 3 {cd}))'
def window(k):return ('(* 3 L)','(* 3 L N)','(* 3 N)')[k]

def phase_contract(run):
    # Only source-derived conditions, no manual rank() usage.
    stage,stage1=E.ST,E.STN
    q,q1=E.Q,E.QN
    ctx=A(E.PRE,E.I,E.PEND)
    run.check('phase/queue_stage_range',A(ctx,neg(A(f'(<= 0 {q})',f'(<= {q} N)',f'(<= 0 {stage})',f'(<= {stage} 7)'))),'unsat')
    run.check('phase/need_coverage',A(ctx,neg(O(P.need(P.S,'0','0'),
          f'(exists ((k Int)) {A(valid("k"),O(P.need(P.S,"1","k"),P.need(P.S,"2","k")))})'))),'unsat')
    membership=O(*(A(eq(stage,str(p)),eq('actor',str(k))) for p,k in ROLES.items()))
    run.check('phase/need_role',A(ctx,E.NEED,neg(membership)),'unsat')
    run.check('phase/active_mode_cut',A(ctx,eq(q,'0'),neg(O(*(eq(stage,str(i)) for i in range(3,8))))),'unsat')
    allowed=O(*(A(eq(stage,str(p)),eq(stage1,str(t))) for p,t in EDGES))
    reset_allowed=A(eq(stage,'0'),O(eq(stage1,'4'),eq(stage1,'7')))
    for name,k,T in E.source_rules():
        pre=A(E.PRE,E.VICTIM,E.I,T,E.PEND);both=A(pre,E.PENDN)
        flat=A(both,eq(q,q1),eq(stage,stage1))
        selected=A(eq('actor',k),O(eq(k,'0'),eq('j','u')))
        match=A(eq('c','u'),'true' if name=='deliver_grant' else 'false')
        goals={
          'queue_nonincrease':A(both,f'(> {q1} {q})'),
          'uncharged_graph':A(both,eq(q,q1),neg(eq(stage,stage1)),neg(allowed)),
          'reset_graph':A(both,f'(< {q1} {q})',neg(reset_allowed)),
          'flat_no_new_need':A(flat,neg(E.NEED),E.NEEDN),
          'flat_selected_discharge':A(flat,selected,E.NEED,E.NEEDN),
          'matching_departure':A(pre,neg(E.PENDN),neg(match)),
        }
        for label,g in goals.items():run.check('phase/'+name+'/'+label,g,'unsat')

def scheduler_contract(run):
    ctx=A(PARAM,inv(),M.line('al'),valid('ac'))
    run.check('schedule/init',A(PARAM,init(),neg(inv())),'unsat',decl=DECL)
    run.check('schedule/init_sat',A(PARAM,init(),inv()),'sat',decl=DECL)
    run.check('schedule/induction',A(ctx,clock(),neg(inv('_n'))),'unsat',decl=DECL)
    # Parameterized service recurrence for every possible observed leaf.
    for k in range(3):
        d,d1,W=deadline(k),deadline(k,'_n'),window(k)
        pick=chosen(k,'al','ac')
        if k!=1:
            run.check(f'schedule/role{k}/range',A(ctx,neg(A(f'(<= 1 {d})',f'(<= {d} {W})'))),'unsat',decl=DECL)
        else:
            # The direct nonlinear + array query timed out. Split the exact
            # occurrence bounds from scalar multiplication monotonicity and
            # addition. No strengthening of the wrapper or assumed service.
            for label,di,size in [('root',dist('sr','1','3'),'3'),
                         ('line',dist('snline','al','L'),'L'),
                         ('core',dist(sel('sncore','al'),'ac','N'),'N')]:
                run.check('schedule/role1/range_'+label,A(ctx,neg(rng(di,size))),'unsat',decl=DECL)
            dcl='\n'.join(f'(declare-const {v} Int)' for v in ('N','L','r','a','b'))
            base=A('(>= N 1)','(>= L 1)',rng('r','3'),rng('a','L'),rng('b','N'))
            mul='(<= (* L b) (* L (- N 1)))'
            run.check('schedule/role1/range_mul',A(base,neg(mul)),'unsat',decl=dcl)
            run.check('schedule/role1/range_add',A(base,mul,neg(A('(<= 1 (+ 1 r (* 3 (+ a (* L b)))))','(<= (+ 1 r (* 3 (+ a (* L b)))) (* 3 L N))'))),'unsat',decl=dcl)
        run.check(f'schedule/role{k}/selected_iff_one',A(ctx,neg(eq(pick,eq(d,'1')))),'unsat',decl=DECL)
        run.check(f'schedule/role{k}/wait_descent',A(ctx,clock(),neg(pick),neg(eq(d1,f'(- {d} 1)'))),'unsat',decl=DECL)
        run.check(f'schedule/role{k}/refresh',A(ctx,clock(),pick,neg(eq(d1,W))),'unsat',decl=DECL)
    # Clock update is constructive; actor selection is tied to ACTUAL
    # M.global_rule() family, x/u. Directory u is a recipient, not its identity.
    for name in M.NAMES:
        k=role(name);actual=scheduled(name);chosen_actual=chosen(k,'x','u')
        run.check('wrapper/'+name+'/source_bridge',A(actual,neg(M.global_rule(name)[1])),'unsat',decl=DECL)
        run.check('wrapper/'+name+'/selected_actor',A(actual,neg(chosen_actual)),'unsat',decl=DECL)
    # Totality of each source actor plus deterministic pointer update implies
    # totality of the wrapper. Directory choice is existential in recipient.
    # Existing source global induction and projection are separately validated
    # by the unchanged C22 source-hash-bound gates.
    gp=A(PARAM,M.cpu_inv(),M.at(B.invariant(),'x'),M.line('x'),valid('u'))
    run.check('wrapper/directory_choice',A(gp,eq('x','sdptr'),neg(O(M.any_dir('x'),M.local_idle('dir_idle','x')))),'unsat',decl=DECL)
    run.check('wrapper/network_choice',A(gp,eq('x','snline'),eq('u',sel('sncore','x')),
      neg(O(*(M.local_guard(n,'x') for n in M.NET),M.local_idle('net_idle','x')))),'unsat',decl=DECL)
    run.check('wrapper/cpu_choice',A(gp,eq('u','scptr'),eq('x',M.cpu('target')),
      neg(O(M.managed('x'),M.local_idle('cpu_idle','x')))),'unsat',decl=DECL)
    # Stronger enabled-skipping local RR lemma: selected eligible competitor
    # lies before a continuously eligible target in cyclic order. Advancing
    # past the competitor strictly shortens the target distance.
    decl='\n'.join(f'(declare-const {v} Int)' for v in ('n','p','c','u'))
    a=A('(>= n 1)',*(rng(v,'n') for v in ('p','c','u')),neg(eq('u','c')),
        f'(<= {dist("p","u","n")} {dist("p","c","n")})')
    run.check('arbitration/eligible_target_rr_descent',A(a,neg(f'(< {dist(inc("u","n"),"c","n")} {dist("p","c","n")})')),'unsat',decl=decl)
    # Frozen child-pointer mutant: old rank/Need proof is insufficient if a
    # local scheduler stops rotating.
    run.check('mutant/frozen_network_countdown',A(ctx,clock(True),eq('N','2'),eq('L','1'),
         eq('sr','1'),eq('al','0'),eq('ac','1'),eq(sel('sncore','0'),'0'),
         neg(eq(deadline(1,'_n'),f'(- {deadline(1)} 1)'))),'sat',decl=DECL,
         values='N L sr sr_n snline snline_n sncore sncore_n al ac')

def weight(k,n,l):return (3*l,3*l*n,3*n)[k]
def costs(n,l):
    # Generic longest-path calculation for finite acyclic phase graph.
    out={}
    def visit(p):
        if p not in out:out[p]=weight(ROLES[p],n,l)+max((visit(t) for s,t in EDGES if s==p),default=0)
        return out[p]
    for p in ROLES:visit(p)
    return out

def arithmetic(run):
    # General block-composition inequality for arbitrary per-phase costs,
    # reset-event charge, and already checked weighted ledger.
    d='\n'.join(f'(declare-const {v} Int)' for v in ('C','C1','w','dt','g','L','L1'))
    a=A('(>= C 1)','(>= C1 1)','(>= w 1)','(<= w C)','(<= 1 dt)','(<= dt w)',
        '(>= g 0)','(>= L 0)','(>= L1 0)','(<= (+ w C1) (+ C g))','(<= (+ L1 g) L)')
    run.check('arithmetic/weighted_block',A(a,neg('(<= (+ dt C1 L1) (+ C L))')),'unsat',decl=d)
    # Source instantiation: formula for longest full chain, reset 0->4/7.
    d='\n'.join(f'(declare-const {v} Int)' for v in ('WD','WN','WC','Q','Q1'))
    c={0:'WD',1:'(* 2 WD)',2:'(+ (* 2 WD) WC)',3:'(+ (* 2 WD) WC WN)',
       4:'(+ (* 3 WD) WC WN)',5:'(+ (* 4 WD) WC WN)',6:'(+ (* 5 WD) WC WN)',
       7:'(+ (* 5 WD) WC (* 2 WN))'}
    w={0:'WD',1:'WN',2:'WC'};base=A('(>= WD 1)','(>= WN 1)','(>= WC 1)','(>= Q 0)','(>= Q1 0)')
    for p,t in EDGES:
        run.check(f'arithmetic/phase_edge_{p}_{t}',A(base,neg(f'(<= (+ {w[ROLES[p]]} {c[t]}) {c[p]})')),'unsat',decl=d)
    for t in (4,7):
        run.check(f'arithmetic/reset_{t}',A(base,'(< Q1 Q)',
          neg(f'(<= (+ WD (* Q1 {c[7]}) {c[t]}) (+ (* Q {c[7]}) WD))')),'unsat',decl=d)
    active={3:'WN',4:'(+ WD WN)',5:'(+ (* 2 WD) WN)',6:'(+ (* 3 WD) WN)',7:'(+ (* 3 WD) (* 2 WN))'}
    for p,t in EDGES:
        if p not in active or t not in active:continue
        run.check(f'arithmetic/active_edge_{p}_{t}',A(base,neg(f'(<= (+ {w[ROLES[p]]} {active[t]}) {active[p]})')),'unsat',decl=d)
    # Same phase graph, distinguish terminal target-active traversal from
    # preceding competitors. For Q>0: (Q-1)Cmax+C(p)+Amax; Q=0: A(p).
    for t in (4,7):
        pre=f'(+ (* (- Q 1) {c[7]}) WD {active[7]})'
        post=f'(+ (* (- Q1 1) {c[7]}) {c[t]} {active[7]})'
        run.check(f'arithmetic/queued_reset_{t}',A(base,'(>= Q1 1)','(< Q1 Q)',neg(f'(<= (+ WD {post}) {pre})')),'unsat',decl=d)
        run.check(f'arithmetic/target_reset_{t}',A(base,'(>= Q 1)','(= Q1 0)',neg(f'(<= (+ WD {active[t]}) {pre})')),'unsat',decl=d)


def finite_clock():
    checked=0;leafchecks=0;instances=[]
    def delta(p,t,n):return (t-p)%n
    for n in range(1,4):
      for l in range(1,4):
        actors=[(0,a,0) for a in range(l)]+[(1,a,b) for a in range(l) for b in range(n)]+[(2,0,b) for b in range(n)]
        maxima={a:0 for a in actors};states=0
        for root,d,ln,c,cores in itertools.product(range(3),range(l),range(l),range(n),itertools.product(range(n),repeat=l)):
            s=(root,d,ln,c,cores)
            def selected(s):
                r,d,ln,c,cs=s;return ((0,d,0),(1,ln,cs[ln]),(2,0,c))[r]
            def step(s):
                r,d,ln,c,cs=s;cs=list(cs)
                if r==0:d=(d+1)%l
                if r==1:cs[ln]=(cs[ln]+1)%n;ln=(ln+1)%l
                if r==2:c=(c+1)%n
                return ((r+1)%3,d,ln,c,tuple(cs))
            def dl(s,a):
                r,d,ln,c,cs=s;k,x,u=a
                local=(delta(d,x,l) if k==0 else delta(ln,x,l)+l*delta(cs[x],u,n) if k==1 else delta(c,u,n))
                return 1+delta(r,k,3)+3*local
            t=step(s);states+=1
            for a in actors:
                v=dl(s,a);W=weight(a[0],n,l);maxima[a]=max(maxima[a],v)
                assert 1<=v<=W and (v==1)==(selected(s)==a)
                assert dl(t,a)==(W if v==1 else v-1)
                leafchecks+=1
        assert all(v==weight(a[0],n,l) for a,v in maxima.items())
        C=costs(n,l);weighted=(n+1)*C[7];uniform=(n+1)*8*max(weight(k,n,l) for k in range(3));active_max=3*weight(0,n,l)+2*weight(1,n,l);refined=n*C[7]+active_max;uniform_refined=(8*n+5)*max(weight(k,n,l) for k in range(3))
        instances.append(dict(N=n,L=l,clock_states=states,leaf_checks=states*len(actors),weighted=weighted,uniform=uniform,active_refined=refined,uniform_refined=uniform_refined))
        checked+=states
    return dict(instances=instances,clock_states=checked,leaf_checks=leafchecks,passed=True)

def traces(run):
    # Real M.global_rule + actual wrapper in each step. With N=2,L=1,
    # core 1 issues, asks, receives grant under rotation; frozen child
    # pointer instead gives a reachable pending lasso with frozen grant.
    normal=[('dir_idle',0),('net_idle',0),('cpu_idle',0),
            ('dir_idle',0),('net_idle',1),('issue',1),
            ('dir_idle',0),('net_idle',0),('cpu_idle',0),
            ('dir_idle',0),('net_idle',1),('ask_rqR',1),
            ('start_rqR',1),('net_idle',0),('cpu_idle',0),
            ('grant_E',1),('deliver_grS',1),('complete_read',1),('accept_gack',1)]
    mutant=[(n,0 if n in M.NET+['net_idle'] else u) for n,u in normal[:16]]+[
         ('net_idle',0),('cpu_idle',1),('dir_idle',0),('net_idle',0),('cpu_idle',0),
         ('dir_idle',0),('net_idle',0),('cpu_idle',1)]
    F={**M.F,**SC}
    def build(name,actions,freeze=False,lines=1):
        d=['(declare-const N Int)','(declare-const L Int)','(declare-const moesi Bool)']
        for i in range(len(actions)+1):d.extend(f'(declare-const {k}_{i} {t})' for k,t in F.items())
        start=B.repl(A(M.initial(),init()),{k:f'{k}_0' for k in F})
        parts=['(= N 2)',f'(= L {lines})',start]
        for i,action in enumerate(actions):
            n,x,u=action if len(action)==3 else (action[0],0,action[1])
            mapping={**{k:f'{k}_{i}' for k in F},**{k+'_n':f'{k}_{i+1}' for k in F},
                'x':str(x),'u':str(u),'newop':'1'}
            parts.append(B.repl(scheduled(n,freeze),mapping))
        k=len(actions)
        if freeze:
            parts.extend(eq(f'{v}_18',f'{v}_{k}') for v in F)
            parts.append(f'(select (select g_pending_{k} 0) 1)')
            parts.append(f'(select (select g_grS_{k} 0) 1)')
        else:
            parts.extend([neg(f'(select g_busy_{k} 1)'),eq(f'(select g_tx_{k} 0)','(- 1)')])
            if lines==2:parts.extend([neg(f'(select g_busy_{k} 0)'),eq(f'(select g_tx_{k} 1)','(- 1)'),
                eq(f'(select (select g_mode_{k} 0) 0)','3'),eq(f'(select (select g_mode_{k} 1) 1)','3')])
        run.check('trace/'+name,A(*parts),'sat',decl='\n'.join(d),
          values=f'sr_{k} scptr_{k} snline_{k} sncore_{k} g_busy_{k} g_tx_{k}')
    build('original_with_rotating_shared_port',normal)
    build('frozen_network_child_lasso',mutant,True)
    two=[
        ('dir_idle',0,0),('net_idle',0,0),('issue',0,0),
        ('dir_idle',1,0),('net_idle',1,0),('issue',1,1),
        ('dir_idle',0,0),('net_idle',0,1),('ask_rqR',0,0),
        ('dir_idle',1,0),('net_idle',1,1),('ask_rqR',1,1),
        ('start_rqR',0,0),('net_idle',0,0),('cpu_idle',0,0),
        ('start_rqR',1,1),('net_idle',1,0),('cpu_idle',1,1),
        ('grant_E',0,0),('net_idle',0,1),('cpu_idle',0,0),
        ('grant_E',1,1),('deliver_grS',1,1),('complete_read',1,1),
        ('dir_idle',0,0),('deliver_grS',0,0),('complete_read',0,0),
        ('accept_gack',1,1),('net_idle',1,0),('cpu_idle',1,1),
        ('accept_gack',0,0)]
    build('two_lines_contending_for_shared_port',two,lines=2)


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--output-dir',required=True);p.add_argument('--timeout-ms',type=int,default=12000);p.add_argument('--skip-traces',action='store_true');p.add_argument('--source-gates',type=Path,default=ROOT/'research/source_progress_extraction/source_gates.json')
    args=p.parse_args();run=E.Runner(args.output_dir,args.timeout_ms)
    # This is evidence reuse, not independent proof-object validation.
    gate=json.loads(args.source_gates.read_text())
    hashes=gate['original_source_sha256']
    expected_files={'tools/'+n for n in ('parameterized_progress.py','parameterized_multiline.py','parameterized_line.py','parameterized_bridge.py','parameterized_refinement.py')}
    if (set(hashes)!=expected_files or not gate['passed'] or len(gate['checks'])!=265 or
        any(not r['passed'] or r['final']!=r['expected'] for r in gate['checks']) or
        any(hashlib.sha256((ROOT/n).read_bytes()).hexdigest()!=sha for n,sha in hashes.items())):
        raise ValueError('original source gate evidence does not match: rerun source_gates.py and pass matching report')
    reuse=dict(checks=len(gate['checks']),source_sha256=hashes,
               report_sha256=hashlib.sha256(args.source_gates.read_bytes()).hexdigest(),
               scope='unchanged model/bridge source premises only, not new scheduler or proof-object replay')

    phase_contract(run);scheduler_contract(run);arithmetic(run);finite=finite_clock()
    if not args.skip_traces:traces(run)
    sourcefiles=['tools/parameterized_progress.py','tools/parameterized_multiline.py','tools/parameterized_line.py','tools/parameterized_bridge.py','tools/parameterized_refinement.py','research/source_progress_extraction/extract.py']
    from collections import Counter
    groups={}
    for r in run.records:
        group=groups.setdefault(r['name'].split('/')[0],dict(checks=0,status=Counter(),passed=True))
        group['checks']+=1;group['status'][r['status']]+=1;group['passed'] &= r['passed']
    result=dict(passed=all(r['passed'] for r in run.records),solver=run.version,timeout_ms=args.timeout_ms,
                source_sha256={n:hashlib.sha256((ROOT/n).read_bytes()).hexdigest() for n in sourcefiles},
                script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                groups=groups,finite_clock=finite,original_source_gate_reuse=reuse,checks=run.records)
    (run.path/'results.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({k:v for k,v in result.items() if k!='checks'},indent=2),flush=True)
    return 0 if result['passed'] else 1
if __name__=='__main__':raise SystemExit(main())
