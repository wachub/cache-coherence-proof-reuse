"""Proof-only P2: disjunctive footprint projection, disposable receipts and
line-local return. No transition of the frozen C34 architecture is changed.
"""
import argparse, concurrent.futures, hashlib, json
from collections import Counter, defaultdict
from functools import lru_cache
from pathlib import Path
import p2_completion_contract as OLD
import overlapping_allocating_requests as P
import verify_overlapping_allocating_requests as C34
import verify_integrated_induction as V
import verify_integrated_totality as VT
import finite_shared_cache_gate as CHECK
import parameterized_tbe as Q
from verify_integrated_induction import M,W,R,B,S,C
from parameterized_progress import A,O,neg,eq,imp,ite,sel,store,valid,NONE

F=P.F
HERE=Path(__file__).resolve().parent
ROB={'r_len_n','r_next_n','r_id_n'}
HIST={'g_latest_n','w_payload_n'}
PRE=A('(>= N 1)','(>= L 1)','(>= C 1)','(>= T 1)','(>= R 1)',valid('u'),valid('c'),M.line('ell'),M.line('x'))
D=P.declarations()+'\n(declare-const rh_v Int)\n(declare-const rh_h Int)\n(declare-const rh_slot Int)\n(declare-const rh_ri Int)'
def projected(t,fields):
    # Positive Boolean projection. Unknown atoms become true; AND
    # multiplies alternatives, OR unions them. Never pull facts through
    # negation, implication, quantifiers, or select/store bodies.
    if not isinstance(t,list): return {frozenset()}
    if t[0]=='and':
        out={frozenset()}
        for kid in t[1:]:
            out={a|b for a in out for b in projected(kid,fields)}
            assert len(out)<=64, 'footprint explosion: split the footprint'
        return out
    if t[0]=='or':
        return set().union(*(projected(k,fields) for k in t[1:]))
    if t[0]=='=' and len(t)==3 and isinstance(t[1],str) and t[1] in fields:
        return {frozenset({(t[1],VT.fmt(t))})}
    return {frozenset()}
def exact(t,fields):
    out=set()
    for branch in projected(VT.parse(t),fields):
        assert len(branch)==len(fields) and {k for k,v in branch}==fields,('incomplete/conflicting footprint',fields,branch)
        out.add(tuple(sorted(v for _,v in branch)))
    assert out
    return out
def controls():
    assert len(exact('(or (and (= x_n x) p) (and (= x_n y) q))',{'x_n'}))==2
    for t in ('(or (= x_n x) q)','(=> p (= x_n x))','(not (= x_n x))','(and (= x_n x) (= x_n y))'):
        try: exact(t,{'x_n'})
        except AssertionError: pass
        else: raise AssertionError(('projection accepted bad input',t))
@lru_cache(maxsize=1)
def classes():
    controls()
    cat=list(P.catalogue());assert len(cat)==127 and len(dict(cat))==127 and P.transition()==O(*(t for _,t in cat))
    rob=defaultdict(list);hist=defaultdict(list)
    for name,t in cat:
        for b in sorted(exact(t,ROB)):rob[b].append(name)
        for b in sorted(exact(t,HIST)):hist[b].append(name)
    rob_shapes={next(iter(exact(s,ROB))):n for n,s in [('frame',R.patchrel({})),('fetch',R.work('fetch')),('advance',R.patchrel(R.advance()))]}
    assert set(rob_shapes)==set(rob)
    rob={rob_shapes[b]:(b,names) for b,names in rob.items()}
    hist_shapes={}
    for b in hist:
        text=' '.join(b)
        n='frame' if eq('g_latest_n','g_latest') in b else 'join' if '(lambda' in text else 'cas' if '(select w_new u)' in text else 'publish'
        assert n not in hist_shapes;hist_shapes[n]=(b,hist[b])
    assert set(hist_shapes)=={'frame','join','cas','publish'}
    return {'rob':{k:rob[k] for k in ('frame','fetch','advance')},'history':{k:hist_shapes[k] for k in ('frame','publish','cas','join')}}

def goal(name,g,e='unsat',d=D):return name,d,g,e
def identity_goals():
    c='c';pos='rh_ri';rid=R.at('id',pos,c,True);front=R.r('next',c)
    for n,(effects,_) in classes()['rob'].items():
        ctx=A(PRE,R.inv(c),*effects)
        # Explicit preimage for every old live ID. This is more useful
        # than an existential SMT search or a cross-trace induction.
        witness=ite(eq(c,'u'),f'(+ {pos} 1)',pos) if n=='advance' else pos
        yield goal('identity/'+n+'/frontier',A(ctx,neg(f'(>= {R.r("next",c,True)} {front})')))
        yield goal('identity/'+n+'/inverse',A(ctx,R.live(pos,c,True),f'(< {rid} {front})',
             neg(A(R.live(witness,c),eq(R.at('id',witness,c),rid)))))
        yield goal('identity/'+n+'/fresh_nonnegative',A(ctx,R.live(pos,c,True),f'(>= {rid} {front})',neg(f'(>= {rid} 1)')))
    for n,(effects,_) in classes()['history'].items():
        a='ell';v='rh_v';ctx=A(PRE,imp(P.lease(a),eq(P.project(a)['latest'],W.latest(a))),*effects)
        yield goal('history/'+n+'/monotone',A(ctx,neg(f'(>= {W.latest(a,True)} {W.latest(a)})')))
        yield goal('history/'+n+'/prefix',A(ctx,f'(<= 0 {v})',f'(<= {v} {W.latest(a)})',neg(eq(W.value(a,v,True),W.value(a,v)))))

# A receipt is a hint in a separate overwriteable cache. H=0 disables it.
# It is NOT a TBE and never occupies protocol credits; not installed in C34.
RF={'ok':'Bool','id':'Int','epoch':'Int','addr':'Int','ver':'Int','value':'Int'}
def receipt_decl():
    return D+'\n'+'\n'.join(f'(declare-const rc_{k}{n} (Array Int (Array Int {t})))' for k,t in RF.items() for n in ('','_n'))
def rc(k,c='c',j='rh_slot',n=False):return sel(sel('rc_'+k+('_n' if n else ''),c),j)
def rcinv(c='c',j='rh_slot',n=False):
    a=rc('addr',c,j,n);r=rc('id',c,j,n);v=rc('ver',c,j,n)
    return imp(rc('ok',c,j,n),A(M.line(a),f'(<= 0 {r})',f'(< {r} {R.r("next",c,n)})',
        f'(<= 0 {rc("epoch",c,j,n)})',eq(j,f'(mod {r} rh_h)'),f'(<= 0 {v})',f'(<= {v} {W.latest(a,n)})',
        eq(rc('value',c,j,n),W.value(a,v,n))))
def receipt_goals():
    d=receipt_decl();j='rh_slot';a=rc('addr');v=rc('ver');h='rh_h'
    domain=A(f'(>= {h} 0)',f'(<= 0 {j})',valid('c'))
    cell=A(domain,f'(< {j} {h})')
    version=sel(P.project('x')['val'],'u')
    capture=A(f'(> {h} 0)','lo_done',neg('lo_stale'),eq('lo_event_kind','1'))
    idx=f'(mod lo_event_id {h})'
    payload={'ok':'true','id':'lo_event_id','epoch':'lo_event_epoch','addr':'lo_event_line','ver':version,
        'value':W.value('x',version)}
    # The wrapper is a deterministic total update, regardless of old
    # contents. It cannot delay the actual network completion.
    patch={k:ite(capture,P.nested('rc_'+k,'lo_event_core',idx,q),'rc_'+k) for k,q in payload.items()}
    rel=A(*(eq('rc_'+k+'_n',v) for k,v in patch.items()))
    hit=A(capture,eq('c','lo_event_core'),eq(j,idx))
    yield goal('receipt/non_target_frame',A(rel,neg(hit),neg(A(*(eq(rc(k,n=True),rc(k)) for k in RF)))),d=d)
    yield goal('receipt/disabled_frame',A(rel,eq(h,'0'),neg(A(*(eq('rc_'+k+'_n','rc_'+k) for k in RF)))),d=d)
    yield goal('receipt/overwrite_exact',A(rel,hit,neg(A(*(eq(rc(k,n=True),q) for k,q in payload.items())))),d=d)
    # Actual C34 successful allocating read (not an invented memory read).
    complete=A(PRE,cell,P.step('complete_read'),P.line_inv('x'),P.pool('u'),P.permission_only('s','u'),
        R.inv('u'),eq(P.project('x')['latest'],W.latest('x')),W.meminv('x'),rel,hit)
    yield goal('receipt/insert_invariant',A(complete,neg(rcinv(n=True))),d=d)
    yield goal('receipt/insert_current_value',A(complete,neg(eq(rc('value',n=True),sel('w_ref','x')))),d=d)
    yield goal('control/actual_read_capture_possible',A(complete,eq('N','1'),eq('L','1'),eq('T','1'),eq('C','1'),eq('R','1'),eq(h,'1')),'sat',d)
    # Universal frame theorem for a receipt at an arbitrary address;
    # instantiate historical prefix/frontier lemmas at that exact address.
    # No need to search over every combination of ROB and history classes.
    hist=A(f'(>= {W.latest(a,True)} {W.latest(a)})',eq(W.value(a,v,True),W.value(a,v)))
    frontier=f'(>= {R.r("next","c",True)} {R.r("next","c")})'
    yield goal('receipt/preserve_from_interfaces',A(cell,rcinv(),hist,frontier,rel,neg(hit),neg(rcinv(n=True))),d=d)
    # Negative control: the modulo slot is not identity. Capacity 1 can
    # overwrite a different receipt without interfering with completion.
    yield goal('control/receipt_index_collision',A(PRE,cell,rel,hit,eq(h,'1'),eq('c','u'),
         eq('lo_event_core','u'),rc('ok'),eq(rc('id'),'1'),eq('lo_event_id','2'),neg(eq(rc('id',n=True),rc('id')))),'sat',d)

# Proposed single-line return is the same C34 join data transfer, but with
# exactly one address. It deliberately does not depend on global quiet().
def return_terms(a='x'):
    p={'g_'+f:store('g_'+f,a,P.project(a)[f]) for f in P.LF if f!='mem'}
    p.update(sc_ram_v=store('sc_ram_v',a,P.project(a)['mem']),
        sc_ram_d=store('sc_ram_d',a,W.value(a,P.project(a)['mem'])))
    c='rh_c';k='rh_k';h='rh_l';j='rh_j'
    write=A(valid(c),f'(<= 0 {k})',f'(< {k} C)',eq(sel(sel('lo_tag',c),k),a))
    p['cap_tag']=M.lam(c,M.lam(k,ite(write,a,sel(sel('cap_tag',c),k))))
    wr=A(F.domain(h,j),F.vld(h,j),eq(F.cell('sc_tag',h,j),a))
    p['sc_version']=M.lam(h,M.lam(j,ite(wr,P.project(a)['mem'],F.cell('sc_version',h,j))))
    p['sc_data']=M.lam(h,M.lam(j,ite(wr,W.value(a,P.project(a)['mem']),F.cell('sc_data',h,j))))
    p['lo_lease']=store('lo_lease',a,'false')
    return p
def rel(p):
    return A(*(eq(k+'_n',v) for k,v in p.items()),P.frames((set(P.BASE)|set(P.STATE))-set(p)))
def local_ready(a='x'):
    return A(M.line(a),P.lease(a),eq(P.project(a)['tx'],NONE),M.forall('rh_c',valid('rh_c'),
        A(eq(P.rev(a,'rh_c'),NONE),neg(sel(P.project(a)['busy'],'rh_c')),eq(sel(P.project(a)['op'],'rh_c'),'0'))))
def field(a,k,n=False):
    return ite(P.lease(a,n),P.project(a,n)[k],C34.line_field(a,k,n))
def ptag(c,k,n=False):
    return ite(P.protected(c,k,n),sel(sel(P.suf('lo_tag',n),c),k),sel(sel(P.suf('cap_tag',n),c),k))
def return_goals():
    a='ell';k='lo_obs_slot';act=rel(return_terms());ctx=A(PRE,local_ready(),act)
    # Each observation is checked at an arbitrary line or slot,
    # including the returned line itself and unrelated active lines.
    yield goal('return/physical_line',A(ctx,neg(A(*(eq(field(a,f,True),field(a,f)) for f in P.LF)))))
    yield goal('return/physical_tag',A(ctx,f'(<= 0 {k})',f'(< {k} C)',neg(eq(ptag('c',k,True),ptag('c',k)))))
    yield goal('return/capacity',A(ctx,P.private_capacity(a,'c'),neg(P.private_capacity(a,'c',True))))
    yield goal('return/remaining_lease',A(ctx,neg(eq(a,'x')),neg(eq(P.lease(a,True),P.lease(a)))))
    yield goal('return/pool',A(ctx,P.pool('c'),neg(P.pool('c',True))))
    yield goal('return/other_inflight',A(ctx,neg(eq(a,'x')),neg(A(eq(P.rev(a,'c',True),P.rev(a,'c')),
         eq(P.project(a,True)['tx'],P.project(a)['tx'])))))
    yield goal('return/line_invariant',A(ctx,eq(a,'x'),P.line_inv(a),P.old_line_quiet(a),
        neg(F.project(V.LINE['coherence'](a,True)))))
    yield goal('return/unleased_coherence',A(ctx,neg(P.lease(a)),F.project(V.LINE['coherence'](a)),
        neg(F.project(V.LINE['coherence'](a,True)))))
    yield goal('return/remaining_separation',A(ctx,P.separation(),neg(P.separation(True))))
    yield goal('return/ram_payload',A(ctx,F.ram_inv(a),neg(F.ram_inv(a,True))))
    yield goal('return/shared_cache',A(ctx,F.small_static(),F.cache_inv(),neg(F.cache_inv(n=True))))
    yield goal('return/history',A(ctx,imp(P.lease(a),eq(P.project(a)['latest'],W.latest(a))),
        neg(A(eq(W.latest(a,True),W.latest(a)),eq('w_payload_n','w_payload'),eq('w_ref_n','w_ref')))))
    yield goal('return/foreground_busy_slot',A(ctx,P.separation(),W.b('c'),
        neg(eq(C.tag(W.target('c'),'c',True),C.tag(W.target('c'),'c')))))
    yield goal('return/foreground_wait_slot',A(ctx,P.separation(),C.c('wait','c'),
        neg(eq(C.tag(C.c('want','c'),'c',True),C.tag(C.c('want','c'),'c')))))
    yield goal('return/reference',A(ctx,W.meminv(a),imp(P.lease(a),eq(P.project(a)['latest'],W.latest(a))),neg(W.meminv(a,True))))
    yield goal('return/tag_domain_source',A(ctx,C34.tag_domain('c',k),C34.tag_domain_source('c',k),
         f'(<= 0 {k})',f'(< {k} C)',neg(C34.tag_domain_source('c',k,True))))
    yield goal('return/old_tag_protected',A(ctx,P.old_tag_protected('c',k),f'(<= 0 {k})',f'(< {k} C)',
        neg(P.old_tag_protected('c',k,True))))
    yield goal('return/foreground_busy_line',A(ctx,P.separation(),W.b('c'),M.line(W.target('c')),
        neg(A(*(eq(C34.line_field(W.target('c'),f,True),C34.line_field(W.target('c'),f)) for f in P.LF)))))
    yield goal('return/eviction_interface',A(ctx,V.LINE['eviction_interface'](a),neg(V.LINE['eviction_interface'](a,True))))
    for key in ('cpu_wellformedness','store_buffer','architectural_speculation','rob','replacement_plan'):
        yield goal('return/core_'+key,A(ctx,P.separation(),V.CORE[key]('c'),neg(V.CORE[key]('c',True))))
    # A local-return guard does not imply global quiescence even with a
    # well-formed pool; this is a local satisfiability test, not a trace.
    yield goal('control/return_other_tbe_active',A(ctx,eq('N','1'),eq('L','2'),eq('C','2'),eq('T','1'),
         eq('u','0'),eq('c','0'),eq('x','0'),eq(a,'1'),P.lease(a),P.pool('c'),
         eq(P.rev(a,'c'),'0'),eq(P.tb('state','0','c'),'2'),neg(P.quiet())),'sat')

def take_terms(a='x'):
    p={P.MAP['t_'+f]:store(P.MAP['t_'+f],a,C34.line_field(a,f)) for f in P.LF}
    p.update(lo_t_busy=store('lo_t_busy',a,M.const(W.AB,'false')),
        lo_t_op=store('lo_t_op',a,M.const(W.AI,'0')),lo_lease=store('lo_lease',a,'true'))
    c='rh_c';k=C.slot(a)
    p['lo_tag']=M.lam(c,ite(A(valid(c),neg(P.protected(c,k))),
         store(sel('lo_tag',c),k,C.tag(a,c)),sel('lo_tag',c)))
    return p
def take_ready(a='x'):
    c='rh_c';k=C.slot(a)
    return A(M.line(a),neg(P.lease(a)),P.old_line_quiet(a),
      M.forall(c,valid(c),A(eq(P.rev(a,c),NONE),
         imp(A(neg(P.protected(c,k)),eq(C.tag(a,c),a)),P.no_slot_use(c,k)))))
def tag_context():
    c='rh_tc';k='rh_tk'
    return M.forall(c,valid(c),M.forall(k,A(f'(<= 0 {k})',f'(< {k} C)'),
        A(C34.tag_domain(c,k),C34.tag_domain_source(c,k),P.old_tag_protected(c,k))))
def take_goals():
    a='ell';k='lo_obs_slot';act=rel(take_terms());ctx=A(PRE,take_ready(),act)
    td=tag_context()
    yield goal('take/physical_line',A(ctx,neg(A(*(eq(field(a,f,True),field(a,f)) for f in P.LF)))))
    yield goal('take/physical_tag',A(ctx,td,f'(<= 0 {k})',f'(< {k} C)',neg(eq(ptag('c',k,True),ptag('c',k)))))
    yield goal('take/capacity',A(ctx,td,P.private_capacity(a,'c'),neg(P.private_capacity(a,'c',True))))
    yield goal('take/pool',A(ctx,P.pool('c'),neg(P.pool('c',True))))
    yield goal('take/snapshot_line_invariant',A(ctx,F.project(V.LINE['coherence']('x')),neg(P.line_inv('x',True))))
    yield goal('take/separation',A(ctx,td,P.separation(),neg(P.separation(True))))
    yield goal('take/tag_domain',A(ctx,td,f'(<= 0 {k})',f'(< {k} C)',neg(C34.tag_domain('c',k,True))))
    yield goal('take/old_tag_protected',A(ctx,td,f'(<= 0 {k})',f'(< {k} C)',neg(P.old_tag_protected('c',k,True))))
    yield goal('take/history_bridge',A(ctx,imp(P.lease(a),eq(P.project(a)['latest'],W.latest(a))),
        neg(imp(P.lease(a,True),eq(P.project(a,True)['latest'],W.latest(a,True))))))
    yield goal('take/reference_frame',A(ctx,neg(A(eq('w_payload_n','w_payload'),eq('w_ref_n','w_ref'),eq('g_latest_n','g_latest')))))
    # Fix a simple small witness rather than asking the quantified SAT
    # solver to invent all array interpretations.
    row=lambda v:M.const(W.AI,v)
    rows=lambda v:M.const(W.AA,v)
    witness={'lo_lease':store(M.const(W.AB,'false'),'1','true'),
      'lo_tag':rows(store(row(NONE),'1','1')),'cap_tag':rows(row(NONE)),
      'lo_tb_reverse':rows(store(row(NONE),'1','0')),
      'lo_tb_state':rows(row('2')),'lo_tb_line':rows(row('1')),
      'lo_tb_epoch':rows(row('0')),'lo_tb_op':rows(row('1')),
      'lo_t_busy':store(M.const(P.STATE['lo_t_busy'],M.const(W.AB,'false')),'1',M.const(W.AB,'true')),
      'lo_t_op':store(rows(row('0')),'1',row('1')),
      'g_tx':row(NONE),'e_pending':M.const(W.AB,'false'),
      'g_busy':M.const(W.AB,'false'),'cap_wait':M.const(W.AB,'false')}
    yield goal('control/take_with_other_active',A(ctx,td,eq('N','1'),eq('L','2'),eq('C','2'),eq('T','1'),eq('u','0'),eq('c','0'),
        eq('x','0'),eq(a,'1'),P.lease(a),P.pool('c'),eq(P.rev(a,'c'),'0'),eq(P.tb('state','0','c'),'2'),
        *(eq(k,v) for k,v in witness.items())),'sat')

def commute_goals():
    a='ell';b='lo_obs_line';px=return_terms();pa=return_terms(a)
    # No global state search: both returns write one line plus backing
    # cache cells tagged with that line. The read sets are stable.
    xa={k:VT.inst(v,px) for k,v in pa.items()}
    ax={k:VT.inst(v,pa) for k,v in px.items()}
    ctx=A(PRE,neg(eq('x',a)),local_ready(),local_ready(a))
    yield goal('commute/other_return_enabled',A(ctx,rel(px),neg(VT.inst(local_ready(a),{k:k+'_n' for k in P.BASE|P.STATE}))))
    for name in ('lo_lease','sc_ram_v','sc_ram_d',*('g_'+f for f in P.LF if f!='mem')):
        yield goal('commute/'+name,A(ctx,neg(eq(sel(xa[name],b),sel(ax[name],b)))))
    yield goal('commute/private_tag',A(ctx,neg(eq(sel(sel(xa['cap_tag'],'c'),'lo_obs_slot'),sel(sel(ax['cap_tag'],'c'),'lo_obs_slot')))))
    for name in ('sc_version','sc_data'):
        yield goal('commute/'+name,A(ctx,neg(eq(sel(sel(xa[name],'sc_obs'),'sc_j'),sel(sel(ax[name],'sc_obs'),'sc_j')))))

def goals():
    yield from identity_goals();yield from receipt_goals();yield from return_goals()
    yield from take_goals();yield from commute_goals()
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
PRIOR_SHA='9072677dbbd1956046ef06d7b30c178d85a5bb44ecd1cfeed3e210d00612054c'
def binding(e):
    sources=OLD.binding(e)
    prior=e/'p2-completion-contract/p2-completion-contract-coverage.json'
    assert sha(prior)==PRIOR_SHA
    data=json.loads(prior.read_text());assert data['passed'] and data['checks']==99
    for path,h in data['source_sha256'].items():assert sha(HERE/path.removeprefix('tools/'))==h,path
    return data['source_sha256']
def membership():
    return {k:{n:ls for n,(_,ls) in v.items()} for k,v in classes().items()}
def run(out,jobs,timeout):
    out.mkdir(parents=True,exist_ok=True)
    tasks=[(n,g,e,d,str(out),timeout) for n,d,g,e in goals()]
    print('checks',len(tasks),'groups',{k:{n:len(v) for n,v in m.items()} for k,m in membership().items()},flush=True)
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
        rows=list(pool.map(V.run_one,tasks))
    for r in rows: 
        if not r['passed']:print('FAILED',r['name'],r['status'],flush=True)
    summary={'passed':all(r['passed'] for r in rows),'checks':len(rows),'results':rows,'classes':membership()}
    (out/'summary.json').write_text(json.dumps(summary,indent=2)+'\n')
    print(summary['passed'],Counter(r['status'] for r in rows),flush=True)
    return summary
def gate(out,e):
    sources=binding(e)
    s=json.loads((out/'summary.json').read_text());rs=CHECK.check_records(out,s,goals())
    assert s['classes']==membership() and s['checks']==len(rs)==91
    assert Counter(r['status'] for r in rs)=={'unsat':87,'sat':4}
    m={'passed':True,'scope':'proof-only disjunctive footprint, disposable receipt and single-line return interfaces; not integrated P2',
       'previous_p2_sha256':PRIOR_SHA,'classes':membership(),'checks':len(rs),'status_counts':dict(Counter(r['status'] for r in rs)),
       'status_by_family':{k:dict(Counter(r['status'] for r in rs if r['name'].split('/')[0]==k)) for k in ('identity','history','receipt','return','take','commute','control')},
       'query_index_sha256':hashlib.sha256(''.join(f'{r["name"]}\t{r["status"]}\t{r["expected"]}\t{r["sha256"]}\n' for r in rs).encode()).hexdigest(),
       'source_sha256':{**sources,'tools/'+Path(__file__).name:sha(Path(__file__))},'solver':rs[0]['solver']}
    (out/'p2-local-composition-coverage.json').write_text(json.dumps(m,indent=2)+'\n')
    ref=e/'p2-local-composition/p2-local-composition-coverage.json'
    if ref.exists():assert m==json.loads(ref.read_text()),'recorded evidence changed'
    print('gate',m['checks'],m['status_counts'],m['status_by_family'],flush=True)
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--output-dir',type=Path,required=True)
    ap.add_argument('--evidence-dir',type=Path,default=HERE.parent/'proofs/evidence');ap.add_argument('--jobs',type=int,default=6)
    ap.add_argument('--timeout-ms',type=int,default=10000);ap.add_argument('--check-existing',action='store_true');a=ap.parse_args()
    binding(a.evidence_dir)
    if not a.check_existing and not run(a.output_dir,a.jobs,a.timeout_ms)['passed']:raise SystemExit(1)
    gate(a.output_dir,a.evidence_dir)
