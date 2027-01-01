"""Exact outer-model bridge and architectural progress episode contracts.
No controller changes. Symbolic N,L,D,Q,R,C,P,G,K.
"""
import argparse, concurrent.futures, hashlib,json,re
from pathlib import Path
import verify_integrated_induction as V
import verify_integrated_totality as T
import parameterized_progress as P
import parameterized_refinement as F
from verify_integrated_induction import C,X,R,E,S,W,H,M,B,A,O,neg,eq,imp,valid
from parameterized_progress import sel,ite,NONE
I=C.I
CAT=T.CAT; NORMAL=T.NORMAL
DECL=C.declarations(True)
# Unused observational variables are free arbitrary valid witnesses.
def pre():return A(T.static(),valid('u'),valid('c'),M.line('x'),M.line('ell'))
def proj(l,n=False):return {k:M.at(v,l,n) for k,v in F.project().items()}
def absrel(name,l='ell'):
    p=proj(l);q=proj(l,True);mp={**p,**{k+'_n':v for k,v in q.items()},'victims':q['iv'],'victim_owner':q['rec']}
    _,_,g,patch=next(r for r in P.rules(P.S) if r[0]==name)
    form=A(g,*(eq(k+'_n',patch.get(k,k)) for k in P.FIELDS))
    return T.inst(form,mp)
def current(l='ell'):return proj(l)
def abstract_inv(l='ell'):return T.inst(P.inv(P.S),current(l))
def min_lemma(l='x'):
    # Finite minimum of cyclic RR distance among queued valid cores.
    # This formula is justified by the checked finite-prefix induction
    # below, and its syntactic connection to the actual start guards.
    q=proj(l)['q'];rr=proj(l)['rr']
    has=M.exists('rqj',valid('rqj'),sel(q,'rqj'))
    minimal=lambda j:A(valid(j),sel(q,j),M.forall('rqj',A(valid('rqj'),sel(q,'rqj')),f'(<= {P.dist(rr,j)} {P.dist(rr,"rqj")})'))
    return imp(has,M.exists('rqc',valid('rqc'),minimal('rqc')))
def abstract_step(base,l='ell'):
    if base=='flush':return absrel('other_line',l)
    cpu=base in M.CPU_RULES+['cpu_idle']
    if base.startswith('start_'):name='start'
    elif base.startswith('grant_'):name='grant'
    elif base.startswith('accept_wb_'):name='response'
    elif base=='accept_gack':name='release'
    elif base=='bulk_ack':name='bulk_ack'
    elif base=='invalidate':name='deliver_inv'
    elif base.startswith('recall_'):name='deliver_recall'
    elif base.startswith('deliver_'):name='deliver_grant'
    elif base.startswith('ask_'):name='ask'
    elif base=='issue':name='issue'
    elif base.startswith('complete_'):name=None
    elif base in ('dir_idle','net_idle'):name=base
    elif base=='cpu_idle':name='cpu_other_or_idle'
    else:raise ValueError(base)
    on=absrel(name,l) if name else ite(eq(sel('g_hold',l),'u'),absrel('held_complete',l),absrel('hit_complete',l))
    if name=='start':
        q=proj(l,True);on=A(on,O(eq(q['rec'],NONE),valid(q['rec'])),imp(valid(q['rec']),neg(sel(q['iv'],q['rec']))))
    off=absrel('cpu_other_or_idle' if cpu else 'other_line',l)
    return ite(eq('x',l),on,off)
def base(label):
    if label in NORMAL:return W.CASES[NORMAL[label][0]][0]
    if label=='spec_issue':return 'issue'
    if label=='spec_complete_read':return 'complete_read'
    if label=='spec_ask_rqR':return 'ask_rqR'
    if label=='spec_cpu_idle' or label=='wait' or label.startswith('start_wait_'):return 'cpu_idle'
    if label=='flush':return 'flush'
    raise ValueError(label)
def actor(base):
    return ('3','x','0','h') if base=='flush' else W.actor_for(base)
def outer_bridge_goals():
    # Each outer actual case entails its precise base relation and clock.
    for label,t in CAT.items():
        b=base(label);backend=H.flush() if b=='flush' else H.backend(b)
        if b in M.DIR+['dir_idle']:backend=A(C.prelude(),C.atmid(E.prelude()),E.atmid(backend))
        yield 'wiring/'+label,A(pre(),t,neg(A(backend,W.schedule(actor(b))))),'unsat'
    # Both preludes leave the whole projected abstract controller unchanged
    # at every valid observed line (not merely at its victim).
    q=proj('ell')
    for tag,rel,old,new in [('capacity',C.prelude(),q,{k:C.atmid(v) for k,v in q.items()}),
                              ('eviction',C.atmid(E.prelude()),{k:C.atmid(v) for k,v in q.items()},{k:E.atmid(v) for k,v in q.items()})]:
        for part,extra in [('same',eq('ell','x')),('other',neg(eq('ell','x')))]:
            inv0=M.at(B.invariant(),'x') if tag=='capacity' else C.atmid(M.at(B.invariant(),'x'))
            yield 'prelude_rank_frame/'+tag+'/'+part,A(pre(),inv0,rel,extra,neg(A(*(eq(old[k],new[k]) for k in q)))),'unsat'
    # Pointwise source-to-rank invariant and exact actual pending/hold mapping.
    ctx=A(pre(),M.at(B.invariant(),'ell'))
    q=proj('ell')
    yield 'rank/projection_invariant',A(ctx,neg(abstract_inv())),'unsat'
    yield 'rank/pending_matches',A(ctx,neg(eq(sel(sel('g_pending','ell'),'c'),T.inst(P.pending(P.S,'c'),q)))),'unsat'
    # No extra concrete hold equivalence is required: the abstract
    # ph=3/tx=c endpoint and its checked completion rule are used directly.
    # Finite RR minimum: arbitrary prefix k=probe, minimize the distance.
    # Formula derived on q at x. At k=N, witness satisfies actual selected
    # RR guard; mathematical finite-prefix induction discharges min_lemma.
    q=proj('x')['q'];rr=proj('x')['rr'];k='probe';kp='(+ probe 1)'
    domain=lambda j,z:A(f'(<= 0 {j})',f'(< {j} {z})')
    none=lambda z:M.forall('mi',domain('mi',z),neg(sel(q,'mi')))
    least=lambda j,z:A(domain(j,z),sel(q,j),M.forall('mi',A(domain('mi',z),sel(q,'mi')),f'(<= {P.dist(rr,j)} {P.dist(rr,"mi")})'))
    cc=A(pre(),f'(<= 0 {k})',f'(< {k} N)')
    yield 'rr_min/base',A(pre(),neg(none('0'))),'unsat'
    yield 'rr_min/empty_extension',A(cc,none(k),neg(sel(q,k)),neg(none(kp))),'unsat'
    yield 'rr_min/first_match',A(cc,none(k),sel(q,k),neg(least(k,kp))),'unsat'
    yield 'rr_min/keep_min',A(cc,least('c',k),O(neg(sel(q,k)),f'(<= {P.dist(rr,"c")} {P.dist(rr,k)})'),neg(least('c',kp))),'unsat'
    yield 'rr_min/new_min',A(cc,least('c',k),sel(q,k),f'(> {P.dist(rr,"c")} {P.dist(rr,k)})',neg(least(k,kp))),'unsat'
    # Core base projection. Split affected and other line, including every
    # CPU step that targets another line. Use the source pointwise invariant.
    ctx=A(pre(),M.cpu_inv(),M.at(B.invariant(),'x'),M.at(B.invariant(),'ell'))
    for b in sorted(set(map(base,CAT))):
        step=H.flush() if b=='flush' else H.backend(b)
        for tag,part in [('same',eq('ell','x')),('other',neg(eq('ell','x')))]:
            # The min premise is solely for directory idle. Check its
            # connection to actual RR guard separately below.
            # For a directory/network tick to a different line, prove
            # equality of the full projected concrete line. Congruence
            # implies the abstract other_line relation (all fields frame).
            if tag=='other' and b not in M.CPU_RULES+['cpu_idle']:
                yield 'backend_projection/'+b+'/'+tag+'/frame',A(pre(),step,part,neg(M.same('ell'))),'unsat'
            elif b=='dir_idle' and tag=='same':
                # Reuse the exact local F.dir_idle forward simulation,
                # already checked in the pinned baseline regression.
                # This implication is the missing global wiring, including
                # the actual idle guard and all unchanged concrete fields.
                yield 'backend_projection/'+b+'/'+tag+'/local_step',A(pre(),step,part,neg(M.line_relation('dir_idle','ell'))),'unsat'
            else:
                yield 'backend_projection/'+b+'/'+tag,A(ctx,step,part,neg(abstract_step(b))),'unsat'
    # The actual start guards are available for a minimum queued recipient.
    # This is wired to dir_idle's complement, not assumed independently.
    q=proj('x')['q'];rr=proj('x')['rr']
    minimal=A(sel(q,'u'),M.forall('rqj',A(valid('rqj'),sel(q,'rqj')),f'(<= {P.dist(rr,"u")} {P.dist(rr,"rqj")})'))
    yield 'rr_min/actual_start',A(ctx,eq(sel('g_tx','x'),NONE),minimal,neg(O(M.global_rule('start_rqR')[0],M.global_rule('start_rqW')[0]))),'unsat'

def core(c='c',n=False):
    # Architectural event counter, tracked head identity, frontend stage,
    # busy/target, buffer, spec credit, replacement state.
    return {**{k:S.s(k,c,n) for k in ('stage','retired','traps','pc')},
        'head':R.at('id','0',c,n),'busy':W.b(c,n),'op':W.op(c,n),'target':W.target(c,n),
        'len':W.f('len',c,n),'active':X.sp('active',c,n),'used':X.sp('used',c,n),
        'wait':C.c('wait',c,n),'want':C.c('want',c,n),'kind':C.c('kind',c,n),
        'tag':C.c('tag',c,n),'idx':C.c('idx',c,n),'pa':C.c('pa',c,n),'pb':C.c('pb',c,n)}
def changed(a,b,k):return neg(eq(a[k],b[k]))
def stage_rank(s):
    # stage0 -> memory offer/branch prediction -> issued architectural read/CAS.
    return ite(eq(s['stage'],'0'),'3',ite(eq(s['stage'],'1'),'2',ite(eq(s['stage'],'3'),'1',ite(eq(s['stage'],'2'),'1','0'))))
def episode_goals():
    a=core();b=core(n=True);advance=O(changed(a,b,'retired'),changed(a,b,'traps'))
    start= A(neg(a['busy']),b['busy'])
    end=A(a['busy'],neg(b['busy']))
    ws=A(neg(a['wait']),b['wait']);we=A(a['wait'],neg(b['wait']))
    pub=f'(< {b["len"]} {a["len"]})'
    sr=stage_rank(a);srn=stage_rank(b)
    selected=A(eq('kind','2'),eq('actor_core','c'))
    obsctx=A(pre(),*(f('c') for f in V.CORE.values()),*(f('u') for f in V.CORE.values()),
        M.at(B.invariant(),'x'),M.at(B.invariant(),'ell'),M.at(B.invariant(),W.target('c')),
        imp(C.c('wait','c'),M.at(B.invariant(),C.c('want','c'))),
        imp(C.c('wait','u'),M.at(B.invariant(),C.c('want','u'))))
    # One head's potential while it has not retired/trapped. A per-case
    # contract verifies classification of new busy and wait episodes.
    for label,t in CAT.items():
        # Direct source predicates; no fairness or temporal assumptions.
        common=A(obsctx,t)
        noadv=A(common,neg(advance))
        props={
          'event_counter':imp(advance,O(A(eq(b['retired'],f'(+ {a["retired"]} 1)'),eq(b['traps'],a['traps'])),
                                    A(eq(b['traps'],f'(+ {a["traps"]} 1)'),eq(b['retired'],a['retired'])))),
          'head_tracks':imp(neg(advance),A(eq(b['head'],a['head']),eq(b['pc'],a['pc']))),
          'head_regs_frame':imp(neg(advance),eq(S.s('regs','c',True),S.s('regs','c'))),
          'head_resources':imp(neg(advance),A(f'(<= {b["len"]} {a["len"]})',f'(<= {srn} {sr})',imp(a['used'],b['used']))),
          'remote_frames':imp(neg(selected),A(*(eq(a[k],b[k]) for k in a))),
          'busy_retains_command':imp(A(a['busy'],b['busy']),A(eq(a['op'],b['op']),eq(a['target'],b['target']),eq(a['active'],b['active']))),
          'waiting_plan_stable':imp(A(a['wait'],b['wait']),A(*(eq(a[k],b[k]) for k in ('want','kind','idx','pa','pb','tag')))),
          'wait_exit_issues':imp(we,A(start,eq(b['target'],a['want']))),
          'wait_start_no_advance':imp(ws,A(neg(advance),neg(a['busy']),neg(b['busy']))),
          'no_advance_issue_class':imp(A(neg(advance),start),O(eq(b['op'],'2'),A(b['active'],neg(a['used']),b['used']),A(B.is_(b['op'],1,3),neg(b['active']),f'(< {srn} {sr})'))),
          'no_advance_store_completion':imp(A(neg(advance),end,eq(a['op'],'2')),eq(b['len'],f'(- {a["len"]} 1)')),
          'no_advance_arch_completion':imp(A(end,B.is_(a['op'],1,3),neg(a['active'])),advance),
          'idle_cpu_step_progress':imp(A(neg(advance),selected,neg(a['busy']),neg(a['wait']),neg(eq(a['stage'],'4'))),O(ws,start,f'(< {srn} {sr})')),
          'waiting_no_advance':imp(A(a['wait'],b['wait']),neg(advance)),
          'wait_invalid_forces_issue':imp(A(a['wait'],selected,neg(C.conflict(a['want'],'c'))),we),
          'nonhalted_stays_until_advance':imp(A(neg(eq(a['stage'],'4')),neg(advance)),neg(eq(b['stage'],'4'))),
          'victim_stable_invalid':imp(A(a['wait'],b['wait'],M.line(C.tag(a['want'],'c')),neg(C.resident(C.tag(a['want'],'c'),'c'))),neg(C.resident(C.tag(a['want'],'c'),'c',True))),
          'victim_directory_idle_evicts':imp(A(a['wait'],eq('kind','0'),eq('x',C.tag(a['want'],'c')),neg(eq(a['want'],'x')),eq(sel('g_tx','x'),NONE)),neg(C.resident('x','c',True))),
        }
        for n,p in props.items():yield 'episode/'+label+'/'+n,A(common,neg(p)),'unsat'

def publication_goals():
    a=core();b=core(n=True)
    selected=A(eq('kind','2'),eq('actor_core','c'))
    start=A(neg(a['busy']),b['busy']);end=A(a['busy'],neg(b['busy']))
    ws=A(neg(a['wait']),b['wait'])
    pub=f'(< {b["len"]} {a["len"]})';nonempty=f'(> {a["len"]} 0)'
    cred=W.f('allow','c');credn=W.f('allow','c',True);spend=A(cred,neg(credn))
    obsctx=A(pre(),*(f('c') for f in V.CORE.values()),*(f('u') for f in V.CORE.values()),
        M.at(B.invariant(),'x'),M.at(B.invariant(),'ell'),M.at(B.invariant(),W.target('c')),
        imp(C.c('wait','c'),M.at(B.invariant(),C.c('want','c'))))
    pos='pos';slot=W.f('slot','c')
    nextpos=ite(A(pub,f'(< {slot} {pos})'),f'(- {pos} 1)',pos)
    tracked=I.tag(pos,'c');done=A(pub,eq(slot,pos))
    rank=lambda j,n:f'(+ (* (+ K 1) {j}) (- K {W.f("skip","c",n)}))'
    yield 'publication/rank_range',A(pre(),W.cpuinv('c'),W.live(pos,'c'),neg(A(f'(<= 0 {rank(pos,False)})',f'(< {rank(pos,False)} (* Q (+ K 1)))'))),'unsat'
    for label,t in CAT.items():
        common=A(obsctx,t)
        props={
         'store_command_finishes_publication':imp(A(end,eq(a['op'],'2')),eq(b['len'],f'(- {a["len"]} 1)')),
         'publication_is_store_completion':imp(pub,A(end,eq(a['op'],'2'),selected)),
         'no_publication_no_credit_replenishment':imp(A(nonempty,neg(pub),neg(cred)),neg(credn)),
         'nonempty_optional_issue_spends':imp(A(nonempty,start,neg(eq(b['op'],'2'))),A(spend,eq(b['op'],'1'),neg(b['active']))),
         'nonempty_idle_step_progress':imp(A(nonempty,selected,neg(a['busy']),neg(a['wait'])),O(ws,start,spend)),
         'tracked_identity':imp(A(W.live(pos,'c'),neg(done)),A(W.live(nextpos,'c',True),eq(I.tag(nextpos,'c',True),tracked),
              eq(W.at('addr',nextpos,'c',True),W.at('addr',pos,'c')),eq(W.at('data',nextpos,'c',True),W.at('data',pos,'c')))),
         'tracked_publication_event':imp(A(W.live(pos,'c'),done),M.forall('prj',W.live('prj','c',True),neg(eq(I.tag('prj','c',True),tracked)))),
         'rank_preservation':imp(A(W.live(pos,'c'),neg(done)),ite(pub,f'(< {rank(nextpos,True)} {rank(pos,False)})',eq(rank(nextpos,True),rank(pos,False))))
        }
        for name,p in props.items():yield 'publication/'+label+'/'+name,A(common,neg(p)),'unsat'
def enqueue_goals():
    for label,(name,v) in NORMAL.items():
        if name!='enqueue':continue
        # Exact admitted STORE ticket at the new tail, and architectural
        # retirement event. Earlier proof identifies actual source event.
        t=CAT[label];old=W.f('len');ticket=I.v('ticket')
        post=A(eq(S.s('retired',n=True),f'(+ {S.s("retired")} 1)'),
          eq(S.s('traps',n=True),S.s('traps')),
          W.live(old,'u',True),eq(I.tag(old,'u',True),ticket),
          eq(W.at('addr',old,'u',True),I.v('addr')),eq(W.at('data',old,'u',True),I.v('data')))
        yield 'enqueue/'+label,A(pre(),W.cpuinv(),X.inv(),t,neg(post)),'unsat'
def goals():
    for name,(g,e) in W.clock_goals().items():yield name,g,e
    yield from enqueue_goals()
    yield from outer_bridge_goals()
    yield from episode_goals()
    yield from publication_goals()
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--output-dir',required=True,type=Path);ap.add_argument('--timeout-ms',type=int,default=4000);ap.add_argument('--jobs',type=int,default=6);ap.add_argument('--filter',default='');a=ap.parse_args()
    d=a.output_dir;d.mkdir(parents=True,exist_ok=True)
    j=[(n,g,e,DECL,str(d),a.timeout_ms) for n,g,e in goals() if re.search(a.filter,n)]
    print('queries',len(j),flush=True)
    results=[]
    with concurrent.futures.ProcessPoolExecutor(max_workers=a.jobs) as pool:
        for r in pool.map(V.run_one,j,chunksize=1):
            results.append(r)
            if not r['passed'] or len(results)%50==0:print(r,flush=True)
    summary=dict(passed=all(r['passed'] for r in results),complete=not bool(a.filter),queries=len(results),status_counts={s:sum(r['status']==s for r in results) for s in set(r['status'] for r in results)},results=results,
      source_sha256={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(Path(__file__).parent.glob('parameterized_*.py'))})
    (d/'summary.json').write_text(json.dumps(summary,indent=2)+'\n');print({k:summary[k] for k in ('passed','queries','status_counts')},flush=True)
    return 0 if summary['passed'] else 1
if __name__=='__main__':raise SystemExit(main())
