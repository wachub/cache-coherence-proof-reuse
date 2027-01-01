"""C34 pointwise symbolic interface and join certificates; actual overlap catalogue."""
import argparse,concurrent.futures,json,hashlib
from pathlib import Path
import overlapping_allocating_requests as P
import verify_integrated_induction as V
import verify_integrated_progress as G
import verify_integrated_memory as MEM
import parameterized_tbe as Q
import finite_shared_cache as F
import verify_integrated_totality as VT
from verify_integrated_induction import M,W,C,B
from parameterized_progress import A,O,neg,eq,imp,ite,sel,valid,NONE,ZERO
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def pre():return A('(>= N 1)','(>= L 1)','(>= T 1)','(>= C 1)',valid('u'),valid('c'),M.line('x'),M.line('ell'),Q.slot('j'))
def snap(a,n=False):
    return A(*(eq(P.project(a,n)[k],sel(P.suf('sc_ram_v' if k=='mem' else 'g_'+k,n),a)) for k in P.LF),
        M.forall('lo_sf',valid('lo_sf'),A(neg(sel(P.project(a,n)['busy'],'lo_sf')),eq(sel(P.project(a,n)['op'],'lo_sf'),'0'))))
def tag_domain(c,k,n=False):
    a=sel(sel(P.suf('lo_tag',n),c),k)
    return O(eq(a,NONE),A(M.line(a),eq(C.slot(a),k)))
def tag_admit_relation(c,k,n=False):
    # Before service, nonprotected tags still equal base snapshot, and an
    # overwritten old tag refers only to an invalid, unbusy line.
    a=sel(sel(P.suf('lo_tag',n),c),k);old=sel(sel(P.suf('cap_tag',n),c),k)
    return A(imp(neg(P.protected(c,k,n)),eq(a,old)),
             imp(A(neg(eq(a,old)),M.line(old)),eq(C.mode(old,c,n),'0')))
def ready_empty(n=False):
    return A(eq(P.suf('lo_lease',n),ZERO),
      eq(P.suf('lo_t_busy',n),M.const(Q.F['t_busy'],ZERO)),
      eq(P.suf('lo_t_op',n),M.const(Q.F['t_op'],M.const(W.AI,'0'))),
      eq(P.suf('lo_tb_state',n),M.const(W.AA,M.const(W.AI,'0'))),
      eq(P.suf('lo_tb_reverse',n),M.const(W.AA,M.const(W.AI,NONE))))
def line_field(a,k,n=False):return sel(P.suf('sc_ram_v' if k=='mem' else 'g_'+k,n),a)
def grants_idle(a,n=False):return M.forall('lo_vc',valid('lo_vc'),A(neg(sel(P.project(a,n)['busy'],'lo_vc')),eq(sel(P.project(a,n)['op'],'lo_vc'),'0')))
def actor_guard(n):
    if n=='skip_admit':return P.admitting()
    if n=='skip_foreground':return P.opportunity()
    if n=='skip_unleased':return A(P.service(),neg(P.quiet()),eq('x','(div lo_index (+ 1 (* 2 N)))'),M.line('x'),neg(P.lease('x')))
    if n=='join':return A(P.service(),P.quiet())
    g,_=P.patch(n)
    if n=='credit':return A(P.admission(),g)
    if Q.actor(n)==2:g=A(g,eq('s',P.rev('x','u')),imp(Q.slot('s'),eq('newop',P.tb('op','s','u'))))
    return A(P.service(),neg(P.quiet()),P.actor(n),P.lease('x'),g)
def successor(n,t):
    keys={k+'_n' for k in P.BASE|P.STATE}|set(P.P.EVENT)|set(P.P.U.EVENT)|set(P.EVENT)
    assign={}
    for q in VT.flat(VT.parse(t)):
        if isinstance(q,list) and len(q)==3 and q[0]=='=' and isinstance(q[1],str) and q[1] in keys:
            assert q[1] not in assign,(n,q[1]);assign[q[1]]=VT.fmt(q[2])
    assert set(assign)==keys,(n,keys-set(assign))
    resolved={}
    while assign:
        available=[k for k,v in assign.items() if not(VT.free(VT.parse(v))&set(assign))]
        assert available,(n,list(assign))
        for k in available:resolved[k]=VT.inst(assign.pop(k),resolved)
    return VT.inst(t,resolved)
def goals():
    d=P.declarations();p=pre();a='ell';c='c';j='j';k='lo_obs_slot'
    call=lambda n,g,e='unsat':(n,d,g,e)
    # Exact start-copy interface; old source step witnesses are checked by
    # the pinned C32 catalogue. The new deterministic extension is total.
    start=P.assign(P.start_patch())
    init=A(*(eq(k,v) for k,v in P.init_terms().items()))
    yield call('initial/ready_empty',A(p,init,neg(ready_empty())))
    yield call('initial/pool',A(p,init,neg(P.pool(c))))
    yield call('start/control',A(p,start,neg(P.control(True))))
    yield call('start/snapshot',A(p,ready_empty(),start,P.admitting(True),neg(snap(a,True))))
    yield call('start/tag_domain',A(p,start,P.admitting(True),C.inv(c,True),f'(<= 0 {k})',f'(< {k} C)',neg(tag_domain(c,k,True))))
    yield call('start/tag_relation',A(p,start,P.admitting(True),ready_empty(),f'(<= 0 {k})',f'(< {k} C)',neg(tag_admit_relation(c,k,True))))
    yield call('start/old_tag_protected',A(p,start,ready_empty(),C.inv(c,True),f'(<= 0 {k})',f'(< {k} C)',neg(P.old_tag_protected(c,k,True))))
    yield call('start/ready_empty',A(p,start,ready_empty(),neg(ready_empty(True))))
    # Snapshot of an old idle line whose core mask is empty. This is an
    # implication on the actual local invariant, not an initialized proof.
    old=F.project(V.LINE['coherence'](a))
    cut=A(p,old,snap(a),P.old_line_quiet(a))
    yield call('admit/line_entry',A(cut,neg(P.line_inv(a))))
    # No original queue message can still target that old line.
    yield call('admit/old_lane_empty',A(p,P.old_line_quiet(a),old,P.P.U.kind('nt_ot'),P.P.U.lane('nt_ot',a,c)))
    # Pointwise local checks for every concrete lease microstep. Q pool
    # induction and line induction are pinned from C33 and exact projection.
    for n in ['skip_admit','skip_foreground','skip_unleased','join',*P.NAMES]:
        t=P.step(n)
        yield call(n+'/constructive',A(p,actor_guard(n),neg(successor(n,t))))
        yield call(n+'/control',A(p,P.control(),t,neg(P.control(True))))
        yield call(n+'/reference_stutter',A(p,t,neg(A(*(eq(v,MEM.project(True)[key+'_n']) for key,v in MEM.project().items())))))
        yield call(n+'/progress_resources',A(p,t,neg(A(*(eq(G.core(c)[key],G.core(c,True)[key]) for key in G.core(c) if key!='tag'),
            eq(W.f('allow',c),W.f('allow',c,True)),eq(W.f('skip',c),W.f('skip',c,True)),
            eq(W.f('slot',c),W.f('slot',c,True)),*(eq(key,key+'_n') for key in W.CT)))))
        if n=='join':continue
        yield call(n+'/snapshot_base_frame',A(p,t,neg(P.frames(P.BASE))))
        yield call(n+'/origin_identity',A(p,t,P.occupied(j,c),neg(A(eq(P.origin('kind',j,c),P.origin('kind',j,c,True)),eq(P.origin('id',j,c),P.origin('id',j,c,True))))))
        if n in P.NAMES:
            yield call(n+'/exact_tbe',A(p,t,neg(P.q(Q.rule(n)))))
            mapped=A(p,P.q(Q.rule(n)),P.pool(c),P.pool('u'),P.line_inv('x'))
            # Independent pool induction without assuming coherence of
            # arbitrary, possibly busy nonleased snapshot rows.
            if n=='credit':
                # Universal postconditions checked at arbitrary witnesses.
                # Split the quantified conjunction without dropping a premise.
                for part,witness,label in zip(VT.parse(P.pool(c,True))[1:],('j','ell'),('slot','line')):
                    assert part[0]=='forall' and len(part[1])==1
                    body=VT.inst(VT.fmt(part[2]),{part[1][0][0]:witness})
                    before=VT.parse(P.pool(c))[1 if label=='slot' else 2]
                    before_body=VT.inst(VT.fmt(before[2]),{before[1][0][0]:witness})
                    # Credit changes only reverse[x] and one free slot.
                    # The observer's own pre-invariant instance suffices;
                    # no unrelated row or nested quantifier is needed.
                    yield call(n+'/pool_weak_context/'+label,A(p,Q.slot('s'),P.q(Q.rule(n)),before_body,neg(body)))
            else:
                yield call(n+'/pool_weak_context',A(mapped,neg(P.pool(c,True))))
            yield call(n+'/off_line_frame',A(p,t,neg(eq(a,'x')),
                neg(A(*(eq(P.project(a)[key],P.project(a,True)[key]) for key in P.project(a))))))
            yield call(n+'/local_line_induction',A(p,P.q(Q.rule(n)),P.line_inv('x'),neg(P.line_inv('x',True))))
            ctx=A(p,t,P.pool(c),P.pool('u'),P.line_inv('x'),P.private_capacity(a,c),P.private_capacity('x','u'),
                  P.permission_only(j,c),M.forall('lo_pj',Q.slot('lo_pj'),P.permission_only('lo_pj','u')))
            yield call(n+'/permission_only',A(ctx,neg(P.permission_only(j,c,True))))
            if n=='credit':
                td=A(p,t,tag_domain(c,k),f'(<= 0 {k})',f'(< {k} C)')
                yield call(n+'/tag_domain',A(td,neg(tag_domain(c,k,True))))
                yield call(n+'/new_lease_quiet',A(p,t,eq(a,'x'),neg(P.old_line_quiet(a,True))))
                yield call(n+'/snapshot',A(p,t,snap(a),neg(snap(a,True))))
                # Old source invariant and frozen admission snapshot guarantee
                # that the old tag of a newly protected slot is invalid if
                # overwritten. Only the one chosen core/slot can change.
                # Check exact arbitrary resident and reserved line observers.
                prev=P.tag('x','u');extra=A(C.inv(c),C.inv('u'),snap(a),snap('x'),
                    tag_admit_relation(c,C.slot(a)),tag_admit_relation('u',C.slot('x')),
                    imp(M.line(prev),snap(prev)),imp(M.line(prev),P.private_capacity(prev,'u')),
                    P.private_capacity('x',c),tag_domain('u',C.slot('x')),tag_domain(c,C.slot(a)))
                yield call(n+'/capacity',A(ctx,extra,neg(P.private_capacity(a,c,True))))
                yield call(n+'/tag_relation',A(p,t,C.inv(c),C.inv('u'),tag_admit_relation(c,k),f'(<= 0 {k})',f'(< {k} C)',
                    imp(M.line(prev),snap(prev)),tag_domain('u',C.slot('x')),neg(tag_admit_relation(c,k,True))))
                yield call(n+'/old_tag_protected',A(p,t,C.inv(c),tag_admit_relation(c,k),f'(<= 0 {k})',f'(< {k} C)',tag_domain(c,k),neg(P.old_tag_protected(c,k,True))))
                yield call(n+'/separation_slot',A(p,t,valid(c),f'(<= 0 {k})',f'(< {k} C)',
                    imp(P.protected(c,k),P.no_slot_use(c,k)),tag_domain(c,k),
                    P.protected(c,k,True),neg(P.no_slot_use(c,k,True))))
            else:
                yield call(n+'/capacity',A(ctx,neg(P.private_capacity(a,c,True))))
                yield call(n+'/mem_write_authority',A(p,t,P.line_inv('x'),neg(eq(P.project('x')['mem'],P.project('x',True)['mem'])),
                    neg(eq(P.project('x',True)['mem'],P.project('x')['latest']))))
                yield call(n+'/latest_frame',A(p,t,neg(eq(P.project(a)['latest'],P.project(a,True)['latest']))))
                yield call(n+'/wt_escrow',A(p,t,P.line_inv('x'),eq(P.project(a)['mem'],P.project(a)['latest']),
                    neg(eq(P.project(a,True)['mem'],P.project(a,True)['latest']))))
                if n in ('grant_S','grant_E','grant_M'):
                    yield call(n+'/ownerless_escrow_grant',A(p,t,P.line_inv('x'),eq(P.project('x')['owner'],NONE),
                        neg(eq(sel(P.project('x',True)['grv'],'u'),P.project('x')['mem']))))

                if n.startswith('complete_'):
                    yield call(n+'/exact_completion_event',A(ctx,t,neg(A('lo_done',eq('lo_event_id',P.origin('id')),eq('lo_event_epoch',P.tb('epoch','s','u')),
                        eq(P.tb('state','s','u',True),'0'),eq('lo_stale',neg(P.origin_live()))))))
    # Join: matching per-line masks at the exact old invariant. All
    # fields of the active foreground target, and the selected victim of
    # an existing wait, are untouched; old source actor clock is frozen.
    t=P.step('join');inv=A(p,t,P.quiet(),P.separation(),P.pool(c),P.line_inv(a),P.private_capacity(a,c))
    yield call('join/ready_empty',A(p,t,neg(ready_empty(True))))
    yield call('join/pool',A(p,t,P.pool(c),neg(P.pool(c,True))))
    yield call('join/physical_line',A(p,t,P.lease(a),neg(A(*(eq(line_field(a,key,True),P.project(a)[key]) for key in P.LF)))))
    yield call('join/other_line',A(p,t,neg(P.lease(a)),neg(A(*(eq(line_field(a,key,True),line_field(a,key)) for key in P.LF)))))
    yield call('join/lease_busy_empty',A(inv,P.lease(a),sel(P.project(a)['busy'],c)))
    yield call('join/line_invariant',A(p,t,P.lease(a),P.line_inv(a),
        M.forall('lo_zc',valid('lo_zc'),A(neg(sel(P.project(a)['busy'],'lo_zc')),eq(sel(P.project(a)['op'],'lo_zc'),'0'),
          neg(M.busy_at(a,'lo_zc',True)))),neg(F.project(V.LINE['coherence'](a,True)))))
    yield call('join/unleased_coherence',A(p,t,neg(P.lease(a)),F.project(V.LINE['coherence'](a)),neg(F.project(V.LINE['coherence'](a,True)))))
    yield call('join/resident_tag',A(inv,C.resident(a,c,True),neg(eq(C.tag(a,c,True),a))))
    yield call('join/tag_domain',A(p,t,C.inv(c),tag_domain(c,k),f'(<= 0 {k})',f'(< {k} C)',
        neg(tag_domain_source(c,k,True))))
    yield call('join/busy_slot',A(p,t,P.separation(),C.inv(c),W.b(c),neg(eq(C.tag(W.target(c),c,True),C.tag(W.target(c),c)))))
    yield call('join/wait_slot',A(p,t,P.separation(),C.c('wait',c),neg(eq(C.tag(C.c('want',c),c,True),C.tag(C.c('want',c),c)))))
    victim=C.tag(C.c('want',c),c);slot=C.slot(C.c('want',c))
    yield call('join/wait_victim_unleased',A(p,P.separation(),C.c('wait',c),M.line(victim),
        P.old_tag_protected(c,slot),P.lease(victim)))
    yield call('join/wait_victim',A(p,t,C.c('wait',c),M.line(victim),neg(P.lease(victim)),
        neg(eq(C.mode(victim,c,True),C.mode(victim,c)))))
    # RAM/cache update at join is pointwise actual physical writeback.
    yield call('join/ram_payload',A(p,t,F.ram_inv(a),neg(F.ram_inv(a,True))))
    yield call('join/shared_cache',A(p,t,F.small_static(),F.cache_inv(),neg(F.cache_inv(n=True))))
    yield call('join/wt',A(p,t,'l1_wt',eq(F.ram('v',a),W.latest(a)),P.line_inv(a),
        imp(P.lease(a),eq(P.project(a)['mem'],P.project(a)['latest'])),
        imp(P.lease(a),eq(P.project(a)['latest'],W.latest(a))),
        neg(eq(F.ram('v',a,True),W.latest(a,True)))))
    yield call('join/latest_history',A(p,t,imp(P.lease(a),eq(P.project(a)['latest'],W.latest(a))),
        neg(A(eq(W.latest(a),W.latest(a,True)),eq(sel('w_payload',a),sel('w_payload_n',a))))))
    # Progress actors after join: foreground busy/eviction targets are
    # unleased, so exact old line rank and victim state are unchanged.
    yield call('join/busy_line_frame',A(p,t,P.separation(),W.b(c),M.line(W.target(c)),
        neg(A(*(eq(line_field(W.target(c),key),line_field(W.target(c),key,True)) for key in P.LF)))))
    # All old components not involving line modes/tags frame. The plan is
    # guarded by a stable target which is unleased.
    for key in ['cpu_wellformedness','store_buffer','architectural_speculation','rob','replacement_plan']:
        yield call('join/core/'+key,A(p,t,P.separation(),V.CORE[key](c),neg(V.CORE[key](c,True))))
    yield call('join/eviction_interface',A(p,t,V.LINE['eviction_interface'](a),neg(V.LINE['eviction_interface'](a,True))))
    yield call('join/memory_reference',A(p,t,W.meminv(a),imp(P.lease(a),eq(P.project(a)['latest'],W.latest(a))),neg(W.meminv(a,True))))
    # Exact old-source guards and permission overlay frames. All 97 old
    # alternatives use these identical extension conjuncts; no representative
    # source behavior is presumed: every original t is retained structurally.
    xrel=A(P.opportunity(),P.source_arbiter(),P.assign({'lo_phase':'2'}),P.event(foreground=True))
    yield call('concurrent/separation',A(p,xrel,neg(P.separation(True))))
    yield call('concurrent/old_lease_frame',A(p,xrel,P.lease(a),neg(P.line_frame(a))))
    yield call('concurrent/overlay_frame',A(p,xrel,neg(P.frames(set(P.STATE)-{'lo_phase'}))))
    yield call('concurrent/old_tag_protected',A(p,xrel,f'(<= 0 {k})',f'(< {k} C)',neg(P.old_tag_protected(c,k,True))))
    yield call('concurrent/physical_capacity_unleased',A(p,xrel,neg(P.lease(a)),P.private_capacity(a,c),
        neg(P.private_capacity(a,c,True))))
    yield call('concurrent/physical_capacity_leased',A(p,xrel,P.lease(a),P.private_capacity(a,c),P.old_tag_protected(c,C.slot(a)),
        neg(P.private_capacity(a,c,True))))
    yield call('concurrent/turn_bound',A(p,xrel,neg(P.service(True))))
    # Read/RFO data cannot publish in overlay. Ref changes in actual source
    # only, C29 is re-used on exact old relation.
    # Original TBE CPU choice coverage after restricting op code 2.
    ctx=A(p,P.line_inv('x'),P.pool('u'),M.forall('lo_pj',Q.slot('lo_pj'),P.permission_only('lo_pj','u')))
    gs=[B.repl(P.q(Q.parts(n)[0]),{'s':P.rev('x','u'),'newop':P.tb('op',P.rev('x','u'),'u')})
        for n in M.MANAGED+['issue','cpu_idle'] if n!='complete_write']
    yield call('totality/cpu',A(ctx,neg(O(*gs))))
    yield call('totality/network',A(p,neg(O(*(P.q(Q.parts(n)[0]) for n in M.NET+['net_idle'])))))
    anydir=M.exists('lo_du',valid('lo_du'),B.repl(O(*(P.q(Q.parts(n)[0]) for n in M.DIR)),{'u':'lo_du'}))
    yield call('totality/directory',A(p,neg(O(anydir,P.q(Q.parts('dir_idle')[0])))))
    # Explicit phase/cursor progress interface. These checks do not rely
    # on a fairness hypothesis for optional source opportunities.
    rank=lambda n=False:ite(P.admitting(n),f'(+ (* (- N 1 {P.suf("lo_core",n)}) T) (- T {P.suf("lo_slot",n)}))','0')
    for n in ('skip_admit','credit'):
        yield call(n+'/scan_rank',A(p,P.control(),P.step(n),neg(eq(rank(True),f'(- {rank()} 1)'))))
    for n in ['skip_unleased',*[k for k in P.NAMES if k!='credit']]:
        yield call(n+'/service_cursor',A(p,P.step(n),neg(A(P.opportunity(True),eq('lo_index_n',f'(mod (+ lo_index 1) {P.actors()})')))))
    yield call('skip_foreground/exact_turn',A(p,P.step('skip_foreground'),neg(A(P.service(True),eq('lo_index_n','lo_index')))))
    yield call('concurrent/exact_turn',A(p,xrel,neg(eq('lo_index_n','lo_index'))))
    width='(+ 1 (* 2 N))';r=f'(mod lo_index {width})';line=f'(div lo_index {width})'
    yield call('totality/sweep_actor_domain',A(p,P.control(),P.service(),neg(A(M.line(line),
        O(eq(r,'0'),A(f'(<= 1 {r})',f'(<= {r} N)'),A(f'(< N {r})',f'(<= {r} (* 2 N))'))))))
    # No logically frozen source lane can hold a real pending packet; a
    # join of a drained TBE cannot introduce one in an old transport epoch.
    yield call('join/no_old_lane',A(p,t,P.lease(a),P.P.U.kind('nt_ot'),
        F.project(V.LINE['coherence'](a,True)),P.old_line_quiet(a,True),P.P.U.lane('nt_ot',a,c,True)))
    yield call('join/old_line_quiet',A(p,t,P.lease(a),P.separation(),neg(P.old_line_quiet(a,True))))
    # Guard controls: conflict arbitration is explicit in the actual
    # relation, not a property assumed from the selected schedule.
    yield call('conflict/no_new_foreground_on_leased_line',A(p,xrel,P.lease(a),W.b(c,True),eq(W.target(c,True),a)))
    yield call('conflict/no_new_foreground_on_protected_slot',A(p,xrel,P.protected(c,k),f'(<= 0 {k})',f'(< {k} C)',
        W.b(c,True),eq(C.slot(W.target(c,True)),k)))
    yield call('conflict/no_credit_blocks_old_slot',A(p,P.step('credit'),W.b('u'),eq(C.slot(W.target('u')),C.slot('x'))))
    # Disabled mode is exact C32 (nothing inserted).
    yield call('disabled/no_start',A('(= T 0)',P.ready(),start,ready_empty(),neg(P.ready(True))))
    # Once all requests have completed, only residual gack can need service.
    nobusy=M.forall('lo_bc',valid('lo_bc'),neg(sel(P.project('x')['busy'],'lo_bc')))
    yield call('drain/residual_gack',A(p,P.line_inv('x'),nobusy,neg(eq(P.project('x')['tx'],NONE)),eq('u',P.project('x')['tx']),
        neg(P.q(Q.parts('accept_gack')[0]))))
def tag_domain_source(c,k,n=False):
    a=sel(C.c('tag',c,n),k)
    return O(eq(a,NONE),A(M.line(a),eq(C.slot(a),k)))
def run(out,timeout,jobs):
    out=Path(out);out.mkdir(parents=True,exist_ok=True)
    tasks=[(n,g,e,d,str(out),timeout) for n,d,g,e in goals()]
    print('queries',len(tasks),flush=True)
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
        rows=[]
        for r in pool.map(V.run_one,tasks):
            rows.append(r)
            if not r['passed']:print('FAILED',r['name'],r['status'],flush=True)
    report={'passed':all(r['passed'] for r in rows),'checks':len(rows),'results':rows}
    (out/'summary.json').write_text(json.dumps(report,indent=2)+'\n')
    print({k:report[k] for k in ('passed','checks')},flush=True);return report
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--output-dir',required=True);ap.add_argument('--timeout-ms',type=int,default=8000);ap.add_argument('--jobs',type=int,default=8);a=ap.parse_args()
    raise SystemExit(0 if run(a.output_dir,a.timeout_ms,a.jobs)['passed'] else 1)
