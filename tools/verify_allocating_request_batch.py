"""Pointwise certificates for allocating-batch candidate; fail closed."""
import argparse,concurrent.futures,json,hashlib
from pathlib import Path
import allocating_request_batch as P
import parameterized_tbe as Q
import verify_integrated_induction as V
import parameterized_refinement as RF
import parameterized_progress as PRO
from parameterized_progress import A,O,neg,eq,imp,ite,sel,store,valid,NONE
from verify_integrated_induction import M,W,B,C
import finite_shared_cache as F
import verify_integrated_totality as T
import verify_integrated_memory as MEM
import architectural_memory_reference as REF
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def pre():return A('(>= N 1)','(>= L 1)','(>= T 1)','(>= C 1)',valid('u'),valid('c'),M.line('x'),M.line('ell'),Q.slot('j'))
def goals():
    # Original per-line/TBE algebra is re-run, independent of larger source.
    for n,(g,e) in Q.goals().items():yield 'reuse/pool/'+n,Q.declarations(),g,e
    for n,(g,e) in Q.local_induction_goals().items():yield 'reuse/line/'+n,B.declarations(),g,e
    d=P.declarations();p=pre()
    def check(n,g,e='unsat'):return n,d,g,e
    a='ell';c='c';j='j'
    # Mapped actual TBE relation, finite L1 reservation and version frame.
    inv=A(P.line_inv('x'),P.line_inv(a),P.pool('u'),P.pool(c),
          C.inv('u'),C.inv(c),P.reservation(a,c),P.reservation('x','u'),
          M.forall('ab_r',M.line('ab_r'),P.reservation('ab_r','u')),
          M.forall('ab_r',Q.slot('ab_r'),P.permission_only('ab_r','u')),
          M.forall('ab_r',Q.slot('ab_r'),P.permission_only('ab_r',c)))
    for n in P.NAMES:
        t=P.step(n)
        # For non-credit, the exact physical RAM update equals the TBE
        # store, so pool and line induction are transported by substitution.
        yield check(n+'/exact_tbe_step',A(p,t,neg(P.q(Q.rule(n)))))
        yield check(n+'/architectural_frame',A(p,t,neg(P.frames(set(P.BASE)-P.CHANGED))))
        yield check(n+'/latest_history_frame',A(p,t,neg(P.frames({'g_latest','w_payload','w_ref'}))))
        yield check(n+'/permission_only',A(p,inv,t,neg(P.permission_only(j,c,True))))
        if n=='credit':
            # All existing resident lines keep their tag; admission checks
            # the would-be previous tag for both residency and reservation.
            inv2=A(inv,P.reservation(a,c),P.reservation('x','u'))
            yield check(n+'/reservation',A(p,inv2,t,neg(P.reservation(a,c,True))))
            yield check(n+'/capacity_resident',A(p,inv2,t,C.resident(a,c,True),neg(eq(C.tag(a,c,True),a))))
            ci='ab_k';tag=sel(C.c('tag',c,True),ci)
            yield check(n+'/capacity_tag_domain',A(p,inv2,t,f'(<= 0 {ci})',f'(< {ci} C)',
                neg(O(eq(tag,NONE),A(M.line(tag),eq(C.slot(tag),ci))))))
        else:
            yield check(n+'/reservation',A(p,inv,t,neg(P.reservation(a,c,True))))
            # Actual mode-changing rules only deliver newly resident
            # lines to a busy, reserved endpoint; all other modes frame or
            # become invalid. Prove pointwise instead of global quantifiers.
            if n.startswith('deliver_'):
                z=A(p,inv,t,eq('x',a),eq('u',c))
                yield check(n+'/delivery_needs_reservation',A(z,neg(eq(C.tag(a,c,True),a))))
            yield check(n+'/capacity_pointwise',A(p,inv,t,
                imp(C.resident(a,c),eq(C.tag(a,c),a)),C.resident(a,c,True),
                neg(eq(C.tag(a,c,True),a))))
            yield check(n+'/ram_write_authority',A(p,P.line_inv('x'),t,
                neg(eq(F.ram('v'),F.ram('v',n=True))),neg(eq(F.ram('v',n=True),W.latest('x')))))
            if n in ('grant_E','grant_S','grant_M'):
                yield check(n+'/ownerless_backing_token',A(p,P.line_inv('x'),F.ram_inv('x'),t,
                    eq(sel('g_owner','x'),NONE),neg(eq(sel(sel('g_grv_n','x'),'u'),F.ram('v')))))
            # Concrete write-back macro keeps all resident shared slots current.
            yield check(n+'/shared_cache_induction',A(p,F.small_static(),M.line(a),F.cache_inv(),t,neg(F.cache_inv(n=True))))
            yield check(n+'/ram_payload_induction',A(p,P.line_inv('x'),F.ram_inv(a),W.meminv('x'),t,neg(F.ram_inv(a,True))))
    # Prove credit totality and CPU/server choices using exactly original
    # pool guards; only operation code 2 and data-publishing completion removed.
    ctx=A(p,P.line_inv('x'),P.pool('u'),M.forall('ab_r',Q.slot('ab_r'),P.permission_only('ab_r','u')))
    gs=[B.repl(P.q(Q.parts(n)[0]),{'s':P.rev('x','u'),'newop':P.tb('op',P.rev('x','u'),'u')})
        for n in M.MANAGED+['issue','cpu_idle'] if n!='complete_write']
    yield check('totality/cpu',A(ctx,neg(O(*gs))))
    yield check('totality/network',A(p,neg(O(*(P.q(Q.parts(n)[0]) for n in M.NET+['net_idle'])))))
    # A directory step is a finite choice, or the exact logical complement.
    anydir=M.exists('ab_du',valid('ab_du'),B.repl(O(*(P.q(Q.parts(n)[0]) for n in M.DIR)),{'u':'ab_du'}))
    yield check('totality/directory',A(p,neg(O(anydir,P.q(Q.parts('dir_idle')[0])))))
    # Every occupied (line,core) has precisely one physical slot; conflicts
    # between distinct active lines cannot use the same physical L1 slot.
    yield check('reservation/distinct_lines_distinct_slots',A(p,neg(eq('x',a)),P.reservation('x',c),P.reservation(a,c),
        neg(eq(P.rev('x',c),NONE)),neg(eq(P.rev(a,c),NONE)),eq(C.slot('x'),C.slot(a))))
    # Initial state and boundary bridge (induction on actual line projection).
    it=P.init_terms(); init=A(*(eq(k,v) for k,v in it.items()))
    yield check('init/pool',A(p,init,neg(P.pool(c))))
    yield check('init/quiet_private',A(p,init,neg(A(P.ready(),P.reservation(a,c),P.permission_only(j,c)))))
    # On exit, no active pool slot => no per-line busy. Old architectural
    # busy/op fields are unchanged and idle; pointwise line invariant lifts.
    yield check('cut/empty_pool_busy',A(p,P.pool(c),P.quiet(),P.q(Q.busy(a,c))))
    yield check('cut/empty_pool_opcode',A(p,P.pool(c),P.quiet(),P.line_inv(a),neg(eq(P.q(Q.opcode(a,c)),'0'))))
    yield check('cut/source_line',A(p,P.line_inv(a),P.quiet(),
        M.forall('ab_f',valid('ab_f'),A(neg(P.q(Q.busy(a,'ab_f'))),eq(P.q(Q.opcode(a,'ab_f')),'0'),
            neg(W.b('ab_f')),eq(W.op('ab_f'),'0'))),
        neg(F.project(V.LINE['coherence'](a)))))
    # No data-bearing architectural event during admission/exit either.
    for n in ('skip','finish'):
        yield check(n+'/old_state_frame',A(p,P.step(n),neg(P.frames(P.BASE))))
    # Fixed scheduler control and exact actor enumeration (positive count).
    for n in ['skip','finish',*P.NAMES]:
        yield check(n+'/cursor',A(p,P.control(),P.step(n),neg(P.control(True))))
    # Cut and source-time interface. All resources controlling architectural
    # head/publication episodes are frozen. Only cap_tag can change; admission
    # is at a cut with no outstanding replacement/busy/eviction episode.
    for n in ['skip','finish',*P.NAMES]:
        t=P.step(n)
        yield check(n+'/reference_stutter',A(p,t,neg(A(*(eq(v,MEM.project(True)[k+'_n'])
            for k,v in MEM.project().items())))))
        yield check(n+'/origin_persists',A(p,t,P.occupied(j,c),
            neg(A(eq(sel(sel('ab_origin_id_n',c),j),sel(sel('ab_origin_id',c),j)),
                  eq(sel(sel('ab_origin_kind_n',c),j),sel(sel('ab_origin_kind',c),j))))))
        yield check(n+'/wt_version',A(p,P.line_inv('x'),t,'l1_wt',eq(F.ram('v'),W.latest('x')),
            neg(eq(F.ram('v',n=True),W.latest('x',True)))))
    # If no busy requests remain, a residual directory transaction can only
    # be an unheld grant acknowledgement; one directory visit clears it.
    nobusy=M.forall('ab_f',valid('ab_f'),neg(P.q(Q.busy('x','ab_f'))))
    yield check('drain/residual_gack',A(p,P.line_inv('x'),nobusy,neg(eq(sel('g_tx','x'),NONE)),
        eq('u',sel('g_tx','x')),neg(P.q(Q.parts('accept_gack')[0]))))
    # Actual admission prefix advances exactly once; no replenishment in
    # service. Rank is finite on positive T and decrements each visit.
    rank=lambda n=False:ite(P.admitting(n),f'(+ (* (- N 1 {P.suf("ab_core",n)}) T) (- T {P.suf("ab_slot",n)}))','0')
    for n in ['skip','credit']:
        yield check(n+'/admission_rank',A(p,P.control(),P.step(n),neg(eq(rank(True),f'(- {rank()} 1)'))))
    # Ready transport has no due packets at the quiescent cut, since no
    # pending/transaction/message lane can be live in the old invariant.
    lane=P.P.U.lane('nt_ot','x','u')
    yield check('cut/old_message_lanes_empty',A(p,P.old_idle(),F.project(V.LINE['coherence']('x')),
        P.P.U.kind('nt_ot'),lane))
    # Entry/cut equivalence via pointwise idle backend arrays.
    yield check('cut/entry_line',A(p,F.project(V.LINE['coherence'](a)),
        M.forall('ab_f',valid('ab_f'),A(neg(P.q(Q.busy(a,'ab_f'))),eq(P.q(Q.opcode(a,'ab_f')),'0'),
            neg(W.b('ab_f')),eq(W.op('ab_f'),'0'))),neg(P.line_inv(a))))
    # Negative component controls, with concrete parameter witnesses and
    # actual assignment expressions. These are not initialized reachability.
    oldtag=C.tag('x','u')
    credit_patch=P.patch('credit')[1]
    tags=store('cap_tag','u',store(C.c('tag'),C.slot('x'),'x'))
    # Prior reservation is line 0, both lines map to one slot. Without the
    # reservation guard, accepting line 1 overwrites line 0's cache tag.
    yield check('negative/reservation_alias',A(eq('N','1'),eq('L','2'),eq('T','2'),eq('C','1'),
        eq('u','0'),eq('c','0'),eq('x','1'),eq('ell','0'),eq('s','1'),eq('newop','3'),
        eq(oldtag,'0'),eq(P.rev('0','0'),'0'),eq(P.rev('1','0'),NONE),
        eq(P.tb('state','1','0'),'0'),neg(P.q(Q.busy('1','0'))),
        eq('cap_tag_n',tags),eq('ab_tb_reverse_n',credit_patch['ab_tb_reverse']),
        neg(P.reservation('0','0',True))),'sat')
    # Actual old write-completion rule from a concrete owned M state.
    init=M.line_init();init.update(busy=M.const(B.F['busy'],'true'),op=M.const(B.F['op'],'3'),
        mode=M.const(B.F['mode'],'2'),owner='0')
    g,patch=M.RULES['complete_write']
    yield 'negative/speculative_write',B.declarations(),A(eq('N','1'),eq('u','0'),
        *(eq(k,v) for k,v in init.items()),B.invariant(),g,
        *(eq(k+'_n',patch.get(k,k)) for k in B.F),neg(eq('latest','latest_n'))),'sat'
    # Nonvacuity of actual two allocating active TBEs: use same frozen
    # architectural state for both ROB decoded operations; whole initial
    # source trace still an independent integration acceptance obligation.
    # See trace_allocating_request_batch.py for a faithful reachable control.
def run(out,timeout,jobs):
    out=Path(out);out.mkdir(parents=True,exist_ok=True)
    here=Path(__file__).parent
    tasks=[(n,g,e,d,str(out),timeout) for n,d,g,e in goals()]
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
        rows=[]
        for r in pool.map(V.run_one,tasks):
            rows.append(r)
            if not r['passed']:print('FAILED',r['name'],r['status'],flush=True)
    sources={p.name:sha(p) for p in [here/'allocating_request_batch.py',here/'verify_allocating_request_batch.py',
             here/'parameterized_tbe.py',here/'parameterized_line.py',here/'multi_request_window.py',here/'finite_shared_cache.py']}
    report={'passed':all(r['passed'] for r in rows),'checks':len(rows),'results':rows,'source_sha256':sources,
            'scope':'Allocating permission batch pointwise obligations; not a standalone end-to-end architectural theorem.'}
    (out/'summary.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:report[k] for k in ('passed','checks')}),flush=True);return report
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--output-dir',required=True);ap.add_argument('--timeout-ms',type=int,default=8000);ap.add_argument('--jobs',type=int,default=8);args=ap.parse_args()
    raise SystemExit(0 if run(args.output_dir,args.timeout_ms,args.jobs)['passed'] else 1)
