"""Source-bound local certificates for the actual C35 candidate relation.
Do not infer full P2 from these checks alone: see documented remaining bridges.
"""
import argparse, concurrent.futures, json, hashlib
from collections import Counter,defaultdict
from functools import lru_cache
from pathlib import Path
import online_allocating_requests as O35
import p2_local_composition as LC
import p2_completion_contract as OLD
import verify_overlapping_allocating_requests as C34
import verify_integrated_induction as V
import verify_integrated_totality as VT
import verify_integrated_memory as MEM
import verify_integrated_progress as VV
import architectural_memory_reference as REF
import finite_shared_cache_gate as CHECK
from verify_integrated_induction import M,W,R,B,S,C
from parameterized_progress import A,O,neg,eq,imp,ite,sel,store,valid,NONE
P=O35.P; Q=P.Q; F=P.F
HERE=Path(__file__).resolve().parent
D=O35.declarations()+'\n(declare-const ref_pos Int)\n'+'\n'.join(f'(declare-const {k} Int)' for k in ('on_m','on_gap','on_cycles','on_budget'))
PRE=A('(>= N 1)','(>= L 1)','(>= D 1)','(>= C 1)','(>= R 1)','(>= T 1)','(>= Q 1)','(>= G 1)','(>= P 1)','(>= K 0)','(>= rh_h 0)',valid('u'),valid('c'),M.line('x'),M.line('ell'),Q.slot('j'))
def q(n,g,e='unsat'):return n,D,g,e
def invcap(a,c,n=False):
    # A resident logical source snapshot of a leased line retains its
    # reserved physical tag until the line is returned (even if invalidated).
    return imp(A(P.lease(a,n),C.resident(a,c,n)),eq(P.tag(a,c,n),a))
def latest(a,n=False):return imp(P.lease(a,n),eq(P.project(a,n)['latest'],W.latest(a,n)))
def receiptinv(c='c',j='rh_slot',n=False):return LC.rcinv(c,j,n)
def lease_domain(n=False):return M.forall('on_bad',neg(M.line('on_bad')),neg(P.lease('on_bad',n)))
def control_goals():
    a='ell';c='c'
    init=A(*(eq(k,v) for k,v in O35.initial_terms().items()))
    yield q('init/control',A(PRE,init,neg(O35.control())))
    yield q('init/no_lease',A(PRE,init,O35.has_lease()))
    yield q('init/lease_domain',A(PRE,init,neg(lease_domain())))
    yield q('init/pool',A(PRE,init,neg(P.pool(c))))
    yield q('init/receipt',A(PRE,init,neg(receiptinv())))
    yield q('init/credit_budget',A(PRE,init,O35.used(c,a)))
    yield q('init/snapshot_tag',A(PRE,init,neg(invcap(a,c))))
    yield q('init/physical_capacity',A(PRE,init,C.inv(c),neg(P.private_capacity(a,c))))
    yield q('init/separation',A(PRE,init,neg(P.separation())))
    yield q('init/permission_only',A(PRE,init,neg(P.permission_only('j',c))))
    yield q('init/tag_domain',A(PRE,init,'(<= 0 lo_obs_slot)','(< lo_obs_slot C)',neg(C34.tag_domain(c,'lo_obs_slot'))))
    yield q('init/latest_bridge',A(PRE,init,neg(latest(a))))
    # Source cases share an identical new extension conjunct. Verify it
    # once; structural coverage checks every exact old relation.
    src=A(O35.phase(0),O35.assign(O35.next_source(True)))
    groups=[('source',src),('receipt',O35.receipt_source()),('credit_new',O35.credit(True)),('credit_existing',O35.credit(False))]
    groups.extend((n,O35.local(n)) for n in O35.LOCAL)
    for n,t in groups:
        yield q('control/'+n,A(PRE,O35.control(),t,neg(O35.control(True))))
        yield q('lease_domain/'+n,A(PRE,lease_domain(),t,neg(lease_domain(True))))
        if n in ('source','receipt'):
            yield q('clock/'+n,A(PRE,t,neg(A(O35.phase(1,True),eq('lo_index_n','lo_index'),neg(O35.used(c,a,True))))))
        elif n=='skip_source':
            yield q('clock/'+n,A(PRE,t,neg(A(O35.phase(1,True),eq('lo_index_n','lo_index'),O35.has_lease()))))
        elif n in ('skip_admit','credit_new','credit_existing'):
            yield q('clock/'+n,A(PRE,t,neg(A(O35.phase(2,True),eq('lo_index_n','lo_index')))))
        elif n in ('return','skip_return'):
            yield q('clock/'+n,A(PRE,t,neg(A(O35.phase(0,True),eq('lo_index_n',f'(mod (+ lo_index 1) {P.actors()})')))))
        else:
            yield q('clock/'+n,A(PRE,t,neg(A(O35.phase(3,True),eq('lo_index_n','lo_index')))))
        if n.startswith('credit'):
            yield q('budget/'+n+'/fresh_charge',A(PRE,t,O35.used('u','x')))
            yield q('budget/'+n+'/post_charge',A(PRE,t,neg(O35.used('u','x',True))))
            yield q('budget/'+n+'/other_charge_frame',A(PRE,t,neg(A(eq(c,'u'),eq(a,'x'))),neg(eq(O35.used(c,a),O35.used(c,a,True)))))
        elif n not in ('source','receipt'):
            yield q('budget/'+n+'/frame',A(PRE,t,neg(eq('on_used_n','on_used'))))
        if n not in ('source','receipt'):
            yield q('reference/'+n+'/stutter',A(PRE,t,neg(A(*(eq(v,MEM.project(True)[f+'_n']) for f,v in MEM.project().items())))))
        if n!='complete_read':
            yield q('receipt/frame/'+n,A(PRE,t,neg(P.frames({'rc_'+k for k in LC.RF}))))
    yield q('disabled/phase0',A('(>= N 1)','(>= L 1)','(= T 0)',O35.control(),src,neg(O35.phase(0,True))))
    yield q('disabled/no_skip',A('(= T 0)',O35.local('skip_source')))
    yield q('clock/service_domain',A(PRE,O35.control(),neg(M.line(O35.line()))))
    yield q('clock/return_exclusive',A(PRE,O35.local_parts('return')[0],O35.local_parts('skip_return')[0]))
    yield q('clock/return_total_guard',A(PRE,O35.control(),O35.phase(3),eq('x',O35.line()),neg(O(O35.local_parts('return')[0],O35.local_parts('skip_return')[0]))))

def credit_goals():
    a='ell';c='c';j='j';k='lo_obs_slot'
    for fresh in (False,True):
        name='credit_new' if fresh else 'credit_existing';t=O35.credit(fresh)
        line_pre=F.project(V.LINE['coherence']('x')) if fresh else P.line_inv('x')
        ctx=A(PRE,t,line_pre,P.pool('u'),P.pool(c),P.private_capacity(a,c),P.private_capacity('x','u'),
             C.inv('u'),C.inv(c),P.separation(),LC.tag_context(),invcap(a,c),invcap('x','u'),
             imp(M.line(P.actual_tag('x','u')),P.private_capacity(P.actual_tag('x','u'),'u')))
        yield q(name+'/line_induction',A(ctx,neg(P.line_inv('x',True))))
        yield q(name+'/pool',A(ctx,neg(P.pool(c,True))))
        yield q(name+'/physical_capacity',A(ctx,neg(P.private_capacity(a,c,True))))
        yield q(name+'/snapshot_tag',A(ctx,neg(invcap(a,c,True))))
        yield q(name+'/source_snapshot_frame',A(PRE,t,neg(P.frames(P.BASE))))
        yield q(name+'/latest_bridge',A(ctx,latest(a),neg(latest(a,True))))
        backing=F.ram('v',a) if fresh else P.project(a)['mem']
        yield q(name+'/wt',A(ctx,'l1_wt',imp(P.lease(a),eq(P.project(a)['mem'],W.latest(a))),eq(F.ram('v',a),W.latest(a)),
            neg(imp(P.lease(a,True),eq(P.project(a,True)['mem'],W.latest(a,True))))))
        yield q(name+'/tag_domain',A(ctx,'(<= 0 lo_obs_slot)','(< lo_obs_slot C)',neg(C34.tag_domain(c,k,True))))
        yield q(name+'/old_tag_protected',A(ctx,'(<= 0 lo_obs_slot)','(< lo_obs_slot C)',neg(P.old_tag_protected(c,k,True))))
        yield q(name+'/separation',A(ctx,neg(P.separation(True))))
        yield q(name+'/permission_only',A(ctx,P.permission_only(j,c),neg(P.permission_only(j,c,True))))
        yield q(name+'/occupied_identity',A(ctx,P.occupied(j,c),neg(A(P.occupied(j,c,True),
            *(eq(P.tb(f,j,c),P.tb(f,j,c,True)) for f in ('epoch','op','line')),
            *(eq(P.origin(f,j,c),P.origin(f,j,c,True)) for f in ('id','kind'))))))
        yield q(name+'/new_credit',A(ctx,neg(A(eq(P.tb('state','s','u',True),'1'),eq(P.rev('x','u',True),'s'),
            eq(P.origin('id','s','u',True),P.A33.origin_id())))))
        yield q(name+'/other_line',A(ctx,neg(eq(a,'x')),P.lease(a),neg(A(*(eq(v,P.project(a,True)[f]) for f,v in P.project(a).items())))))
        # A newly acquired line cannot have an occupied preexisting request.
        if fresh:yield q(name+'/no_old_reverse',A(PRE,t,neg(eq(P.rev('x',c),NONE))))

def return_and_base_goals():
    a='ell';c='c';k='lo_obs_slot'
    t=O35.local('return')
    ctx=A(PRE,t,P.separation(),C.inv(c),P.private_capacity(a,c),invcap(a,c),C34.tag_domain(c,k),
       P.old_tag_protected(c,k),P.old_tag_protected(c,C.slot(a)),P.line_inv('x'))
    # The local physical capacity invariant does not by itself imply the
    # source snapshot capacity while other leased lines remain active.
    yield q('return/physical_capacity',A(ctx,neg(P.private_capacity(a,c,True))))
    yield q('return/remaining_separation',A(PRE,t,P.separation(),neg(P.separation(True))))
    yield q('return/pool',A(PRE,t,P.pool(c),neg(P.pool(c,True))))
    yield q('return/permission_only',A(PRE,t,P.pool(c),P.permission_only('j',c),neg(P.permission_only('j',c,True))))
    yield q('return/old_tag_protected',A(ctx,'(<= 0 lo_obs_slot)','(< lo_obs_slot C)',neg(P.old_tag_protected(c,k,True))))
    yield q('return/physical_line',A(PRE,t,neg(A(*(eq(LC.field(a,f),LC.field(a,f,True)) for f in P.LF)))))
    yield q('return/physical_tag',A(PRE,t,'(<= 0 lo_obs_slot)','(< lo_obs_slot C)',neg(eq(LC.ptag(c,k),LC.ptag(c,k,True)))))
    yield q('return/source_resident_tag',A(ctx,C.resident(a,c,True),neg(eq(C.tag(a,c,True),a))))
    yield q('return/snapshot_tag',A(ctx,neg(invcap(a,c,True))))
    yield q('return/source_capacity',A(ctx,M.forall('on_ra',M.line('on_ra'),A(P.private_capacity('on_ra',c),invcap('on_ra',c),P.old_tag_protected(c,C.slot('on_ra')))),
        M.forall('on_rk',A('(<= 0 on_rk)','(< on_rk C)'),C34.tag_domain(c,'on_rk')),
        neg(C.inv(c,True))))
    yield q('return/latest_bridge',A(ctx,latest(a),neg(latest(a,True))))
    yield q('return/no_occupied_removed',A(ctx,P.pool(c),Q.slot('j'),P.occupied('j',c),eq(P.tb('line','j',c),'x')))
    # Source transport lanes on the returned line were absent, and
    # are absent afterwards; a local return cannot create a source packet.
    yield q('return/no_old_lanes',A(ctx,P.old_line_quiet('x'),F.project(V.LINE['coherence']('x',True)),
         O35.U.kind('nt_ot'),O35.U.lane('nt_ot','x',c,True)))
    yield q('return/wt',A(ctx,'l1_wt',eq(F.ram('v',a),W.latest(a)),
         imp(P.lease(a),eq(P.project(a)['mem'],W.latest(a))),latest(a),neg(eq(F.ram('v',a,True),W.latest(a,True)))))
    yield q('return/ram_payload',A(ctx,F.ram_inv(a),neg(F.ram_inv(a,True))))
    yield q('return/shared_cache',A(ctx,F.small_static(),F.cache_inv(),neg(F.cache_inv(n=True))))
    yield q('return/source_coherence_x',A(ctx,P.old_line_quiet('x'),neg(F.project(V.LINE['coherence']('x',True)))))
    yield q('return/source_coherence_other',A(PRE,t,neg(eq(a,'x')),F.project(V.LINE['coherence'](a)),neg(F.project(V.LINE['coherence'](a,True)))))
    victim=C.tag(C.c('want',c),c)
    yield q('return/wait_victim',A(ctx,C.c('wait',c),M.line(victim),P.old_tag_protected(c,C.slot(C.c('want',c))),
         neg(A(eq(C.tag(C.c('want',c),c,True),victim),eq(C.mode(victim,c,True),C.mode(victim,c))))))
    yield q('return/busy_target',A(ctx,W.b(c),M.line(W.target(c)),neg(A(eq(C.tag(W.target(c),c,True),C.tag(W.target(c),c)),
         *(eq(C34.line_field(W.target(c),f,True),C34.line_field(W.target(c),f)) for f in P.LF)))))
    yield q('return/transport_frame',A(ctx,F.project(V.LINE['coherence'](a)),P.old_line_quiet('x'),F.project(V.LINE['coherence']('x',True)),
         O35.U.kind('nt_ot'),neg(A(eq(O35.U.lane('nt_ot',a,c),O35.U.lane('nt_ot',a,c,True)),
           imp(O35.U.lane('nt_ot',a,c),A(eq(O35.U.version('nt_ot',a,c),O35.U.version('nt_ot',a,c,True)),
                 eq(O35.U.data('nt_ot',a,c),O35.U.data('nt_ot',a,c,True)))),O35.P.frames(O35.U.STATE)))))
    for f,key in [(V.CORE[k],k) for k in ('cpu_wellformedness','store_buffer','architectural_speculation','rob','replacement_plan')]:
        yield q('return/core/'+key,A(ctx,f(c),neg(f(c,True))))
    yield q('return/eviction_interface',A(ctx,V.LINE['eviction_interface'](a),neg(V.LINE['eviction_interface'](a,True))))
    yield q('return/source_reference',A(ctx,W.meminv(a),latest(a),neg(W.meminv(a,True))))
    yield q('return/source_progress_resources',A(ctx,neg(A(*(eq(VV.core(c)[f],VV.core(c,True)[f]) for f in VV.core(c) if f!='tag'),
          eq(W.f('allow',c),W.f('allow',c,True)),eq(W.f('skip',c),W.f('skip',c,True)),eq(W.f('slot',c),W.f('slot',c,True))))))
    yield q('return/no_overlay_mutation',A(PRE,t,neg(P.frames(set(P.STATE)-{'lo_lease','lo_phase','lo_index'}))))
    # Exact common source extension, including old arbiter and all overlay
    # fields. This also applies to the receipt retirement macro.
    src=A(O35.phase(0),P.source_arbiter(),O35.assign(O35.next_source(True)))
    yield q('base/physical_capacity',A(PRE,src,P.private_capacity(a,c),P.old_tag_protected(c,C.slot(a)),neg(P.private_capacity(a,c,True))))
    yield q('base/snapshot_tag',A(PRE,src,invcap(a,c),neg(invcap(a,c,True))))
    yield q('base/latest_bridge',A(PRE,src,latest(a),neg(latest(a,True))))
    yield q('base/overlay_frame',A(PRE,src,neg(P.frames(set(P.STATE)-{'lo_phase'}))))
    for label,t in O35.MP.catalogue():
        if label.startswith('base/source/store_publish'):
            yield q('publication/current_ticket_eligibility/'+label,A(PRE,O35.base(label,t),W.cpuinv('u'),neg(A(W.b(),eq(W.op(),'2'),W.selectable(W.f('slot'))))))
    yield q('base/no_lease_totality_guard',A(PRE,src,neg(O35.has_lease()),O35.has_lease(True)))
    # In the no-lease cut all arbiter conjuncts follow from source capacity;
    # pointwise finite-domain obligation, not existential source totality.
    yield q('base/arbiter_empty',A(PRE,neg(O35.has_lease()),O35.assign(O35.next_source(True)),
        M.forall('on_ec',valid('on_ec'),C.inv('on_ec',True)),neg(P.source_arbiter())))
    for label,_ in O35.MP.catalogue():
        # Under empty leases the conservative access guard is vacuous.
        yield q('base/empty_access/'+label,A(PRE,neg(O35.has_lease()),lease_domain(),neg(P.observable_guard(label))))

def totality_goals():
    a='ell';c='c';k='lo_obs_slot'
    # Each deterministic local guard has a constructive successor:
    # substitute the actual assignments, in dependency order.
    for n in O35.LOCAL+['credit_new','credit_existing']:
        t=O35.credit(n=='credit_new') if n.startswith('credit') else O35.local(n)
        guard=O35.credit_parts(n=='credit_new')[0] if n.startswith('credit') else O35.local_parts(n)[0]
        keys={k+'_n' for k in O35.BASE|O35.STATE}|set(P.P.EVENT)|set(P.P.U.EVENT)|set(P.EVENT)|set(O35.EVENT)
        assignments={}
        for x in VT.flat(VT.parse(t)):
            if isinstance(x,list) and len(x)==3 and x[0]=='=' and isinstance(x[1],str) and x[1] in keys:
                assert x[1] not in assignments,(n,x[1])
                assignments[x[1]]=VT.fmt(x[2])
        assert set(assignments)==keys,(n,keys-set(assignments))
        resolved={}
        while assignments:
            available=sorted(k for k,v in assignments.items() if not(VT.free(VT.parse(v))&set(assignments)))
            assert available
            for k in available:resolved[k]=VT.inst(assignments.pop(k),resolved)
        yield q('totality/constructive/'+n,A(PRE,guard,neg(VT.inst(t,resolved))))
    ctx=A(PRE,P.line_inv('x'),P.pool('u'),M.forall('on_pj',Q.slot('on_pj'),P.permission_only('on_pj','u')))
    gs=[B.repl(P.q(Q.parts(n)[0]),{'s':P.rev('x','u'),'newop':P.tb('op',P.rev('x','u'),'u')})
        for n in M.MANAGED+['issue','cpu_idle'] if n!='complete_write']
    yield q('totality/cpu',A(ctx,neg(O(*gs))))
    yield q('totality/net',A(PRE,neg(O(*(P.q(Q.parts(n)[0]) for n in M.NET+['net_idle'])))))
    anydir=M.exists('on_du',valid('on_du'),B.repl(O(*(P.q(Q.parts(n)[0]) for n in M.DIR)),{'u':'on_du'}))
    yield q('totality/directory',A(PRE,neg(O(anydir,P.q(Q.parts('dir_idle')[0])))))
    # A quiet line with no reverse bindings has an idle command mask.
    yield q('totality/return_ready_pointwise',A(PRE,P.lease('x'),eq(P.project('x')['tx'],NONE),P.line_inv('x'),
         P.pool('c'),eq(P.rev('x','c'),NONE),neg(A(neg(sel(P.project('x')['busy'],'c')),eq(sel(P.project('x')['op'],'c'),'0')))))
    # Residual directory acknowledgment after all command slots finish.
    nobusy=M.forall('on_qc',valid('on_qc'),neg(sel(P.project('x')['busy'],'on_qc')))
    yield q('totality/residual_gack',A(PRE,P.line_inv('x'),nobusy,neg(eq(P.project('x')['tx'],NONE)),
         eq('u',P.project('x')['tx']),neg(P.q(Q.parts('accept_gack')[0]))))

def service_goals():
    a='ell';c='c';j='j';k='lo_obs_slot'
    for n in P.NAMES:
        if n=='credit':continue
        t=O35.local(n);ctx=A(PRE,t,P.line_inv('x'),P.pool(c),P.pool('u'),P.private_capacity(a,c),P.private_capacity('x','u'),P.separation(),
           P.permission_only(j,c),M.forall('on_sj',Q.slot('on_sj'),P.permission_only('on_sj','u')),invcap(a,c))
        yield q('service/'+n+'/exact_tbe',A(PRE,t,neg(P.q(Q.rule(n)))))
        yield q('service/'+n+'/line_induction',A(ctx,neg(P.line_inv('x',True))))
        yield q('service/'+n+'/pool',A(ctx,neg(P.pool(c,True))))
        yield q('service/'+n+'/physical_capacity',A(ctx,neg(P.private_capacity(a,c,True))))
        yield q('service/'+n+'/snapshot_tag',A(ctx,neg(invcap(a,c,True))))
        yield q('service/'+n+'/latest',A(ctx,latest(a),neg(latest(a,True))))
        yield q('service/'+n+'/wt',A(ctx,'l1_wt',imp(P.lease(a),eq(P.project(a)['mem'],W.latest(a))),latest(a),
            neg(imp(P.lease(a,True),eq(P.project(a,True)['mem'],W.latest(a,True))))))
        yield q('service/'+n+'/off_line',A(ctx,neg(eq(a,'x')),neg(A(*(eq(v,P.project(a,True)[f]) for f,v in P.project(a).items())))))
        yield q('service/'+n+'/base_frame',A(PRE,t,neg(P.frames(P.BASE))))
        yield q('service/'+n+'/permission_only',A(ctx,neg(P.permission_only(j,c,True))))
        own=A(eq('u',c),eq('s',j)) if n.startswith('complete_') else 'false'
        yield q('service/'+n+'/identity',A(ctx,P.occupied(j,c),neg(own),neg(A(P.occupied(j,c,True),
            *(eq(P.tb(f,j,c),P.tb(f,j,c,True)) for f in ('epoch','op','line')),
            *(eq(P.origin(f,j,c),P.origin(f,j,c,True)) for f in ('kind','id'))))))
        if Q.actor(n)==2:
            # The actual service cursor cannot visit a credited command
            # without issuing it. Compare slot and immutable epoch.
            r=P.rev('x','u');issued=A(eq(P.tb('state',r,'u',True),'2'),eq(P.tb('epoch',r,'u',True),P.tb('epoch',r,'u')))
            yield q('service/'+n+'/mandatory_issue',A(ctx,Q.slot(r),eq(P.tb('state',r,'u'),'1'),neg(issued if n=='issue' else 'false')))
        if n.startswith('complete_'):
            yield q('service/'+n+'/release',A(ctx,own,neg(A(eq(P.tb('state',j,c,True),'0'),eq(P.rev('x',c,True),NONE),'lo_done'))))
            yield q('service/'+n+'/exact_event',A(ctx,neg(A(eq('lo_event_id',P.origin('id')),eq('lo_event_epoch',P.tb('epoch','s','u')),
                 eq('lo_event_kind',P.origin('kind')),eq('lo_stale',neg(P.origin_live()))))))
    # Source/credit cycles never change a matching active TBE line's
    # controller; returns require no reverse binding. No credit between
    # service actors can consume a selected credited request.
    t=O35.local('return')
    yield q('service/return_guard',A(PRE,t,P.pool('c'),P.occupied('j','c'),eq(P.tb('line','j','c'),'x')))
    for n in ('skip_source','skip_admit','skip_unleased','skip_return'):
        yield q('service/'+n+'/overlay_frame',A(PRE,O35.local(n),neg(P.frames(set(P.STATE)-{'lo_phase','lo_index','lo_slot','lo_core'}))))

def receipt_goals():
    a='ell';c='c';j='rh_slot';d='rh_h';x=S.addr();v=O35.rc('value')
    cap=A(PRE,'(> rh_h 0)',f'(<= 0 {j})',f'(< {j} {d})')
    t=O35.local('complete_read')
    hit=A(eq(c,'lo_event_core'),eq(j,'(mod lo_event_id rh_h)'),eq('lo_event_kind','1'),neg('lo_stale'))
    yield q('receipt/capture',A(cap,t,hit,P.line_inv('x'),P.pool('u'),P.permission_only('s','u'),R.inv('u'),latest('x'),W.meminv('x'),neg(receiptinv(n=True))))
    yield q('receipt/other_cell_frame',A(cap,t,neg(hit),neg(A(*(eq(O35.rc(k,c,j),O35.rc(k,c,j,True)) for k in LC.RF)))))
    # A receipt's history and identity are independent effects. Reuse
    # projection algorithm on the new actual catalogue; verify every
    # new effect, not all cross-products.
    for kind,fields in [('identity',LC.ROB),('history',LC.HIST)]:
        groups=defaultdict(list)
        for name,t in O35.catalogue():
            for e in sorted(LC.exact(t,fields)):groups[e].append(name)
        for i,(e,ls) in enumerate(sorted(groups.items())):
            if kind=='identity':
                yield q(f'receipt/identity/{i}/frontier',A(PRE,R.inv(c),*e,neg(f'(>= {R.r("next",c,True)} {R.r("next",c)})')))
            else:
                rv='rh_v'
                # The single-line return assignment is conditional on its
                # actual lease guard (unlike the old lambda join).
                guard=P.lease('x') if ls==['online/return'] else 'true'
                if guard!='true':assert guard in OLD.mandatory(VT.parse(O35.local('return')))
                ctx=A(PRE,latest(a),guard,*e)
                yield q(f'receipt/history/{i}/monotone',A(ctx,neg(f'(>= {W.latest(a,True)} {W.latest(a)})')))
                yield q(f'receipt/history/{i}/prefix',A(ctx,f'(<= 0 {rv})',f'(<= {rv} {W.latest(a)})',neg(eq(W.value(a,rv,True),W.value(a,rv)))))
    t=O35.receipt_source()
    inv=A(PRE,t,F.project(V.LINE['coherence'](x)),W.meminv(x),receiptinv('u',f'(mod {R.at("id","0")} rh_h)'),
        *(f('u') for f in V.CORE.values()),*(f(c) for f in V.CORE.values()),V.clock_inv())
    yield q('receipt/consumer_value',A(inv,neg(eq(v,sel('w_ref',x)))))
    for key,f in V.CORE.items():yield q('receipt/consumer_core/'+key,A(inv,neg(f(c,True))))
    yield q('receipt/consumer_clock',A(inv,neg(V.clock_inv(True))))
    # Source progress bridge for the actual shortcut: old CPU actor clock,
    # rank-silent coherence, one head event, store-ticket frame, and the
    # same bounded optional issue credit expenditure.
    yield q('receipt/progress_line_actor',A(inv,F.project(V.LINE['coherence'](a)),neg(VV.absrel('cpu_other_or_idle',a))))
    yield q('receipt/progress_remote_core',A(inv,neg(eq(c,'u')),neg(A(*(eq(VV.core(c)[k],VV.core(c,True)[k]) for k in VV.core(c))))))
    yield q('receipt/progress_store_credit',A(inv,f'(> {W.f("len")} 0)',neg(A(W.f('allow'),neg(W.f('allow',n=True))))))
    yield q('receipt/progress_ticket_frame',A(inv,neg(A(eq('i_tags_n','i_tags'),eq('w_skip_n','w_skip'),eq('w_addr_n','w_addr'),eq('w_data_n','w_data')))))
    yield q('receipt/progress_source_line_frame',A(inv,neg(A(*(eq(v,VV.proj(a,True)[k]) for k,v in VV.proj(a).items())))))
    yield q('receipt/transport_no_new_due',A(inv,O35.U.kind('nt_ot'),O35.U.produced('nt_ot',a,c)))
    yield q('receipt/cas_operand',A(inv,MEM.cas_operands(c),neg(MEM.cas_operands(c,True))))
    yield q('receipt/consumer_retire',A(inv,neg(A(eq(S.s('retired',n=True),f'(+ {S.s("retired")} 1)'),eq(S.s('traps',n=True),S.s('traps'))))))
    goals,ev=REF.step('load_memory')
    for n,g in goals.items():yield q('receipt/reference/'+n,A(inv,neg(MEM.adapt(g))))
    yield q('receipt/reference_result',A(inv,neg(eq(v,MEM.adapt(ev['result'])))))
    yield q('receipt/consumer_no_publish',A(inv,neg(A(eq('w_payload_n','w_payload'),eq('w_ref_n','w_ref'),eq('w_len_n','w_len')))))
    yield q('receipt/consumer_disabled',A('(= rh_h 0)',t))
    yield q('receipt/transport_control',A(PRE,O35.U.static(),O35.U.assignments(O35.U.fresh(True)),neg(O35.U.control_inv(True))))
    yield q('receipt/transport_endpoint',A(inv,O35.U.kind('nt_ot'),neg(O35.U.endpoint_inv('nt_ot',a,c,True))))
    yield q('receipt/window_control',A(PRE,'(>= J 1)',O35.U.assignments(O35.U.fresh(True)),O35.MP.assign(O35.MP.phase_start()),neg(O35.MP.control_inv(True))))
    yield q('receipt/window_pool',A(inv,O35.MP.slot('mp_obs_slot'),O35.MP.active_inv('mp_obs_slot',c),neg(O35.MP.active_inv('mp_obs_slot',c,True))))
    yield q('receipt/window_reverse',A(inv,O35.MP.reverse_inv(a,c),neg(O35.MP.reverse_inv(a,c,True))))
    yield q('receipt/identity_guard',A(PRE,t,neg(eq(O35.rc('id'),R.at('id','0')))))
    yield q('receipt/version_guard',A(PRE,t,neg(eq(O35.rc('ver'),sel(sel('g_val',x),'u')))))
    yield q('receipt/history_preservation',A(cap,receiptinv(),A(*(eq(O35.rc(f,c,j),O35.rc(f,c,j,True)) for f in LC.RF)),
        f'(>= {R.r("next",c,True)} {R.r("next",c)})',
        f'(>= {W.latest(O35.rc("addr",c,j),True)} {W.latest(O35.rc("addr",c,j))})',
        eq(W.value(O35.rc('addr',c,j),O35.rc('ver',c,j),True),W.value(O35.rc('addr',c,j),O35.rc('ver',c,j))),neg(receiptinv(n=True))))

def progress_arithmetic_goals():
    # Between two source ticks, each credit sets a fresh (core,line)
    # boolean and no step clears one. Count the finite domain by cardinality.
    # With m charged credits and gaps of at most gap-1 credit-free cycles,
    # a no-source interval has at most m+(m+1)*(gap-1) complete cycles.
    p=A('(>= on_budget 0)','(>= on_m 0)','(<= on_m on_budget)','(>= on_gap 1)',
         '(>= on_cycles 0)','(<= on_cycles (+ on_m (* (+ on_m 1) (- on_gap 1))))')
    yield q('bound/finite_admission_envelope',A(p,'(>= on_cycles (* (+ on_budget 1) on_gap))'))
    yield q('bound/phase_stretch',A('(>= on_cycles 0)','(>= on_gap 1)','(<= on_cycles (- on_gap 1))',
        '(>= (+ 3 (* 4 on_cycles) 1) (+ (* 4 on_gap) 4))'))
    # Nonvacuous local mutant: permit recharge at an already charged
    # core/line. This removes precisely the premise used by the envelope.
    g,p=O35.credit_parts(False);atom=neg(O35.used('u','x'))
    tree=VT.parse(g)
    def remove(t):
        if VT.fmt(t)==atom:return 'true'
        if isinstance(t,list) and t[0]=='and':return ['and',*(remove(k) for k in t[1:])]
        return t
    mutant=VT.fmt(remove(tree));assert mutant!=g
    # Keep local guard simple with typed concrete domain, actual ROB
    # store guard and existing empty slot; satisfiability is not a trace.
    base=A(PRE,mutant,O35.used('u','x'),eq('N','1'),eq('L','1'),eq('C','1'),eq('T','1'),
         eq('u','0'),eq('c','0'),eq('x','0'),eq('ell','0'),eq('j','0'),eq('s','0'),
         'ab_buffer',eq('ab_entry','0'),eq('newop','3'),eq(W.f('len'),'1'),eq(W.at('addr','0'),'0'))
    yield q('mutant/recharge_without_foreground',base,'sat')
    atom=eq(O35.rc('id'),R.at('id','0'))
    mg=VT.fmt(remove(VT.parse(O35.receipt_guard())))
    assert mg!=O35.receipt_guard()
    local=A(PRE,mg,eq('N','1'),eq('L','1'),eq('C','1'),eq('R','1'),eq('P','1'),eq('G','1'),eq('T','1'),
      eq('rh_h','1'),eq('u','0'),eq('c','0'),eq('x','0'),eq('ell','0'),eq('j','0'),
      eq(S.pc(),'0'),eq(S.op(),'1'),eq(S.addr(),'0'),eq(R.r('len'),'1'),eq(R.r('next'),'3'),eq(R.at('id','0'),'2'),
      eq(O35.rc('id'),'1'),eq(O35.rc('addr'),'0'),eq(W.f('len'),'0'))
    yield q('mutant/stale_receipt_identity',local,'sat')

    # Pool release bug: omit the reverse-map update while retaining the
    # actual completion state update. Arbitrary local witness suffices.
    n='complete_read';g,p=O35.local_parts(n);p['lo_tb_reverse']='lo_tb_reverse'
    bad=A(PRE,g,O35.rel(p),O35.no_old_events(n),O35.events(),eq('N','1'),eq('L','1'),eq('T','1'),
         eq('x','0'),eq('ell','0'),eq('u','0'),eq('c','0'),eq('s','0'),eq('j','0'),
         P.pool('u'),neg(P.pool('u',True)),
         eq('lo_tb_state',M.const(W.AA,M.const(W.AI,'2'))),
         eq('lo_tb_reverse',M.const(W.AA,M.const(W.AI,'0'))),
         eq('lo_tb_line',M.const(W.AA,M.const(W.AI,'0'))),
         eq('lo_tb_op',M.const(W.AA,M.const(W.AI,'1'))),
         eq('lo_tb_epoch',M.const(W.AA,M.const(W.AI,'0'))),
         eq('lo_t_busy',M.const(P.STATE['lo_t_busy'],M.const(W.AB,'true'))),
         eq('lo_t_op',M.const(W.AA,M.const(W.AI,'1'))),
         eq('lo_t_mode',M.const(W.AA,M.const(W.AI,'1'))),
         eq('lo_t_pending',M.const(P.STATE['lo_t_pending'],M.const(W.AB,'false'))),
         eq('lo_lease',M.const(W.AB,'true')),eq('lo_index','2'),eq('newop','1'))
    yield q('mutant/reverse_release_leak',bad,'sat')

def structural():
    cat=dict(O35.catalogue());base=dict(O35.MP.catalogue())
    assert len(cat)==130 and len(base)==97
    assert all(cat['base/'+k]==O35.base(k,v) for k,v in base.items())
    assert 'online/complete_write' not in cat
    assert O35.transition()==O(*cat.values())
    return list(cat)
def goals():
    structural()
    yield from control_goals();yield from credit_goals();yield from return_and_base_goals();yield from totality_goals();yield from service_goals();yield from receipt_goals();yield from progress_arithmetic_goals()
def run(out,jobs,timeout):
    out.mkdir(parents=True,exist_ok=True)
    tasks=[(n,g,e,d,str(out),timeout) for n,d,g,e in goals()]
    print('checks',len(tasks),flush=True)
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
        rows=[]
        for r in pool.map(V.run_one,tasks):
            rows.append(r)
            if not r['passed']:print('FAILED',r['name'],r['status'],flush=True)
    s={'passed':all(r['passed'] for r in rows),'checks':len(rows),'results':rows,'catalogue':structural()}
    (out/'summary.json').write_text(json.dumps(s,indent=2)+'\n')
    print(s['passed'],Counter(r['status'] for r in rows),flush=True)
    return s
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--output-dir',type=Path,required=True);ap.add_argument('--jobs',type=int,default=8);ap.add_argument('--timeout-ms',type=int,default=10000);a=ap.parse_args()
    raise SystemExit(0 if run(a.output_dir,a.jobs,a.timeout_ms)['passed'] else 1)
