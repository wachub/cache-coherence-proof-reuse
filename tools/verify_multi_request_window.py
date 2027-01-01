"""Source-linked pointwise and temporal-interface obligations for C32."""
import argparse,concurrent.futures,json,hashlib
from collections import defaultdict,Counter
from pathlib import Path
import multi_request_window as P
import verify_integrated_totality as T
from verify_integrated_induction import A,O,neg,eq,imp,sel,run_one
from parameterized_progress import ite,valid,NONE
import configurable_transport_gate as C31
import verify_configurable_transport as V31
HERE=Path(__file__).resolve().parent
C31_SHA='b49d1e4c4e3d9547bacda08edf29c08506fe8185627ef7a8aa128768bc63ea88'

def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def binding(evidence):
    V31.binding(evidence)
    p=evidence/'configurable-transport/configurable-transport-coverage.json'
    assert sha(p)==C31_SHA
    m=json.loads(p.read_text());assert m['passed'] and m['total_queries']==377 and not m['uncovered']
    for k,h in m['proof_sha256'].items():assert sha(HERE/k)==h
    return sha(p)
def actual_assignments(t,keys):
    atoms=[T.fmt(q) for q in T.flat(T.parse(t)) if isinstance(q,list) and len(q)==3 and q[0]=='=' and isinstance(q[1],str) and q[1] in keys]
    assert len(atoms)==len(keys)
    return tuple(sorted(atoms))
def structural():
    cat=dict(P.catalogue());base=dict(P.U.catalogue());assert len(base)==92 and len(cat)==97
    for n,t in base.items():
        assert cat['base/'+n]==A(P.ready(),t,P.assign(P.phase_start()),P.events(label=n))
        extra=set(P.STATE)|{k+'_n' for k in P.STATE}|set(P.EVENT)|set(P.STATIC)|set(P.INPUT)
        assert not T.free(T.parse(t))&extra
    for n,g,p,e in P.specs():
        assert cat['window/'+n]==A(neg(P.ready()),g,P.freeze(),P.assign(p),P.U.events(),P.events(e))
        assert set(p)<=set(P.STATE) and 'mp_fore_epoch' not in p
    assert P.transition()==O(*cat.values())
    return list(cat)
def history_groups():
    d=defaultdict(list)
    for n,t in P.U.catalogue():d[actual_assignments(t,{'g_latest_n','w_payload_n'})].append(n)
    return dict(d)

def goals():
    D=P.decls();c,j,a,k='mp_obs_core','mp_obs_slot','mp_obs_line','mp_obs_other'
    ac,aj='mp_core','mp_slot';aa=P.tb('line')
    sd=P.small_static();obs=A(valid(c),P.slot(j));ld=A(valid(c),P.M.line(a))
    control=P.control_inv();pre=A(sd,control,neg(P.ready()))
    call=lambda n,g,e='unsat':(n,D,g,e)
    ai=lambda j,c,n=False:P.active_inv(j,c,n)
    ri=lambda a,c,n=False:P.reverse_inv(a,c,n)
    current=ai(aj,ac);current_reverse=ri(aa,ac)
    # Initialization is an exact deterministic state extension.
    init=A(*(eq(k+'_n',v) for k,v in P.initial_terms().items()),eq('nt_phase_n','0'))
    for n,x in [('control',P.control_inv(True)),('pool',imp(obs,ai(j,c,True))),
        ('reverse',imp(ld,ri(a,c,True))),('unique_id',imp(valid(c),P.unique_id(j,k,c,True))),
        ('foreground_generation',imp(valid(c),f'(<= 0 {P.field("fore_epoch",c,True)})'))]:
        yield call('initial/'+n,A(sd,init,neg(x)))
    # Combined phase rank: use C31's previously checked decrease and bound
    # as premises, and the exact new phase_start assignment. No fresh proof
    # of C31's 92 cases is assumed or needed. Split phase exclusivity and
    # reserve handoff from polynomial nonnegativity.
    prior=P.U.control_inv();pn=P.U.control_inv(True)
    cm=A(sd,control,prior)
    yield call('composition/combined_rank_range',A(cm,neg(A(f'(<= 0 {P.combined_rank()})',f'(<= {P.combined_rank()} {P.combined_bound()})'))))
    yield call('composition/zero_only_at_joint_ready',A(cm,neg(eq(eq(P.combined_rank(),'0'),A(P.ready(),eq('nt_phase','0'))))))
    # If C31 transports, P2 is READY; an exit to C31 READY transfers the
    # reserved future-scan budget into the exactly initialized scan rank.
    reserve=A(cm,P.ready(),neg(eq('nt_phase','0')),pn,
              f'(< {P.U.rank(True)} {P.U.rank()})',P.assign(P.phase_start()))
    yield call('composition/transport_to_window_handoff',A(reserve,neg(f'(< {P.combined_rank(True)} {P.combined_rank()})')))
    # P2 microsteps frame the entire C31 state, hence C31 rank, and the
    # proven one-step scan rank decreases by one. The two phases never stack.
    yield call('composition/window_decreases',A(cm,neg(P.ready()),P.control_shape(True),
        eq('nt_phase_n','nt_phase'),eq(P.U.rank(True),P.U.rank()),eq(P.rank(True),f'(- {P.rank()} 1)'),
        neg(eq(P.combined_rank(True),f'(- {P.combined_rank()} 1)'))))
    # C31 source tick construction; no queue or register guard is added.
    b=A(sd,control,P.ready(),A(P.assign(P.phase_start())),O(eq('nt_phase_n','0'),eq('nt_phase_n','1'),eq('nt_phase_n','2')))
    yield call('base/start_control',A(b,neg(P.control_inv(True))))
    yield call('base/foreground_generation',A(b,valid(c),f'(<= 0 {P.field("fore_epoch",c)})',
       neg(A(f'(<= 0 {P.field("fore_epoch",c,True)})',
          eq(P.field('fore_epoch',c,True),ite(A(neg(P.W.b(c)),P.W.b(c,True)),f'(+ {P.field("fore_epoch",c)} 1)',P.field('fore_epoch',c)))))))
    yield call('base/one_slot_exact',A(b,eq('J','1'),neg(P.ready(True))))
    def scanned(c,j,n=False):
        return O(P.ready(n),f'(< {c} {P.s("mp_core",n)})',
                 A(eq(c,P.s("mp_core",n)),f'(< {j} {P.s("mp_slot",n)})'))
    yield call('base/scan_starts_unvisited',A(b,obs,neg(P.ready(True)),scanned(c,j,True)))
    # All actual C31 cases are classified by exact version/payload assignment,
    # not representative labels. All non-history TBE fields frame on base ticks.
    for i,(pair,labels) in enumerate(history_groups().items()):
        assert labels
        l='mp_obs_line';v='mp_obs_id'
        yield call(f'history/group{i}/latest_monotone',A(sd,P.M.line(l),*pair,f'(< {P.W.latest(l,True)} {P.W.latest(l)})'))
        yield call(f'history/group{i}/old_value_immutable',A(sd,P.M.line(l),f'(<= 0 {v})',f'(<= {v} {P.W.latest(l)})',*pair,
            neg(eq(P.W.value(l,v,True),P.W.value(l,v)))))
        # Frame of TBE endpoint tags/reverse plus historical-data lemma at
        # the exact observed stored address/version implies the new invariant.
        l=P.tb('line',j,c);v=P.tb('rx_v',j,c)
        facts=imp(O(eq(P.tb('state',j,c),'2'),eq(P.tb('state',j,c),'3'),P.tb('result',j,c)),
                A(f'(<= {P.W.latest(l)} {P.W.latest(l,True)})',eq(P.W.value(l,v),P.W.value(l,v,True))))
        yield call(f'history/group{i}/pool',A(b,obs,ai(j,c),facts,neg(ai(j,c,True))))
    for n,x in [('reverse',imp(ld,ri(a,c,True))),('unique_id',imp(valid(c),P.unique_id(j,k,c,True)))]:
        preprop=ri(a,c) if n=='reverse' else P.unique_id(j,k,c)
        yield call('base/'+n,A(b,preprop,neg(x)))
    # Authority is taken from actual finite shared RAM, private owner or
    # outstanding writeback, not sampled from the architectural w_ref oracle.
    l='mp_obs_line'
    authority_ctx=A(sd,P.M.line(l),P.F.project(P.M.at(P.F.B.invariant(),l)),P.F.ram_inv(l),P.W.meminv(l))
    yield call('authority/total',A(authority_ctx,neg(P.authority(l))))
    yield call('authority/current_version',A(authority_ctx,neg(eq(P.sample_v(l),P.W.latest(l)))))
    yield call('authority/actual_payload',A(authority_ctx,neg(eq(P.sample_data(l),P.W.value(l,P.W.latest(l))))))
    yield call('authority/nonnegative',A(authority_ctx,f'(< {P.sample_v(l)} 0)'))
    # Admission uses the actual dependency/address/miss guard in the ROB.
    # Instantiate the existing arbitrary-entry ROB invariant at mp_entry.
    ad=P.admission()
    yield call('admit/interface_line',A(sd,ad,neg(P.M.line(P.address()))))
    yield call('admit/interface_live',A(sd,ad,neg(P.R.live('mp_entry',ac))))
    yield call('admit/interface_identity',A(sd,ad,P.R.inv(ac),f'(< {P.request_id()} 0)'))
    yield call('admit/interface_no_buffer_alias',A(sd,ad,neg(P.W.no_match(P.address(),ac))))
    yield call('admit/interface_is_l1_miss',A(sd,ad,neg(eq(sel(sel('g_mode',P.address()),ac),'0'))))
    # Exact view erasure and binding of the returned value to the actual
    # dynamic producer. The view never modifies frozen ROB state.
    plain=P.rob_view(P.R.spec_miss_guard(),False)
    yield call('dependency/no_candidate_exact_guard',A(sd,neg(P.dependency()),neg(eq(P.rob_miss_guard(),plain))))
    yield call('dependency/no_candidate_exact_address',A(sd,neg(P.dependency()),neg(eq(P.address(),P.rob_view(P.R.address('exec_j'),False)))))
    yield call('dependency/producer_identity',A(sd,ad,P.dependency(),neg(eq(P.tb('id','mp_dep_slot',ac),P.R.at('id','mp_prod_a',ac)))))
    yield call('dependency/returned_payload_used',A(sd,ad,P.dependency(),
        neg(eq(P.address(),f'(+ {P.tb("rx_data","mp_dep_slot",ac)} {P.R.dec("imm","mp_entry",ac)})'))))
    # A nonvacuous dependency-enabled demand: load #1 reads register 1
    # written by load #0. Old ROB operand is unready, but slot 1 has its
    # tagged result. The speculative address is 2 = returned 1 + imm 1.
    dctx=A(sd,eq('N','1'),eq('L','3'),eq('J','3'),eq('R','3'),eq('P','3'),eq('G','2'),
       eq(ac,'0'),eq(aj,'2'),eq('mp_dep_slot','1'),eq('mp_entry','1'),eq('mp_prod_a','0'),
       eq(P.R.r('len','0'),'2'),eq(P.R.at('pc','0','0'),'0'),eq(P.R.at('pc','1','0'),'1'),
       eq(P.R.at('id','0','0'),'0'),eq(P.R.at('id','1','0'),'1'),eq(P.R.op('0','0'),'1'),eq(P.R.op('1','0'),'1'),
       eq(P.R.dec('rd','0','0'),'1'),eq(P.R.dec('ra','1','0'),'1'),eq(P.R.dec('imm','1','0'),'1'),
       neg(P.R.at('done','0','0')),neg(P.R.at('done','1','0')),eq(P.W.f('len','0'),'0'),
       eq(sel(sel('g_mode','2'),'0'),'0'),eq(P.tb('state','1','0'),'0'),eq(P.tb('state','2','0'),'0'),
       P.tb('result','1','0'),eq(P.tb('id','1','0'),'0'),eq(P.tb('line','1','0'),'0'),eq(P.tb('epoch','1','0'),'1'),
       P.response_match('1','0'),eq(P.tb('rx_data','1','0'),'1'),eq(P.reverse('2','0'),NONE))
    yield call('control/dependent_probe_enabled',A(dctx,ad,P.dependency(),neg(plain),eq(P.address(),'2')),'sat')
    # Every ACTIVE slot has a forced service guard, even if every other slot
    # is occupied. Optional admission can always skip a free slot.
    gs=O(*(g for _,g,_,_ in P.specs()))
    yield call('window/totality',A(pre,current,imp(eq(P.tb('state'),'1'),P.authority(aa)),neg(gs)))
    yield call('window/slot_zero_reserved',A(pre,eq(aj,'0')))
    # Nonlinear rank signs are split from the array obligations as in C31.
    yield call('rank/nonnegative_product',A(sd,P.control_shape(True),neg(P.ready(True)),f'(< (* (- N 1 mp_core_n) (- J 1)) 0)'))
    yield call('rank/lower',A(sd,P.control_shape(True),imp(neg(P.ready(True)),f'(>= (* (- N 1 mp_core_n) (- J 1)) 0)'),
        neg(A(f'(<= 0 {P.rank(True)})',imp(neg(P.ready(True)),f'(> {P.rank(True)} 0)')))))
    flds=['g_latest','w_payload','g_owner','g_mode','g_val','g_wb','g_wbv','sc_ram_v','sc_ram_d','r_id','r_len','nt_phase']
    frame=A(*(eq(x+'_n',x) for x in flds))
    for name,g,patch,event in P.specs():
        rel=A(pre,g,frame,P.assign(patch),P.events(event),current,imp(P.M.line(aa),current_reverse))
        if name=='admit': rel=A(rel,P.M.line(P.address()),f'(<= 0 {P.request_id()})')
        if name=='sample':rel=A(rel,eq(P.sample_v(aa),P.W.latest(aa)),f'(<= 0 {P.sample_v(aa)})',eq(P.sample_data(aa),P.W.value(aa,P.W.latest(aa))))
        yield call(name+'/shape',A(rel,neg(P.control_shape(True))))
        yield call(name+'/rank',A(rel,neg(eq(P.rank(True),f'(- {P.rank()} 1)'))))
        yield call(name+'/exact_visit',A(rel,obs,neg(eq(scanned(c,j,True),O(scanned(c,j),A(eq(c,ac),eq(j,aj)))))))
        yield call(name+'/upper',A(rel,eq(P.rank(True),f'(- {P.rank()} 1)'),f'(> {P.rank(True)} {P.bound()})'))
        yield call(name+'/pool',A(rel,obs,ai(j,c),neg(ai(j,c,True))))
        yield call(name+'/reverse',A(rel,ld,ri(a,c),neg(ri(a,c,True))))
        yield call(name+'/unique_id',A(rel,valid(c),P.slot(j),P.slot(k),P.unique_id(j,k,c),neg(P.unique_id(j,k,c,True))))
        unchanged=O(neg(eq(c,ac)),neg(eq(j,aj)))
        yield call(name+'/other_slot_frame',A(rel,obs,unchanged,neg(A(*(eq(P.tb(k,j,c,True),P.tb(k,j,c)) for k in ('state','line','id','epoch','rx_epoch','rx_id','rx_line','rx_v','rx_data','slow','result'))))))
        yield call(name+'/identity_persistent',A(rel,obs,P.occupied(j,c),neg(A(*(eq(P.tb(k,j,c,True),P.tb(k,j,c)) for k in ('line','id','epoch'))))))
        yield call(name+'/no_base_events',A(rel,'mp_base_tick'))
        if name=='admit':
            yield call(name+'/new_epoch',A(rel,neg(A(eq(P.tb('epoch',n=True),f'(+ {P.tb("epoch")} 1)'),eq(P.tb('state',n=True),'1'),'mp_admit'))))
        if name=='sample':
            yield call(name+'/sample_stage',A(rel,neg(A(O(eq(P.tb('state',n=True),'2'),eq(P.tb('state',n=True),'3')),P.response_match(n=True),'mp_sample'))))
        if name=='delay':
            yield call(name+'/delay_stage',A(rel,neg(eq(P.tb('state',n=True),'3'))))
        if name=='reply':
            yield call(name+'/release',A(rel,neg(A(eq(P.tb('state',n=True),'0'),eq(P.reverse(aa,n=True),NONE),'mp_complete'))))
            yield call(name+'/stale_discard',A(rel,neg(P.id_live(ac,P.tb('rx_id'))),neg(A('mp_discard',neg(P.tb('result',n=True))))))
            yield call(name+'/matched_data',A(rel,neg(A(eq('mp_event_epoch',P.tb('epoch')),eq('mp_event_id',P.tb('id')),
                 eq('mp_event_line',aa),eq('mp_event_version',P.tb('rx_v')),eq('mp_event_data',P.tb('rx_data'))))))
    # Explicit actual response guard forbids out-of-generation replies.
    g,p,e={n:(g,p,e) for n,g,p,e in P.specs()}['reply']
    yield call('reply/reject_stale_epoch',A(sd,g,neg(eq(P.tb('epoch'),P.tb('rx_epoch')))))
    # Commit-time speculative mux cannot alter the authoritative result, even
    # for a wrong-address, wrong-generation or stale data candidate.
    for label in ('source/load_complete','source/forward_load'):
        yield call('validate/'+label,A(sd,P.events(label=label),neg(eq('mp_commit_value',P.W.f('result',n=True)))))
        yield call('validate/'+label+'/stale_id',A(sd,P.events(label=label),neg(eq(P.tb('id','mp_check_slot','u'),P.R.at('id','0','u'))),'mp_validate'))
    # Negative controls are actual weakened component guards/assignments in
    # a concrete legal window context: late generation accepted, lost credit.
    small=A(sd,eq('N','1'),eq('L','2'),eq('J','3'),eq(ac,'0'),eq(aj,'1'),eq('mp_phase','1'),eq('nt_phase','0'),
            eq(P.tb('state'),'3'),eq(aa,'0'),eq(P.tb('id'),'0'),eq(P.tb('epoch'),'2'),eq(P.reverse('0'),'1'))
    yield call('mutant/stale_response_without_generation_check',A(small,eq(P.tb('rx_epoch'),'1'),
        eq(P.tb('rx_id'),P.tb('id')),eq(P.tb('rx_line'),aa),P.assign(p),'mp_complete',P.events('reply')),'sat')

    # Construct a positive stale ROB identity response; release, not cancellation
    # of the outstanding backend request, is the only way to free the slot.
    stale=A(small,current,P.M.line('0'),eq(P.tb('rx_epoch'),P.tb('epoch')),
            eq(P.tb('rx_id'),P.tb('id')),eq(P.tb('rx_line'),aa),
            eq(P.R.r('len','0'),'1'),eq(P.R.at('id','0','0'),'1'))
    yield call('control/retired_identity_response_discard',A(stale,g,P.assign(p),P.events('reply'),'mp_discard',
        eq(P.tb('state',n=True),'0'),eq(P.reverse(aa,n=True),NONE)),'sat')
    leak={k:v for k,v in p.items() if k!='mp_reverse'}
    yield call('mutant/reverse_reservation_leak',A(small,current,P.assign(leak),neg(ri('0','0',True))),'sat')
    stall=A(sd,eq('N','1'),eq('L','1'),eq('J','2'),eq(ac,'0'),eq(aj,'1'),eq('mp_phase','1'),eq('nt_phase','0'),
        control,eq(P.tb('state'),'0'),P.assign({}),eq('nt_phase_n','nt_phase'))
    yield call('mutant/scan_stall_can_starve_foreground',A(stall,eq(P.rank(True),P.rank())),'sat')

def main():
    p=argparse.ArgumentParser();p.add_argument('--output-dir',type=Path,required=True);p.add_argument('--evidence-dir',type=Path,default=HERE.parent/'proofs/evidence')
    p.add_argument('--jobs',type=int,default=6);p.add_argument('--timeout-ms',type=int,default=8000);p.add_argument('--filter',default='')
    a=p.parse_args();prior=binding(a.evidence_dir);cat=structural();a.output_dir.mkdir(parents=True,exist_ok=True)
    import re
    tasks=[(n,g,e,d,str(a.output_dir),a.timeout_ms) for n,d,g,e in goals() if re.search(a.filter,n)]
    print('source cases',92,'window cases',5,'queries',len(tasks),flush=True)
    with concurrent.futures.ProcessPoolExecutor(max_workers=a.jobs) as pool:
        rs=[]
        for r in pool.map(run_one,tasks):
            rs.append(r)
            if not r['passed']:print(r['name'],r['status'],r['seconds'],flush=True)
    fail=[r['name'] for r in rs if not r['passed']]
    out={'passed':not fail and not a.filter,'queries':len(rs),'status_counts':dict(Counter(r['status'] for r in rs)),
         'uncovered':fail,'catalogue':cat,'history_groups':[{'assignments':k,'cases':v} for k,v in history_groups().items()],
         'preceding_c31_sha256':prior,'results':rs}
    (a.output_dir/'window-symbolic.json').write_text(json.dumps(out,indent=2)+'\n')
    print({k:out[k] for k in ('passed','queries','status_counts','uncovered')},flush=True)
    return bool(fail)
if __name__=='__main__':raise SystemExit(main())
