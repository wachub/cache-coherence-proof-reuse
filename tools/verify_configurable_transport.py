"""Replayable SMT obligations for the exact C31 wrapper, not a new protocol proof.

The coverage invariant is existential (a live FIFO location for each scanned,
unreceived due packet). A pre-witness is arbitrary; the successor witness is
constructed for enqueue, dequeue, skip, and epoch/class changes. Pointwise
instantiation of the universal invariants is sound for all valid N,L.
"""
import argparse, concurrent.futures, hashlib,json,re
from pathlib import Path
import configurable_transport as U
from verify_integrated_induction import run_one,A,O,neg,eq,imp,sel
from parameterized_progress import ite
import verify_integrated_totality as T
import finite_shared_cache_gate as BASE

HERE=Path(__file__).resolve().parent
C30='8debbc5f53683fed3d0561d12a217903f10a4258b6ae505581195225ee1dfbcf'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def binding(evidence):
    BASE.binding(evidence)
    p=evidence/'finite-shared-cache/finite-shared-coverage.json'
    assert sha(p)==C30
    b=json.loads(p.read_text());assert b['passed'] and b['source_cases']==87
    for k,h in b['proof_sha256'].items():assert sha(HERE/k)==h
    return b

def structural():
    # Each case is literally C30 with only a disjoint transport-state extension.
    cat=dict(U.catalogue()); assert len(cat)==87+5
    for label,old in U.F.catalogue():
        parts=U.source_case_components(label)
        assert parts[1]==old
        assert cat['source/'+label]==A(*parts)
        assert not (T.free(T.parse(old)) & (set(U.STATE)|{k+'_n' for k in U.STATE}|set(U.STATIC)|set(U.EVENT)))
    for label,g,p,d in U.specs():
        actual=cat['transport/'+label]
        assert actual==A(eq('nt_mode','1'),g,U.freeze(),U.assignments(p),U.events(d))
        assert set(p)<=set(U.STATE)
        assert set(U.SOURCE)=={k[:-2] for k in T.STATE_NEXT if k not in ('g_mem_n','hv_n')}|set(U.F.STATE)
    assert U.transition()==O(*cat.values())
    return list(cat)

def goals():
    decl=U.declarations(False)+'\n(declare-const nt_ow Int)'
    t,i,j,a,c,w='nt_ot','nt_oi','nt_oj','nt_oa','nt_oc','nt_ow'
    active='nt_kind';static=U.small_static();dom=U.lane_domain(t,a,c)
    cur=U.lane_domain(active,'nt_line','nt_core')
    mode=eq('nt_mode','1')
    q=lambda f:U.slot(f,'0')
    def out(name,g,e='unsat'):return name,decl,g,e
    # Exact fresh assignments (initial and source step) are total. Their
    # postconditions do not use a C30 invariant, only legal dimensions.
    for label,explicit in [('init',False),('source_reset',True)]:
        patch=U.fresh(explicit)
        relation=U.assignments(patch)
        if not explicit:
            # For initialization this is just the new state's fresh values;
            # old physical arrays are unconstrained.
            pass
        for k,prop in [('control',U.control_inv(True)),('length',imp(U.kind(t),U.length_inv(t,True))),
            ('endpoint',imp(dom,U.endpoint_inv(t,a,c,True))),
            ('coverage',imp(dom,neg(U.outstanding(t,a,c,True)))),
            ('packet',U.packet_inv(t,i,True)),('order',U.order_inv(t,i,j,True))]:
            # Endpoint reset source payload is chosen by exact source poststate.
            yield out(label+'/'+k,A(static,relation,neg(prop)))
    yield out('source_reset/exact_production',A(static,U.assignments(U.fresh(True)),mode,dom,
             neg(eq(U.bit('nt_due',t,a,c,True),U.produced(t,a,c)))))
    yield out('abstract/exact_ready',A(static,eq('nt_mode','0'),U.assignments(U.fresh(True)),
             neg(A(eq('nt_phase_n','0'),eq(U.rank(True),'0')))))
    # Nonnegative rank product factors are proved on the exact successor
    # domains, separately from arrays and conditionals.
    yield out('rank/nonnegative_later',A('(>= N 1)','(>= L 1)',U.kind('nt_kind_n'),f'(< (* (- {U.J-1} nt_kind_n) L N) 0)'))
    yield out('rank/nonnegative_remaining',A('(>= N 1)','(>= L 1)',U.M.line('nt_line_n'),'(< (* (- L 1 nt_line_n) N) 0)'))
    # Constructive transport totality; source totality is reused at ready.
    pre=A(static,U.control_inv(),U.length_inv(active),mode)
    yield out('totality/transport',A(pre,neg(eq('nt_phase','0')),neg(O(*(g for _,g,_,_ in U.specs())))))
    yield out('totality/mode',A(static,U.control_inv(),neg(eq('nt_phase','0')),neg(mode)))
    yield out('totality/ready_empty',A(static,U.control_inv(),U.kind(t),U.length_inv(t),eq('nt_phase','0'),neg(eq(U.length(t),'0'))))
    yield out('completion/all_received',A(static,U.control_inv(),eq('nt_phase','0'),dom,U.length_inv(t),
           imp(U.outstanding(t,a,c),U.entry(t,a,c,w)),U.bit('nt_due',t,a,c),neg(U.bit('nt_received',t,a,c))))
    # Source frozen on transport: the exact projection is identity. The
    # reduced formula below is the relevant pointwise frame of the actual case.
    frame=A(*(eq(k+'_n',k) for k in U.SOURCE if k in ('w_payload','g_grv','g_wbv') or k.startswith('g_') and k[2:] in U.KINDS))
    for label,g,patch,delivery in U.specs():
        rel=A(pre,g,frame,U.assignments(patch),U.events(delivery),imp(U.kind('(+ nt_kind 1)'),U.length_inv('(+ nt_kind 1)')))
        # Strict rank decrease includes queue-full and phase switch.
        yield out(label+'/control_shape',A(rel,neg(U.control_shape(True))))
        yield out(label+'/rank',A(rel,neg(f'(< {U.rank(True)} {U.rank()})')))
        # Upper bound follows by rank decrease. Lower bound/positivity follows
        # from the successor shape and nonnegative active occupancy (proved separately).
        yield out(label+'/rank_upper',A(rel,f'(< {U.rank(True)} {U.rank()})',neg(f'(<= {U.rank(True)} {U.bound()})')))
        yield out(label+'/rank_lower',A(static,U.control_shape(True),U.length_inv('nt_kind_n',True),
            f'(>= (* (- {U.J-1} nt_kind_n) L N) 0)', '(>= (* (- L 1 nt_line_n) N) 0)',
            neg(A(f'(<= 0 {U.rank(True)})',imp(neg(eq('nt_phase_n','0')),f'(> {U.rank(True)} 0)')))))
        yield out(label+'/length',A(rel,U.kind(t),U.length_inv(t),neg(U.length_inv(t,True))))
        # The immutable due map and frozen source ensure that any staged lane
        # is a legitimate live source message.
        yield out(label+'/due_frame',A(rel,neg(eq('nt_due_n','nt_due'))))
        yield out(label+'/no_source_event',A(rel,'nt_source_tick'))
        head_a,head_c=q('line'),q('core')
        is_head=A(eq(t,active),eq(a,head_a),eq(c,head_c))
        is_cursor=A(eq(t,active),eq(a,'nt_line'),eq(c,'nt_core'))
        epctx=A(dom,U.endpoint_inv(t,a,c),U.packet_inv(active,'0'))
        yield out(label+'/endpoint',A(rel,epctx,neg(U.endpoint_inv(t,a,c,True))))
        # Post-live entry comes from old same slot, shifted slot, or current lane.
        shifted_i=ite(eq(t,active),f'(+ {i} 1)',i) if delivery else i
        shifted_j=ite(eq(t,active),f'(+ {j} 1)',j) if delivery else j
        # For enqueue, the current lane must not have already arrived; it is
        # logically unscanned, and endpoint_inv(received -> scanned) implies it.
        ctx=A(U.kind(t),U.length_inv(t),U.packet_inv(t,shifted_i),
              U.packet_inv(active,'0'),U.endpoint_inv(active,'nt_line','nt_core'),
              U.order_inv(active,'0',shifted_i))
        yield out(label+'/packet',A(rel,ctx,neg(U.packet_inv(t,i,True))))
        orderctx=A(U.kind(t),U.length_inv(t),U.order_inv(t,shifted_i,shifted_j),
                   U.packet_inv(t,shifted_i),U.packet_inv(t,shifted_j))
        yield out(label+'/order',A(rel,orderctx,neg(U.order_inv(t,i,j,True))))
        # An explicit constructive witness proves coverage without asking SMT
        # to discover existential array indices. If the old witness was the
        # popped head, the packet is now received, so coverage is vacuous.
        successor=w
        if delivery:successor=ite(eq(t,active),f'(- {w} 1)',w)
        if label=='enqueue':successor=ite(is_cursor,U.length(),w)
        covctx=A(dom,U.length_inv(t),imp(U.outstanding(t,a,c),U.entry(t,a,c,w)),
                 U.endpoint_inv(t,a,c),U.packet_inv(active,'0'))
        yield out(label+'/coverage_witness',A(rel,covctx,U.outstanding(t,a,c,True),neg(U.entry(t,a,c,successor,True))))
        if delivery:
            yield out(label+'/delivery',A(rel,U.packet_inv(active,'0'),
                neg(A('nt_delivery',eq('nt_rx_kind',active),eq('nt_rx_line',head_a),eq('nt_rx_core',head_c),
                      eq('nt_rx_version',U.version(active,head_a,head_c)),eq('nt_rx_data',U.data(active,head_a,head_c)),
                      U.bit('nt_received',active,head_a,head_c,True),neg(U.bit('nt_received',active,head_a,head_c))))))
        else:yield out(label+'/no_delivery',A(rel,'nt_delivery'))
    # A real C30 directory start_rqW broadcasts to all other sharers. Use
    # its exact generated assignment, a necessary conjunct of that actual
    # case, including the post-eviction prelude's share map.
    atoms=list(T.flat(T.parse(U.F.actual_case('backend_start_rqW'))))
    assignment=[T.fmt(q) for q in atoms if isinstance(q,list) and q[:2]==['=','g_inv_n']]
    assert len(assignment)==1
    full=U.declarations()
    k=str(U.KINDS.index('inv'))
    observed=A(U.M.line('x'),U.M.line('nt_oa'),eq('nt_oa','x'),U.valid('u'),U.valid('nt_oc'),
               neg(eq('nt_oc','u')),sel(sel('e_mid_share','x'),'nt_oc'),
               neg(U.lane(k,'x','nt_oc')))
    yield 'source/actual_write_broadcast',full,A(observed,assignment[0],neg(U.produced(k,'x','nt_oc'))),'unsat'
    # Nonvacuity and actual FIFO-full guard, symbolic cap with integer data.
    # The standalone transport state is a valid intermediate state of an
    # epoch, not an assertion of source architectural reachability.
    small=A(static,mode,eq('N','3'),eq('L','1'),eq('nt_phase','1'),eq(active,'2'),
            eq('nt_line','0'),eq('nt_core','1'),eq(U.length(),'1'),
            U.bit('nt_due',active,'0','1'),U.control_inv(),U.length_inv(active))
    yield out('mutant/overflow_without_credit_guard',A(small,eq(U.cap(),'1'),frame,
        U.assignments(U.append()),neg(U.length_inv(active,True))),'sat')
    yield out('mutant/dropped_due_packet',A(small,eq(U.cap(),'1'),frame,
        neg(U.bit('nt_received',active,'0','1')),U.assignments(U.advance()),
        U.outstanding(active,'0','1',True),eq(U.slot('core','0',active,True),'0'),
        neg(U.entry(active,'0','1','0',True))),'sat')
    for label,capacity in [('finite_one','1'),('finite_two','2'),('unbounded','0')]:
        target='full_backpressure' if capacity=='1' else 'enqueue'
        g,patch,d={k:(g,p,d) for k,g,p,d in U.specs()}[target]
        yield out('control/'+label,A(small,eq(U.cap(),capacity),g,frame,U.assignments(patch),U.events(d)),'sat')

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--output-dir',type=Path,required=True)
    ap.add_argument('--evidence-dir',type=Path,default=HERE.parent/'proofs/evidence')
    ap.add_argument('--jobs',type=int,default=6);ap.add_argument('--timeout-ms',type=int,default=5000)
    args=ap.parse_args();binding(args.evidence_dir);catalogue=structural()
    out=args.output_dir;out.mkdir(parents=True,exist_ok=True)
    tasks=[(n,g,e,d,str(out),args.timeout_ms) for n,d,g,e in goals()]
    print('source cases',87,'transport cases',5,'queries',len(tasks),flush=True)
    with concurrent.futures.ProcessPoolExecutor(max_workers=args.jobs) as p:
        results=[]
        for r in p.map(run_one,tasks):
            results.append(r)
            if not r['passed']:print(r['name'],r['status'],r['seconds'],flush=True)
    # The exact scripts and outputs are generated for each obligation.
    coverage={'passed':all(r['passed'] for r in results),'queries':len(results),
              'status_counts':{s:sum(r['status']==s for r in results) for s in {r['status'] for r in results}},
              'source_cases':87,'transport_cases':5,'catalogue':catalogue,
              'preceding_evidence_sha256':C30,'proof_sha256':{k:sha(HERE/k) for k in ('configurable_transport.py','verify_configurable_transport.py')},
              'bound_multiplier':'1 in abstract mode; 18*N*L+19 in explicit mode',
              'scope':'C30 stuttering refinement, batch FIFO transport with reserved endpoint lanes; arbitrary positive N,L and arbitrary nonnegative capacities',
              'uncovered':[r['name'] for r in results if not r['passed']],'results':results}
    (out/'transport-coverage.json').write_text(json.dumps(coverage,indent=2)+'\n')
    print({k:coverage[k] for k in ('passed','queries','status_counts','uncovered')},flush=True)
    return 0 if coverage['passed'] else 1
if __name__=='__main__':raise SystemExit(main())
