"""C33 cut-interface certificates: old invariant/architectural episode preservation."""
import argparse,concurrent.futures,json
from pathlib import Path
import allocating_request_batch as P
import verify_integrated_induction as V
import verify_integrated_progress as OLD
import verify_integrated_totality as T
import verify_allocating_request_batch as BATCH
from parameterized_progress import A,O,neg,eq,imp,ite,sel,valid,NONE
from verify_integrated_induction import M,W,C
import finite_shared_cache as F

def frozen_cut(n=False):
    return A(eq(P.suf('mp_phase',n),'0'),eq(P.suf('nt_phase',n),'0'),
        M.forall('abi_c',valid('abi_c'),A(neg(W.b('abi_c',n)),neg(C.c('wait','abi_c',n)),eq(W.op('abi_c',n),'0'),
          M.forall('abi_j',P.P.slot('abi_j'),neg(P.P.occupied('abi_j','abi_c',n))))),
        M.forall('abi_l',M.line('abi_l'),neg(sel(P.suf('e_pending',n),'abi_l'))))
def actor(n):
    k=P.Q.actor(n);width='(+ 1 (* 2 N))';i=f'(mod ab_index {width})'
    return A(eq('x',f'(div ab_index {width})'),valid('u'),
        eq(i,'0') if k==0 else eq(i,f'(+ 1 {"0" if k==1 else "N"} u)'))
def expected_guard(n):
    if n=='skip':return P.admitting()
    if n=='finish':return A(P.servicing(),P.quiet())
    g,_=P.patch(n)
    if n=='credit':return A(P.admission_guard(),g)
    if P.Q.actor(n)==2:g=A(g,eq('s',P.rev('x','u')),imp(P.slot('s'),eq('newop',P.tb('op','s','u'))))
    return A(P.servicing(),neg(P.quiet()),actor(n),g)
def successor(n,t):
    # Every concrete next-state field, plus transport/window event outputs
    # and the deterministic physical macro outputs, has exactly one assignment.
    keys={k+'_n' for k in P.BASE|P.STATE}|set(P.P.EVENT)|set(P.P.U.EVENT)
    if n not in ('credit','skip','finish'):keys|={'sc_reply_v','sc_reply_d'}
    assignments={}
    for q in T.flat(T.parse(t)):
        if isinstance(q,list) and len(q)==3 and q[0]=='=' and isinstance(q[1],str) and q[1] in keys:
            assert q[1] not in assignments,(n,q[1]);assignments[q[1]]=T.fmt(q[2])
    assert set(assignments)==keys,(n,keys-set(assignments))
    # Physical macro slot assignments may refer to its reply witness.
    resolved={'sc_hit':'D'}
    while assignments:
        ready=[k for k,v in assignments.items() if not (T.free(T.parse(v))&set(assignments))]
        assert ready,(n,list(assignments))
        for k in ready:resolved[k]=T.inst(assignments.pop(k),resolved)
    return T.inst(t,resolved)
def goals():
    d=P.declarations();p=BATCH.pre();c='c';a='ell'
    old=OLD.core(c);new=OLD.core(c,True)
    old_pos='ab_k'
    # At a ready source-to-batch cut, C26 old CPU wellformedness supplies
    # opcode zero whenever no actual foreground command is busy.
    begin=A(P.old_idle(),M.forall('abi_c',valid('abi_c'),V.CORE['cpu_wellformedness']('abi_c')))
    yield 'entry/frozen_cut',d,A(p,begin,neg(frozen_cut())),'unsat'
    for n in ['skip','finish',*P.NAMES]:
        t=P.step(n)
        yield n+'/constructive_successor',d,A(p,expected_guard(n),neg(successor(n,t))),'unsat'
        yield n+'/frozen_cut',d,A(p,frozen_cut(),t,neg(frozen_cut(True))),'unsat'
        yield n+'/architectural_progress_frame',d,A(p,t,neg(A(
            *(eq(old[k],new[k]) for k in old if k!='tag'),
            eq(W.f('allow',c),W.f('allow',c,True)),eq(W.f('skip',c),W.f('skip',c,True)),
            eq(W.f('slot',c),W.f('slot',c,True)),eq(C.I.tag(old_pos,c),C.I.tag(old_pos,c,True)),
            eq(W.at('addr',old_pos,c),W.at('addr',old_pos,c,True)),
            eq(W.at('data',old_pos,c),W.at('data',old_pos,c,True)),
            *(eq(k,k+'_n') for k in W.CT)))),'unsat'
        # Source core invariant components other than capacity: the latter
        # has separate exact tag-domain/residency checks; old busy/wait false.
        for key in ['cpu_wellformedness','store_buffer','architectural_speculation','rob','replacement_plan']:
            f=V.CORE[key]
            yield n+'/core/'+key,d,A(p,frozen_cut(),f(c),t,neg(f(c,True))),'unsat'
        yield n+'/old_payload_ref',d,A(p,W.meminv(a),t,neg(W.meminv(a,True))),'unsat'
        yield n+'/old_eviction_interface',d,A(p,V.LINE['eviction_interface'](a),t,neg(V.LINE['eviction_interface'](a,True))),'unsat'
        # An empty transport at cut has no outstanding due packets; C32 old
        # probe state/history, including completed candidate data, is framed.
        yield n+'/C32_history',d,A(p,P.P.slot('mp_obs_slot'),P.P.active_inv('mp_obs_slot',c),t,
            neg(P.P.active_inv('mp_obs_slot',c,True))),'unsat'
    # Explicit completion/return boundary: full local source coherence is
    # established by mask equivalence (checked in main C33 obligations).
    yield 'finish/quiet',d,A(p,P.step('finish'),neg(A(P.ready(True),P.quiet(True)))),'unsat'
def run(output,jobs,timeout):
    out=Path(output);out.mkdir(parents=True,exist_ok=True)
    tasks=[(n,g,e,d,str(out),timeout) for n,d,g,e in goals()]
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:results=list(pool.map(V.run_one,tasks))
    for r in results:
        if not r['passed']:print('FAILED',r['name'],r['status'],flush=True)
    report={'passed':all(r['passed'] for r in results),'checks':len(results),'results':results}
    (out/'summary.json').write_text(json.dumps(report,indent=2)+'\n');print({k:report[k] for k in ('passed','checks')},flush=True)
    return report
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--output-dir',required=True);p.add_argument('--jobs',type=int,default=8);p.add_argument('--timeout-ms',type=int,default=10000);a=p.parse_args()
    raise SystemExit(0 if run(a.output_dir,a.jobs,a.timeout_ms)['passed'] else 1)
