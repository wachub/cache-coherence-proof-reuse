"""Initialized witnesses for C35. The evaluator proposes concrete transitions;
every carried-state step is independently checked against the actual formula.
"""
import argparse, concurrent.futures, json, re
from pathlib import Path
from collections import Counter
import online_allocating_requests as O
import trace_overlapping_allocating_requests as OLD
import trace_multi_request_window as X
import trace_finite_shared_cache as TR
import verify_integrated_totality as VT
from verify_integrated_induction import run_one
from parameterized_progress import eq
P=O.P; M=O.M; W=O.W; R=O.R
X.D=O.declarations()+'\n'+'\n'.join(f'(declare-const trace_obs_{i} Int)' for i in range(4))
X.DECL=set(re.findall(r'^\(declare-const (\S+) ',X.D,re.M))
val=TR.value
def post(e):return {**{k:v for k,v in e.items() if k not in set(O.EVENT)|set(P.EVENT) and not k.endswith('_n')},**{k:e[k+'_n'] for k in O.BASE|O.STATE}}
# Preserve fixed inputs and static/program data, not transient witnesses.
def next_state(state,e):return {**state,**{k:e[k+'_n'] for k in O.BASE|O.STATE},**{k:e[k+'_n'] for k in ('g_mem','hv') if k+'_n' in e}}
def advance_local(state,e,n,patch,event):
    X.choose_events(e,O.no_old_events(n));X.choose_events(e,event)
    X.update(e,{k+'_n':patch.get(k,k) for k in O.BASE|O.STATE})
    # The legacy concrete evaluator retains these derived aliases.
    e['g_mem_n']=e['sc_ram_v_n']; e['hv_n']=val(O.F.hierarchy('sc_ram_v_n'),e)
    return next_state(state,e)
def make_receipt(e):
    # Exact top-level deterministic post assignments. Old actor marks and
    # transport event fields are included; evaluate by dependencies.
    t=O.receipt_source();keys={k+'_n' for k in O.BASE|O.STATE}|set(O.EVENT)|set(P.EVENT)|set(O.U.EVENT)|set(O.MP.EVENT)|{k+'_mark' for k in W.CT}
    ass={}
    for q in VT.flat(VT.parse(t)):
        if isinstance(q,list) and len(q)==3 and q[0]=='=' and isinstance(q[1],str) and q[1] in keys:
            assert q[1] not in ass,q[1];ass[q[1]]=VT.fmt(q[2])
    assert set(ass)==keys,keys-set(ass)
    while ass:
        ks=sorted(k for k,v in ass.items() if not(VT.free(VT.parse(v))&set(ass)))
        assert ks
        for k in ks:e[k]=val(ass.pop(k),e)
    e['g_mem_n']=e['sc_ram_v_n'];e['hv_n']=val(O.F.hierarchy('sc_ram_v_n'),e)
    return t
def generate(mode):
    state=X.make_initial();state.update(T=2,J=1,rh_h=0 if mode=='fallback' else 2)
    if mode in ('rfo','rolling'):
        state['prog_opcode']=state['prog_opcode'].put(0,state['prog_opcode'].at(0).put(0,2).put(1,2).put(2,2))
    for k,v in O.initial_terms().items():state[k]=val(v,state)
    yield from OLD.prove('initialized',state,O.initial())
    seq=[('2',0,0,0)]+[(k,x,0,0) for x in range(TR.L) for k in ('0','1')]+[('3',x,0,h) for x in range(TR.L) for h in range(TR.D)]
    if mode in ('read','fallback'):seq=[('0',0,0,0),('2',0,0,0)]+[a for a in seq if a not in [('0',0,0,0),('2',0,0,0)]]
    source_index=0;accepted=[];completed=[];returns=[];pubs=[];receipt=False;peak=0;overlap_sources=0;online_admissions=0;records=[]
    def count(st):return sum(st['lo_tb_state'].at(0).at(j)!=0 for j in range(st['T']))
    for tick in range(1800):
        phase=state['lo_phase'];active=count(state)
        e={**state,'u':0,'x':0,'s':0,'j':0,'c':0,'newop':1,'ab_entry':0,'ab_buffer':False,'prod_a':-1,'prod_b':-1}
        if phase==0:
            actor=seq[source_index%len(seq)];e.update(kind=int(actor[0]),actor_line=actor[1],actor_core=actor[2],actor_h=actor[3])
            if mode=='read' and actor[0]=='2' and val(O.receipt_guard(),e) and not val(W.seen('2','0','u','0'),e):
                label='base/receipt';f=make_receipt(e);receipt=True;source_index+=1
                state=next_state(state,e)
            else:
                # For the read witness, let the credited head complete and
                # return before the old CPU visit. For the RFO witness,
                # execute any legal source proposal even with live TBEs.
                do_source=not(mode in ('read','fallback') and val(O.has_lease(),e))
                if do_source:
                    name,ee,_=X.base_step(state,actor,mode in ('rfo','rolling'))
                    ee.update({k:e[k] for k in ('rh_h','rh_slot') if k in e})
                    e=ee;raw='base/source/'+name
                    X.update(e,{k+'_n':O.next_source(True).get(k,k) for k in O.STATE})
                    X.choose_events(e,P.event(foreground=True));X.choose_events(e,O.events())
                    do_source=val(P.observable_guard(raw),e) and val(P.source_arbiter(),e)
                if do_source:
                    raw='base/source/'+name
                    f=O.base(raw,O.MP.base_case('source/'+name,O.U.source_case(name)))
                    label='base/'+raw;source_index+=1
                    if active:overlap_sources+=1
                    if e['g_latest_n'].at(e['x'])>state['g_latest'].at(e['x']):pubs.append((e['x'],active))
                    state=next_state(state,e)
                else:
                    e={**state,'u':0,'x':0,'s':0,'j':0,'c':0}
                    label='online/skip_source';g,p=O.local_parts('skip_source')
                    assert val(g,e),('no source and no lease',tick,mode)
                    state=advance_local(state,e,'skip_source',p,O.events());f=O.local('skip_source')
        elif phase==1:
            e['u']=state['lo_core'];e['s']=state['lo_slot']
            chosen=None
            # No arbitrary hidden architectural demand. Pick actual live
            # ROB/store origins from the concrete initialized state.
            opts=[]
            if mode in ('read','fallback') and not accepted and source_index==1:opts=[(False,0,1)]
            if mode in ('rfo','rolling') and (state['g_busy'].at(0) and state['g_target'].at(0)==0 or mode=='rolling' and accepted and active):
                # Delay the second rolling credit until the first is at
                # grant/ack; this exhibits a local return under unrelated work.
                can=True
                if mode=='rolling' and len(accepted)==1:
                    a=accepted[0][1]
                    can=state['lo_t_phase'].at(a)==1
                if can:
                    opts=[(False,i,3) for i in range(state['r_len'].at(0))]
            for buf,i,op in opts:
                e.update(ab_buffer=buf,ab_entry=i,newop=op)
                e['x']=val(W.at('addr','ab_entry') if buf else R.address('ab_entry'),e)
                if e['x']==0 and mode in ('rfo','rolling'):continue
                if any(a==e['x'] for _,a,_,_ in accepted):continue
                fresh=not val(P.lease('x'),e)
                g,p=O.credit_parts(fresh)
                if val(g,e):chosen=(fresh,p);break
            if chosen:
                fresh,p=chosen;label='online/credit_new' if fresh else 'online/credit_existing'
                accepted.append((e['s'],e['x'],e['newop'],val(P.A33.origin_id(),e)))
                if active:online_admissions+=1
                state=advance_local(state,e,None,p,O.events(credit=True,take=fresh));f=O.credit(fresh)
            else:
                label='online/skip_admit';g,p=O.local_parts('skip_admit')
                state=advance_local(state,e,'skip_admit',p,O.events());f=O.local('skip_admit')
        else:
            width=1+2*state['N'];index=state['lo_index'];e['x']=index//width;r=index%width
            if phase==3:n='return' if val(O.LC.local_ready(),e) else 'skip_return'
            elif not val(P.lease('x'),e):n='skip_unleased'
            else:
                k=0 if r==0 else 1 if r<=state['N'] else 2;e['u']=0 if k==0 else r-1 if k==1 else r-1-state['N']
                e['s']=val(P.rev('x','u'),e);e['newop']=val(P.tb('op','s','u'),e) if e['s']>=0 else 1
                n=next(n for n in P.NAMES if n!='credit' and P.Q.actor(n)==k and val(O.local_parts(n)[0],e))
            g,p=O.local_parts(n);assert val(g,e),(tick,n)
            if n.startswith('complete_'):completed.append((e['s'],e['x'],val(P.origin('id'),e)))
            if n=='return':returns.append((e['x'],active))
            label='online/'+n;state=advance_local(state,e,n,p,O.events(ret=n=='return'));f=O.local(n)
        active_after=count(state);peak=max(peak,active_after)
        record={'tick':tick,'case':label,'allocating':active_after,'foreground_busy':state['g_busy'].at(0),
                'retired':state['s_retired'].at(0),'pc':state['s_pc'].at(0),'line':e['x']}
        records.append(record)
        yield from OLD.prove(f'trace/{tick:04}',e,f,record)
        if mode=='read' and receipt:break
        if mode=='fallback' and state['s_retired'].at(0)>0 and returns:break
        if mode in ('rfo','rolling') and len(accepted)>=2 and len(completed)>=2 and len(returns)>=2 and len(pubs)>=3:break
    assert ((receipt and accepted and completed and returns) if mode=='read' else (not receipt and accepted and completed and returns and state['s_retired'].at(0)>0) if mode=='fallback' else (peak>=2 and online_admissions and overlap_sources and len(pubs)>=3 and len(returns)>=2 and (mode!='rolling' or any(n>0 for _,n in returns)))), (mode,peak,accepted,completed,returns,pubs,overlap_sources,online_admissions,receipt)
    generate.stats={'mode':mode,'ticks':len(records),'peak_allocating':peak,'accepted':accepted,'completed':completed,'local_returns':returns,
        'publications':pubs,'overlap_source_ticks':overlap_sources,'admissions_with_active_tbe':online_admissions,'receipt_retirement':receipt}
def run(out,mode,jobs,timeout):
    out.mkdir(parents=True,exist_ok=True)
    tasks=[];records=[]
    for n,d,g,e,r in generate(mode):
        tasks.append((n,g,e,d,str(out),timeout))
        if r:records.append(r)
    print('trace',generate.stats,'checks',len(tasks),flush=True)
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:rows=list(pool.map(run_one,tasks))
    for r in rows:
        if not r['passed']:print('FAILED',r['name'],r['status'],flush=True)
    result={'passed':all(r['passed'] for r in rows),'checks':len(rows),'results':rows,'stats':generate.stats,'records':records}
    (out/'trace.json').write_text(json.dumps(result,indent=2)+'\n')
    print(result['passed'],Counter(r['status'] for r in rows),flush=True);return result
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--output-dir',type=Path,required=True);ap.add_argument('--mode',choices=['rfo','read','fallback','rolling'],required=True)
    ap.add_argument('--jobs',type=int,default=8);ap.add_argument('--timeout-ms',type=int,default=10000);a=ap.parse_args()
    raise SystemExit(0 if run(a.output_dir,a.mode,a.jobs,a.timeout_ms)['passed'] else 1)
