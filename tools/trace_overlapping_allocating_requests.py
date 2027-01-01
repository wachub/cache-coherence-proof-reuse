"""Initialized same-core foreground store and two allocating RFOs overlap."""
import argparse,concurrent.futures,json,re
from pathlib import Path
import overlapping_allocating_requests as P
import trace_multi_request_window as X
import trace_finite_shared_cache as TR
from verify_integrated_induction import run_one
from parameterized_progress import eq

X.D=P.declarations()+'\n'+'\n'.join(f'(declare-const trace_obs_{i} Int)' for i in range(4))
X.DECL=set(re.findall(r'^\(declare-const (\S+) ',X.D,re.M))
old_ev=TR.ev
def ev(t,e):
    if isinstance(t,list) and t and t[0]=='div':return ev(t[1],e)//ev(t[2],e)
    if isinstance(t,list) and t and t[0]=='*':return __import__('math').prod(ev(a,e) for a in t[1:])
    return old_ev(t,e)
TR.ev=ev
def val(s,e):return TR.value(s,e)
def setpost(e,patch):
    X.update(e,{k+'_n':patch.get(k,k) for k in P.BASE|P.STATE})
def post(state,e):return {**state,**{k:e[k+'_n'] for k in P.BASE|P.STATE}}
def events(e,n=None):
    X.choose_events(e,P.P.U.events());X.choose_events(e,P.P.events());X.choose_events(e,P.event(n))
def prove(n,e,formula,record=None):
    # Separate quantified concrete guards from extensional lambda-array
    # equations. Z3 may report UNKNOWN on their conjunction although every
    # atom follows. Partition, never discard, the exact selected atoms.
    for name,d,g,expected,rec in X.prove(n,e,formula,record):
        if '(forall ' in g and '(lambda ' in g:
            tree=X.T.parse(g)
            assert tree[0]=='not' and tree[1][0]=='and'
            atoms=tree[1][1:]
            quantified=[a for a in atoms if '(forall ' in X.T.fmt(a) or '(exists ' in X.T.fmt(a)]
            others=[a for a in atoms if a not in quantified]
            assert len(quantified)+len(others)==len(atoms)
            groups=[[a] for a in quantified]+([others] if others else [])
            for i,group in enumerate(groups):
                yield name+f'/split{i:02}',d,X.T.fmt(['not',['and',*group]]),expected,rec if i==0 else None
        else:yield name,d,g,expected,rec
def count(state):
    return sum(state['lo_tb_state'].at(0).at(j)==2 for j in (0,1))
def generate():
    state=X.make_initial();state.update(T=2,J=1)
    # All three stores use distinct physical slots. Store 0 is already
    # in flight before RFOs for the later two ROB entries are credited.
    state['prog_opcode']=state['prog_opcode'].put(0,state['prog_opcode'].at(0).put(0,2).put(1,2).put(2,2))
    for k,v in P.init_terms().items():state[k]=val(v,state)
    yield from prove('initialized',state,P.initial())
    seq=[('2',0,0,0)]+[(k,x,0,0) for x in range(TR.L) for k in ('0','1')]+[('3',x,0,h) for x in range(TR.L) for h in range(TR.D)]
    entered=False;joined=False;both=False;peak=0;source_index=0;tick=0;accepted=[];completed=[];publications=[];overlap_sources=0;retirements=[];stale=[]
    for tick in range(500):
        phase=state['lo_phase'];active_before=count(state)
        if phase in (0,3):
            do_source=phase==0 or both
            if do_source:
                label,e,nxt=X.base_step(state,seq[source_index%len(seq)],True)
                name='base/source/'+label;raw=P.P.base_case('source/'+label,P.P.U.source_case(label))
                if phase==0:
                    # Trigger only with a concrete foreground write grant
                    # held (source may publish on next CPU visit).
                    will_start=not entered and nxt['g_busy'].at(0) and nxt['g_op'].at(0)==2 and nxt['g_target'].at(0)==0 and nxt['g_hold'].at(0)==0 and nxt['r_len'].at(0)>=2
                    e['lo_begin']=will_start
                    X.update(e,{k+'_n':P.start_patch().get(k,k) for k in P.STATE})
                    X.choose_events(e,P.event(foreground=True));formula=P.base_ready(raw)
                    if will_start:entered=True
                else:
                    X.update(e,{k+'_n':{'lo_phase':'2'}.get(k,k) for k in P.STATE})
                    X.choose_events(e,P.event(foreground=True));formula=P.base_overlap(name,raw)
                    do_source=val(P.observable_guard(name),e) and val(P.source_arbiter(),e)
                if do_source:
                    source_index+=1
                    if phase==3 and active_before:
                        overlap_sources+=1
                    x=e['x']
                    if nxt['g_latest'].at(x)>state['g_latest'].at(x):publications.append((x,active_before))
                    if nxt['s_retired'].at(0)>state['s_retired'].at(0):retirements.append((nxt['s_pc'].at(0),active_before))
                    state={**nxt,**{k:e[k+'_n'] for k in P.STATE}}
            if not do_source:
                assert phase==3
                e={**state,'u':0,'x':0,'s':0,'j':0}
                label='skip_foreground';name='lease/'+label;formula=P.step(label)
                setpost(e,{'lo_phase':'2'});events(e);state=post(state,e)
        elif phase==1:
            entry=state['lo_slot'];e={**state,'u':0,'s':entry,'j':0,'x':entry+1,'newop':3,
                'ab_entry':entry,'ab_buffer':False,'prod_a':-1,'prod_b':-1}
            g,p=P.patch('credit')
            assert val(P.admission(),e) and val(g,e),(entry,e['x'],state['s_pc'].at(0),state['r_len'].at(0))
            terms={**p,**P.advance(),'lo_lease':f'(store lo_lease x true)',
              'lo_tag':P.nested('lo_tag','u',P.C.slot('x'),'x'),
              'lo_origin_kind':P.nested('lo_origin_kind','u','s','1'),
              'lo_origin_id':P.nested('lo_origin_id','u','s',P.A33.origin_id())}
            setpost(e,terms);events(e);label='credit';name='lease/credit';formula=P.step(label)
            accepted.append((entry,e['x'],e['newop'],val(P.A33.origin_id(),e)));state=post(state,e)
        else:
            e={**state,'u':0,'x':0,'s':0,'j':0,'newop':3}
            if val(P.quiet(),e):
                label='join';terms={**P.join_terms(),'lo_phase':'0','lo_lease':'((as const (Array Int Bool)) false)','lo_index':'0',
                    'lo_t_busy':P.M.const(P.Q.F['t_busy'],'((as const (Array Int Bool)) false)'),
                    'lo_t_op':P.M.const(P.Q.F['t_op'],P.M.const(P.W.AI,'0')),
                    'lo_tb_state':P.M.const(P.W.AA,P.M.const(P.W.AI,'0')),
                    'lo_tb_reverse':P.M.const(P.W.AA,P.M.const(P.W.AI,'(- 1)'))}
                setpost(e,terms);joined=True
            else:
                width=1+2*state['N'];index=state['lo_index'];e['x']=index//width;r=index%width
                if not val(P.lease('x'),e):
                    label='skip_unleased';setpost(e,P.next_service())
                else:
                    k=0 if r==0 else 1 if r<=state['N'] else 2;e['u']=0 if k==0 else r-1 if k==1 else r-1-state['N']
                    e['s']=val(P.rev('x','u'),e);e['newop']=val(P.tb('op','s','u'),e) if e['s']>=0 else 1
                    label=next(n for n in P.NAMES if n!='credit' and P.Q.actor(n)==k and val(P.patch(n)[0],e))
                    _,patch=P.patch(label);setpost(e,{**patch,**P.next_service()})
                    if label.startswith('complete_'):completed.append((e['s'],e['x'],val(P.origin('id'),e)));stale.append(not val(P.origin_live(),e))
            events(e,label);name='lease/'+label;formula=P.step(label);state=post(state,e)
        active=count(state);fg=state['g_busy'].at(0)
        both=both or (active==2 and fg)
        peak=max(peak,active+int(fg))
        rec={'tick':tick,'case':name,'foreground_busy':fg,'active_allocating':active,'pc':state['s_pc'].at(0),
             'latest':[state['g_latest'].at(a) for a in range(3)],'completion':e['lo_done'],'stale':e['lo_stale']}
        yield from prove(f'trace/{tick:04}',e,formula,rec)
        if joined and len(publications)>=3:
            assert peak>=3 and both and overlap_sources>0 and publications[0][1]>0 and [x[0] for x in publications]==[0,1,2],(peak,both,overlap_sources,publications)
            generate.stats={'ticks':tick+1,'peak_total_outstanding_one_core':peak,'three_overlap':both,'accepted':accepted,
                'completed':completed,'publication_line_and_extra_active':publications,'retirements_pc_and_extra_active':retirements,
                'stale_at_completions':stale,'source_transitions_while_extra_active':overlap_sources,'program':['STORE 0','STORE 1','STORE 2','HALT']}
            return
    raise RuntimeError(('trace incomplete',entered,joined,both,peak,accepted,completed,publications,retirements,stale,state['lo_phase'],state['s_pc'].at(0)))
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--output-dir',type=Path,required=True);ap.add_argument('--timeout-ms',type=int,default=10000);ap.add_argument('--jobs',type=int,default=8);a=ap.parse_args()
    a.output_dir.mkdir(parents=True,exist_ok=True);tasks=[];records=[]
    for n,d,g,e,r in generate():
        tasks.append((n,g,e,d,str(a.output_dir),a.timeout_ms))
        if r:records.append(r)
    print('trace generated',generate.stats,len(tasks),flush=True)
    with concurrent.futures.ProcessPoolExecutor(max_workers=a.jobs) as pool:rows=list(pool.map(run_one,tasks))
    for r in rows:
        if not r['passed']:print('FAILED',r['name'],r['status'],flush=True)
    report={'passed':all(r['passed'] for r in rows),'checks':len(rows),'stats':generate.stats,'records':records,'results':rows}
    (a.output_dir/'trace.json').write_text(json.dumps(report,indent=2)+'\n');print({k:v for k,v in report.items() if k not in ('records','results')},flush=True);return not report['passed']
if __name__=='__main__':raise SystemExit(main())
