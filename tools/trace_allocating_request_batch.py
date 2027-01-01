"""Initialized mixed allocating read/RFO trace, witnessed by exact SMT atoms."""
import argparse,concurrent.futures,json,re
from collections import Counter
from pathlib import Path
import allocating_request_batch as P
import trace_multi_request_window as X
import trace_finite_shared_cache as TR
import parameterized_tbe as Q
from verify_integrated_induction import run_one
from parameterized_progress import eq,sel,neg

X.D=P.declarations()+'\n'+'\n'.join(f'(declare-const trace_obs_{i} Int)' for i in range(4))
X.DECL=set(re.findall(r'^\(declare-const (\S+) ',X.D,re.M))
old_ev=TR.ev
def ev(t,e):
    if isinstance(t,list) and t and t[0]=='div':return ev(t[1],e)//ev(t[2],e)
    if isinstance(t,list) and t and t[0]=="*":return __import__("math").prod(ev(a,e) for a in t[1:])
    return old_ev(t,e)
TR.ev=ev
def val(s,e):return TR.value(s,e)
def setpost(e,patch):
    X.update(e,{k+'_n':patch.get(k,k) for k in P.BASE|P.STATE})
def post(state,e):return {**state,**{k:e[k+'_n'] for k in P.BASE|P.STATE}}
def events(e):
    X.choose_events(e,P.P.U.events());X.choose_events(e,P.P.events())

def generate(two_rfo=False):
    state=X.make_initial();state.update(T=2,J=1)
    # Program: load line 0, store line 1, load line 2, HALT.
    state['prog_opcode']=state['prog_opcode'].put(0,state['prog_opcode'].at(0).put(1,2))
    if two_rfo:state['prog_opcode']=state['prog_opcode'].put(0,state['prog_opcode'].at(0).put(0,2))
    for k,v in P.init_terms().items():state[k]=val(v,state)
    yield from X.prove('initialized',state,P.initial())
    seq=[('2',0,0,0)]+[(k,x,0,0) for x in range(TR.L) for k in ('0','1')]+[('3',x,0,h) for x in range(TR.L) for h in range(TR.D)]
    batch_done=False;peak=0;both_active=False;i=0;tick=0;accepted=[];completions=[];publications=[]
    while tick<250:
        if state['ab_phase']==0:
            label,e,nxt=X.base_step(state,seq[i%len(seq)],True);i+=1
            e['ab_begin']=not batch_done and nxt['r_len'].at(0)>=2 and val(P.old_idle(True),e)
            X.update(e,{k+'_n':({'ab_phase':'1' if e['ab_begin'] else '0','ab_core':'0','ab_slot':'0','ab_index':'0'}).get(k,k) for k in P.STATE})
            name='base/source/'+label;formula=P.base_case('base/source/'+label,P.P.base_case('source/'+label,P.P.U.source_case(label)))
            state={**nxt,**{k:e[k+'_n'] for k in P.STATE}}
            if state['g_latest'].at(e['x'])>e['g_latest'].at(e['x']):publications.append(e['x'])
        elif state['ab_phase']==1:
            entry=1-state['ab_slot'] if two_rfo else state['ab_slot']
            e={**state,'u':0,'s':state['ab_slot'],'j':0,'x':entry,'newop':1 if state['ab_slot']==0 and not two_rfo else 3,
               'ab_buffer':False,'ab_entry':entry,'prod_a':-1,'prod_b':-1}
            g,p=P.patch('credit')
            assert val(P.admission_guard(),e) and val(g,e),(e['ab_entry'],e['x'],e['newop'])
            patch={**p,**P.advance_admit(),
                'ab_origin_kind':P.set_nested('ab_origin_kind','u','s','1'),
                'ab_origin_id':P.set_nested('ab_origin_id','u','s',P.origin_id()),
                'cap_tag':'(store cap_tag u (store (select cap_tag u) (mod x C) x))'}
            setpost(e,patch);events(e);label='credit';name='batch/'+label;formula=P.step(label)
            accepted.append((e['s'],e['x'],e['newop']));state=post(state,e)
        else:
            e={**state,'u':0,'x':0,'s':0,'j':0,'newop':1}
            if val(P.quiet(),e):
                label='finish';setpost(e,{'ab_phase':'0','ab_index':'0'});batch_done=True
            else:
                width=1+2*state['N'];idx=state['ab_index'];e['x']=idx//width;r=idx%width
                k=0 if r==0 else 1 if r<=state['N'] else 2
                e['u']=0 if k==0 else r-1 if k==1 else r-1-state['N']
                e['s']=val(P.rev('x','u'),e);e['newop']=val(P.tb('op','s','u'),e) if e['s']>=0 else 1
                label=next(n for n in P.NAMES if n!='credit' and Q.actor(n)==k and val(P.patch(n)[0],e))
                g,patch=P.patch(label);assert val(g,e)
                ram=val(patch.get('sc_ram_v','sc_ram_v'),e);wr=ram.at(e['x'])!=e['sc_ram_v'].at(e['x'])
                e['sc_hit']=TR.D;e['sc_reply_v']=0;e['sc_reply_d']=0
                macro=P.F.macro_terms('false',str(wr).lower(),'x',f'(select {patch.get("sc_ram_v","sc_ram_v")} x)','(select w_ref x)')
                terms={**patch,'ab_index':f'(mod (+ ab_index 1) {P.actor_count()})',
                       **{key[:-2]:v for key,v in macro.items() if key.endswith('_n')}}
                setpost(e,terms)
                if label.startswith('complete_'):completions.append((e['s'],e['x'],label))
            events(e);name='batch/'+label;formula=P.step(label);state=post(state,e)
        active=sum(state['ab_tb_state'].at(0).at(j)==2 for j in (0,1))
        peak=max(peak,active)
        if active==2:
            both_active=state['ab_t_busy'].at(0).at(0) and state['ab_t_busy'].at(1).at(0)
        rec={'tick':tick,'case':name,'active':active,'source_pc':state['s_pc'].at(0),'latest':[state['g_latest'].at(k) for k in range(3)]}
        yield from X.prove(f'trace/{tick:04}',e,formula,rec);tick+=1
        if batch_done and state['s_pc'].at(0)>=2 and state['g_latest'].at(1)==1 and (not two_rfo or state['g_latest'].at(0)==1):
            assert peak==2 and both_active and len(completions)==2 and publications==([0,1] if two_rfo else [1]) and state['g_latest'].at(1)==1,(peak,both_active,completions)
            if two_rfo:assert [r[0] for r in completions]==[1,0],completions
            generate.stats={'peak_active':peak,'accepted':accepted,'completions':completions,'ticks':tick,'post_pc':state['s_pc'].at(0),
              'publications':publications,'program':['STORE 0' if two_rfo else 'LOAD 0','STORE 1','LOAD 2','HALT']}
            return
    raise RuntimeError(('trace not complete',tick,i,peak,accepted,completions))
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--output-dir',type=Path,required=True);ap.add_argument('--two-rfo',action='store_true');ap.add_argument('--jobs',type=int,default=8);ap.add_argument('--timeout-ms',type=int,default=10000);a=ap.parse_args()
    a.output_dir.mkdir(parents=True,exist_ok=True);jobs=[];records=[]
    for n,d,g,e,r in generate(a.two_rfo):
        jobs.append((n,g,e,d,str(a.output_dir),a.timeout_ms))
        if r:records.append(r)
    print('trace generated',generate.stats,len(jobs),flush=True)
    with concurrent.futures.ProcessPoolExecutor(max_workers=a.jobs) as pool:rows=list(pool.map(run_one,jobs))
    report={'passed':all(r['passed'] for r in rows),'checks':len(rows),'stats':generate.stats,'records':records,'results':rows}
    (a.output_dir/'trace.json').write_text(json.dumps(report,indent=2)+'\n')
    print({k:v for k,v in report.items() if k not in ('records','results')},flush=True);return not report['passed']
if __name__=='__main__':raise SystemExit(main())
