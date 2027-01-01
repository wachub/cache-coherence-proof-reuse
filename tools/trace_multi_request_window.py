"""Initialized integrated P2 trace, all selected C31 and window steps checked.

The concrete evaluator only proposes witnesses; exact SMT atoms (array
extensionality at arbitrary indices) must all hold. One core has three
independent loads; its foreground allocating miss overlaps two additional
nonallocating requests, and the later request completes first.
"""
import argparse,concurrent.futures,json,re
from pathlib import Path
from collections import Counter
import multi_request_window as P
import trace_finite_shared_cache as TR
import verify_integrated_totality as T
from verify_integrated_induction import A,neg,eq,run_one
from parameterized_progress import ite
F=P.F;U=P.U
D=P.decls()+'\n'+'\n'.join(f'(declare-const trace_obs_{i} Int)' for i in range(4))
DECL=set(re.findall(r'^\(declare-const (\S+) ',D,re.M))
val=TR.value; smt=TR.smt

def make_initial(mixed=False):
    TR.N,TR.L,TR.D,TR.P=1,3,1,4
    TR.PROGRAM=[0,1,2];TR.U=range(-2,12)
    state=TR.init_env()
    state.update(C=3,R=3,J=3,nt_mode=0)
    if mixed:
        state['prog_opcode']=state['prog_opcode'].put(0,state['prog_opcode'].at(0).put(0,2))
    state['nt_cap']=val(P.M.const(P.AI,'0'),{})
    for k,v in U.fresh().items():state[k]=val(v,state)
    for k,v in P.initial_terms().items():state[k]=val(v,state)
    return state

def prove(n,e,formula,record=None):
    # Select only true branches of positive disjunctions, preserving exact
    # implication to the original relation, then check *every* selected atom.
    def select(t):
        if isinstance(t,list) and t[0]=='and':return [b for a in t[1:] for b in select(a)]
        if isinstance(t,list) and t[0]=='or':
            branch=next(a for a in t[1:] if TR.ev(a,e));return select(branch)
        if isinstance(t,list) and t[0]=='=':
            typ=TR.arrtype(TR.ev(t[1],e));l,r=t[1],t[2];i=0
            while isinstance(typ,list) and typ[0]=='Array':
                h='trace_obs_'+str(i);i+=1;l=['select',l,h];r=['select',r,h];typ=typ[2]
            return [['=',l,r]]
        return [t]
    atoms=select(T.parse(formula))
    # Keep exact formula coverage; each chunk independently UNSAT under the
    # same concrete state/witness. Array indices remain arbitrary.
    for i in range(0,len(atoms),18):
        q=T.fmt(['not',['and',*atoms[i:i+18]]]);used=T.free(T.parse(q))&DECL
        free=sorted(v for v in used if not v.startswith('trace_obs_'))
        assert all(k in e for k in free),(n,[k for k in free if k not in e])
        query=T.inst(q,{k:smt(e[k]) for k in free})
        yield f'{n}/part{i//18:02}',D,query,'unsat',record if i==0 else None

def update(e,assignments):
    # All patch RHS read the OLD state; evaluate simultaneously.
    e.update({k:val(v,e) for k,v in assignments.items()})
def choose_events(e,formula):
    for q in T.flat(T.parse(formula)):
        assert isinstance(q,list) and q[0]=='=' and isinstance(q[1],str),q
        e[q[1]]=TR.ev(q[2],e)
def choose_full(state,actor):
    for label in T.CAT:
        if TR.actor_kind(label)!=actor[0] or label.startswith('spec_') or 'cas' in label or label=='fence' or label=='forward_load':continue
        e=TR.prep_inputs(label,state,actor)
        if label.startswith('drain_issue'):
            e['x']=val(P.W.at('addr','0'),e);e['newop']=2;e['idx']=0
        elif label=='start_wait_drain_issue':
            e['want_line']=val(P.W.at('addr','0'),e);e['newop']=2;e['idx']=0
        ass=T.CERT[label][0];mid,order,guard,residual=TR.CERT_ORDERS[label]
        for k in mid:e[k]=TR.ev(ass[k],e)
        if not TR.ev(guard,e):continue
        for k in order:e[k]=TR.ev(ass[k],e)
        if all(TR.ev(r,e) for r in residual):return label,e
    raise RuntimeError(('no source case',actor,state['s_pc'].at(0),state['s_stage'].at(0)))
def base_step(state,actor,mixed=False):
    label,e=choose_full(state,actor) if mixed else TR.choose(state,actor)
    # The C27 constructive proof uses an idle ROB witness by default.
    # Pick the actual optional fetch disjunct on early CPU ticks instead.
    if actor[0]=='2' and label in T.NORMAL and not val(P.R.advanced(),e) and state['r_len'].at(0)<state['R']:
        length=state['r_len'].at(0);nxt=state['r_next'].at(0)
        e['r_len_n']=state['r_len'].put(0,length+1)
        e['r_next_n']=state['r_next'].put(0,nxt+1)
        for k,v in [('pc',val(P.R.nextpc(),e)),('id',nxt),('done',False),('value',0),('address',0)]:
            row=state['r_'+k].at(0);e['r_'+k+'_n']=state['r_'+k].put(0,row.put(length,v))
    # Compute the exact C30 finite hierarchy macro, as in its trace checker.
    read=val(F.read_case(label),e);e['sc_raw_ram_v']=e['g_mem_n']
    if label in F.GRANTS:e['sc_raw_grv']=e['g_grv_n']
    a=e['x'];wr=e['g_mem_n'].at(a)!=e['sc_ram_v'].at(a)
    e['sc_hit']=next((h for h in range(TR.D) if val(F.hit(str(h),str(a)),e)),TR.D) if read else TR.D
    macro=F.macro_terms(str(read).lower(),str(wr).lower(),'x','(select sc_raw_ram_v x)','(select w_ref_n x)')
    for k in ('sc_reply_v','sc_reply_d'):e[k]=val(macro[k],e)
    for k in F.STATE:e[k+'_n']=val(macro[k+'_n'],e)
    if read:e['g_grv_n']=e['sc_raw_grv'].put(a,e['sc_raw_grv'].at(a).put(e['u'],e['sc_reply_v']))
    # Exact C31 abstract source extension.
    update(e,{k+'_n':v for k,v in U.fresh(True).items()});choose_events(e,U.events(source=True))
    update(e,{k+'_n':P.phase_start().get(k,k) for k in P.STATE})
    e['mp_check_slot']=1
    if label in ('load_complete','forward_load'):
        for j in (1,2):
            e['mp_check_slot']=j
            if val(P.match_candidate(),e):break
    choose_events(e,P.events(label='source/'+label))
    post={**state,**{k:e[k+'_n'] for k in P.BASE_STATE|P.STATE},'g_mem':e['g_mem_n'],'hv':e['hv_n']}
    return label,e,post

def window_step(state,enable,mixed=False):
    e={**state,'mp_entry':state['mp_slot']-(1 if mixed else 0),'mp_prod_a':-1,'mp_prod_b':-1,
       'mp_wait_reply':state['mp_slot']==1, 'mp_check_slot':1,'mp_dep_slot':1}
    label='skip'
    q=val(P.tb('state'),e)
    if q==0 and enable and val(P.admission(),e):label='admit'
    elif q==1:label='sample'
    elif q==2:label='delay'
    elif q==3:label='reply'
    g,p,event={k:(g,p,d) for k,g,p,d in P.specs()}[label]
    assert val(g,e),(label,state['mp_slot'])
    update(e,{k+'_n':k for k in P.BASE_STATE});update(e,{k+'_n':p.get(k,k) for k in P.STATE})
    choose_events(e,U.events());choose_events(e,P.events(event))
    post={**state,**{k:e[k+'_n'] for k in P.STATE}}
    return label,e,post

def generate_one(mixed=False):
    state=make_initial(mixed);prefix='mixed' if mixed else 'reads'
    yield from prove(prefix+'/initialized',state,P.initial())
    seq=[('2',0,0,0)]+[(k,x,0,0) for x in range(TR.L) for k in ('0','1')]+[('3',x,0,h) for x in range(TR.L) for h in range(TR.D)]
    accepted=[];completed=[];validated=[];peak=0;peak_ops=set();ticks=0
    for i in range(45*len(seq)):
        label,e,state=base_step(state,seq[i%len(seq)],mixed)
        rec={'tick':ticks,'case':'base/source/'+label,'source_pc':state['s_pc'].at(0),'foreground_busy':state['g_busy'].at(0),'foreground_op':state['g_op'].at(0),
             'validated':e['mp_validate'],'candidate_hit':e['mp_value_hit']}
        if e['mp_validate']:validated.append((i,e['mp_value_hit']))
        yield from prove(f'{prefix}/trace/{ticks:04}',e,P.base_case('source/'+label,U.source_case(label)),rec);ticks+=1
        # Only issue the two read-around transactions once, when the real
        # first allocating load is active and two younger ROB loads exist.
        enable=state['g_busy'].at(0) and len(accepted)<2 and ((state['g_op'].at(0)==2 and state['r_len'].at(0)>=2 and state['s_pc'].at(0)==1) if mixed else (state['r_len'].at(0)==3 and state['s_pc'].at(0)==0))
        while state['mp_phase']:
            label,e,state=window_step(state,enable,mixed)
            rec={'tick':ticks,'case':'window/'+label,'foreground_busy':state['g_busy'].at(0),'foreground_op':state['g_op'].at(0),
                 'slot':e['mp_event_slot'],'id':e['mp_event_id'],'line':e['mp_event_line'],'complete':e['mp_complete'],
                 'discard':e['mp_discard']}
            if e['mp_admit']:accepted.append((e['mp_event_slot'],e['mp_event_id'],e['mp_event_line']))
            if e['mp_complete']:completed.append((e['mp_event_slot'],e['mp_event_id'],e['mp_discard']))
            now=int(state['g_busy'].at(0))+sum(state['mp_state'].at(0).at(j)!=0 for j in (1,2))
            if now==3:peak_ops.add(state['g_op'].at(0))
            peak=max(peak,now)
            yield from prove(f'{prefix}/trace/{ticks:04}',e,P.micro_case(label),rec);ticks+=1
        if (len(completed)==2 if mixed else len(validated)>=2):
            assert accepted==[(1,1,1),(2,2,2)],accepted
            assert [x[0] for x in completed]==[2,1],completed
            assert peak==3 and (2 if mixed else 1) in peak_ops and all(x[1] for x in validated),(peak,validated,peak_ops)
            generate_one.stats={'ticks':ticks,'source_ticks':i+1,'admit_order':accepted,'complete_order':completed,
                            'peak_outstanding_in_one_core':peak,'foreground_opcodes_at_peak':sorted(peak_ops),'retirement_validations':validated,
                            'program':['STORE [0]' if mixed else 'LOAD [0]','LOAD [1]','LOAD [2]','HALT'],'C31_mode':'abstract','J':3}
            return
    raise RuntimeError(('trace failed to finish',accepted,completed,validated,peak,state['s_pc'].at(0)))

def generate():
    summaries=[]
    for mixed in (False,True):
        yield from generate_one(mixed)
        summaries.append(generate_one.stats)
    generate.stats=summaries

def main():
    p=argparse.ArgumentParser();p.add_argument('--output-dir',type=Path,required=True);p.add_argument('--jobs',type=int,default=8);p.add_argument('--timeout-ms',type=int,default=10000);a=p.parse_args()
    a.output_dir.mkdir(parents=True,exist_ok=True);tasks=[];records=[]
    for n,d,g,ex,r in generate():
        tasks.append((n,g,ex,d,str(a.output_dir),a.timeout_ms))
        if r:records.append(r)
    print('trace generated',generate.stats,'checks',len(tasks),flush=True)
    with concurrent.futures.ProcessPoolExecutor(max_workers=a.jobs) as pool:
        rs=[]
        for r in pool.map(run_one,tasks):
            rs.append(r)
            if not r['passed']:print(r['name'],r['status'],r['seconds'],flush=True)
    failed=[r['name'] for r in rs if not r['passed']]
    out={'passed':not failed,'checks':len(rs),'status_counts':dict(Counter(r['status'] for r in rs)),
         'failed':failed,'trace':generate.stats,'records':records,'results':rs}
    (a.output_dir/'window-trace.json').write_text(json.dumps(out,indent=2)+'\n')
    print({k:v for k,v in out.items() if k not in ('records','results')},flush=True)
    return bool(failed)
if __name__=='__main__':raise SystemExit(main())
