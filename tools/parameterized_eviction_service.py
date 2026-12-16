"""Bounded requested eviction, integrated into a directory tick.

An eviction offer is latched per line. At the next directory tick with
no active transaction, remove the requested private copy (write back
the latest token if it was the owner), THEN execute the ordinary
directory start/idle action in the same modeled tick. The prelude is
invisible to the existing progress abstraction, even with queued demand.
This is an atomic macro, not a physical implementation or replacement policy.
"""
import argparse,hashlib,json
from pathlib import Path
import parameterized_miniisa as S
import parameterized_instruction as I
import parameterized_weak_memory as W
import parameterized_hierarchy as H
import parameterized_multiline as M
import parameterized_line as B
import parameterized_refinement as R
import parameterized_progress as P
from parameterized_progress import A,O,neg,eq,imp,ite,sel,store,valid,NONE,ZERO,z3_eval

EF={'e_pending':W.AB,'e_core':W.AI,'e_next':W.AI,'e_ticket':W.AI,'e_done':W.AI}
MID={M.g(k):'e_mid_'+k for k in ('mode','share','owner','mem')}
MID['hv']='e_mid_hv'
def e(k,l='x',n=False): return sel('e_'+k+('_n' if n else ''),l)
def put(k,v): return store('e_'+k,'x',v)
def idle(): return eq(sel('g_tx','x'),NONE)
def serve(): return A(e('pending'),idle())
def capture(): return A(neg(e('pending')),'ev_valid',valid('ev_core'))
def local_patch(victim='u'):
    return {'mode':store('mode',victim,'0'),'share':store('share',victim,'false'),
            'owner':ite(eq('owner',victim),NONE,'owner'),
            'mem':ite(eq('owner',victim),'latest','mem')}
def local_rel():
    patch=local_patch()
    return A(eq('tx',NONE),*(eq(k+'_n',patch.get(k,k)) for k in B.F))
def prelude():
    p=local_patch(e('core'))
    patches={M.g(k):store(M.g(k),'x',M.at(v,'x')) for k,v in p.items()}
    patches['hv']=store('hv','x',H.push(H.row('x'),'0',sel(patches['g_mem'],'x')))
    return A(*(eq(m,ite(serve(),patches[k],k)) for k,m in MID.items()))
def einv(l='x',n=False):
    p=e('pending',l,n); nxt=e('next',l,n); ticket=e('ticket',l,n); done=e('done',l,n)
    return A(f'(<= 0 {nxt})',f'(<= (- 1) {done})',f'(< {done} {nxt})',
       imp(p,A(valid(e('core',l,n)),eq(ticket,f'(- {nxt} 1)'),f'(< {done} {ticket})')),
       imp(neg(p),eq(done,f'(- {nxt} 1)')))
def initial():
    return A(S.initial(),*(eq(k,M.const(t,'false' if k=='e_pending' else NONE if k=='e_done' else '0')) for k,t in EF.items()))
def full_initial():
    return A(initial(),*(eq(k,W.zero(k)) for k in W.CT))
def effects(directory):
    patch={}
    if directory:
        cap=capture(); sv=serve()
        patch={'e_pending':put('pending',ite(cap,'true',ite(sv,'false',e('pending')))),
               'e_core':put('core',ite(cap,'ev_core',e('core'))),
               'e_next':put('next',ite(cap,f'(+ {e("next")} 1)',e('next'))),
               'e_ticket':put('ticket',ite(cap,e('next'),e('ticket'))),
               'e_done':put('done',ite(sv,e('ticket'),e('done')))}
    return A(*(eq(k+'_n',patch.get(k,k)) for k in EF))
def isdir(name): return W.actor_for(W.CASES[name][0])[0]=='0'
def rule(name,variant,scheduled=False):
    old=S.rule(name,variant,scheduled)
    if isdir(name): return A(prelude(),B.repl(old,MID),effects(True))
    return A(old,effects(False))
def flush(scheduled=False): return A(S.flush(scheduled),effects(False))
def transition():
    return O(*(rule(n,v,True) for n in W.CASES for v in S.variants(n)),flush(True))
def declarations(scheduled=False):
    types={**M.F,'hv':H.HT}
    return S.declarations(scheduled)+'\n'+'\n'.join(
       ['(declare-const ev_valid Bool)','(declare-const ev_core Int)']+
       [f'(declare-const {k}{s} {t})' for k,t in EF.items() for s in ('','_n')]+
       [f'(declare-const {mid} {types[k]})' for k,mid in MID.items()])
def atmid(f): return B.repl(f,MID)
def goals():
    local=A('(>= N 1)',valid('u'),B.invariant(),local_rel())
    # A concrete two-core witness avoids quantified model search for this
    # positive local example; the universal induction remains unchanged.
    queued={k:M.const(t,'false' if t=='(Array Int Bool)' else '0')
            for k,t in B.F.items() if t.startswith('(Array')}
    for k in ('rqW','pending','share','busy'):
        queued[k]=store(queued[k],'0','true')
    queued['mode']=store(queued['mode'],'0','1')
    queued['op']=store(queued['op'],'0','2')
    queued.update({k:NONE for k in ('owner','tx','hold')})
    queued.update({k:'0' for k in ('phase','kind','latest','mem','rr')})
    witness=A(*(eq(k,v) for k,v in queued.items()))
    out={
       'local/idle_boundary_eviction_inductive':(A(local,neg(B.nxt(B.invariant()))),'unsat'),
       'local/progress_projection_unchanged':(A(local,neg(A(*(eq(v,R.project(True)[k]) for k,v in R.project().items())))),'unsat'),
       'local/owner_writeback':(A(local,eq('owner','u'),neg(A(eq('owner_n',NONE),eq('mem_n','latest')))),'unsat'),
       'local/invalidates_requested_copy':(A(local,neg(eq(sel('mode_n','u'),'0'))),'unsat'),
       'local/memory_monotone':(A(local,'(< mem_n mem)'),'unsat'),
       'local/wt_currency':(A(local,eq('mem','latest'),neg(eq('mem_n','latest_n'))),'unsat'),
       'local/queued_demand_and_eviction_coexist':(A(local,'(= N 2)','(= u 0)',witness,sel('rqW','u'),eq(sel('mode','u'),'1')),'sat'),
    }
    pre=A(W.preconditions(),S.program_context())
    ctx=A(pre,einv(),einv('ell'),M.cpu_inv(),M.at(B.invariant(),'x'),M.at(B.invariant(),'ell'),prelude())
    out['initial_eviction_interface']=(A(pre,initial(),neg(einv('ell'))),'unsat')
    out['mid_projection_other_line']=(A(ctx,neg(eq('ell','x')),neg(A(*(eq(v,atmid(v)) for v in M.project('ell').values())))),'unsat')
    # Pointwise projection of the explicit intermediate state to the
    # local eviction macro, not a new hand-written state transition.
    patch=local_patch(e('core'))
    out['mid_projection_affected_line']=(A(ctx,serve(),neg(A(*(eq(atmid(v),M.at(patch.get(k,k),'x')) for k,v in M.project('x').items())))),'unsat')
    out['mid_no_service_frames']=(A(ctx,neg(serve()),neg(A(*(eq(k,m) for k,m in MID.items())))),'unsat')
    out['mid_core_fields_unchanged']=(A(ctx,neg(A(*(eq(M.g(k),atmid(M.g(k))) for k in M.CPU)))),'unsat')
    out['mid_memory_monotone']=(A(ctx,f'(< {atmid(sel("g_mem","x"))} {sel("g_mem","x")})'),'unsat')
    out['mid_hierarchy_row_update']=(A(ctx,serve(),neg(eq(atmid(H.row('x')),H.push(H.row('x'),'0',atmid(sel('g_mem','x')))))),'unsat')
    out['mid_hierarchy_other_line']=(A(ctx,neg(eq('ell','x')),neg(eq(atmid(H.row('ell')),H.row('ell')))),'unsat')
    out['mid_payload_reference_preserved']=(A(ctx,W.meminv('ell'),neg(atmid(W.meminv('ell')))),'unsat')
    out['mid_frontend_invariant_preserved']=(A(ctx,I.inv('c'),S.inv('c'),W.cpuinv('c'),
        neg(atmid(A(I.inv('c'),S.inv('c'),W.cpuinv('c'))))),'unsat')
    # Explicitly verify the abstract projection at both affected and
    # unaffected lines; the old directory action then consumes exactly
    # the same abstract actor tick from the same abstract pre-state.
    proj={k:M.at(v,'ell') for k,v in R.project().items()}
    out['mid_progress_projection_global']=(A(ctx,neg(A(*(eq(v,atmid(v)) for v in proj.values())))),'unsat')
    for directory in (False,True):
        t=A(pre,einv(),einv('ell'),effects(directory))
        key='directory' if directory else 'other_actor'
        out[key+'/interface_induction']=(A(t,neg(einv('ell',True))),'unsat')
        out[key+'/other_line_interface_frames']=(A(t,neg(eq('x','ell')),neg(A(*(eq(e(k[2:],'ell'),e(k[2:],'ell',True)) for k in EF)))),'unsat')
        service=A(eq('ell','x'),serve()) if directory else 'false'
        out[key+'/pending_offer_persists']=(A(t,e('pending','ell'),neg(service),
          neg(A(e('pending','ell',True),eq(e('core','ell'),e('core','ell',True)),eq(e('ticket','ell'),e('ticket','ell',True))))),'unsat')
    t=A(pre,einv(),effects(True))
    out['directory/persistent_offer_captured']=(A(t,capture(),neg(A(e('pending',n=True),eq(e('core',n=True),'ev_core'),eq(e('ticket',n=True),e('next'))))),'unsat')
    out['directory/idle_offer_must_finish']=(A(t,serve(),neg(A(neg(e('pending',n=True)),eq(e('done',n=True),e('ticket'))))),'unsat')
    # Only two classes of old directory action are enabled after an
    # idle prelude: start or idle. Neither can restore the evicted copy.
    for name in W.CASES:
        if not isdir(name): continue
        for variant in S.variants(name):
            T=rule(name,variant)
            base=A(ctx,T)
            out[name+'/service_invalidates_requested_copy']=(A(base,serve(),neg(eq(sel(sel('g_mode_n','x'),e('core')),'0'))),'unsat')
            out[name+'/service_does_not_consume_extra_actor_tick']=(A(pre,einv(),rule(name,variant,True),
                 neg(W.seen('0','x','0','0','_mark'))),'unsat')
            out[name+'/service_actor_was_unseen']=(A(pre,einv(),rule(name,variant,True),
                 W.seen('0','x','0','0')),'unsat')
    out['hierarchy_frames_eviction_offers']=(A(pre,flush(),neg(effects(False))),'unsat')
    return out
def active_goals():
    # Independent progress proof for the residual active transaction.
    # Its phase rank is 1..7; the original abstract actor rules are used
    # verbatim, not a surrogate scheduler.
    pre=A('(>= N 1)',valid('u'),valid('c'),valid('j'),'(<= 0 actor)','(<= actor 2)',
          P.inv(P.S),O(eq('victim_owner',NONE),valid('victim_owner')),
          imp(valid('victim_owner'),neg(sel('victims','victim_owner'))))
    active=neg(eq('ph','0')); still=neg(eq('ph_n','0'))
    r=P.stage(P.S); rn=P.stage(P.SN)
    need=P.need(P.S,'actor','j'); nn=P.need(P.SN,'actor','j')
    out={'active/range':(A(pre,active,neg(A(f'(<= 1 {r})',f'(<= {r} 7)'))),'unsat'),
         'active/some_actor_needed':(A(pre,active,neg(O(P.need(P.S,'0','0'),
             M.exists('k',valid('k'),O(P.need(P.S,'1','k'),P.need(P.S,'2','k')))))),'unsat')}
    for name,kind,guard,patch in P.rules(P.S):
        t=A(pre,active,guard,*(eq(P.SN[k],patch.get(k,k)) for k in P.FIELDS))
        both=A(t,still); same=A(both,eq(r,rn))
        selected=A(eq('actor',kind),O(eq(kind,'0'),eq('j','u')))
        out['active/'+name+'/rank_nonincrease']=(A(both,f'(> {rn} {r})'),'unsat')
        out['active/'+name+'/no_new_need']=(A(same,neg(need),nn),'unsat')
        out['active/'+name+'/selected_discharge']=(A(same,selected,need,nn),'unsat')
        out['active/'+name+'/departure_is_release']=(A(t,neg(still),'false' if name=='release' else 'true'),'unsat')
    return out
def run(output,timeout):
    out=Path(output);out.mkdir(parents=True,exist_ok=True);results=[]
    for name,(goal,expected) in (goals()|active_goals()).items():
        d=B.declarations() if name.startswith('local/') else P.declarations() if name.startswith('active/') else declarations('/service_does_not_consume' in name or '/service_actor' in name)
        script=f'(set-option :timeout {timeout})\n'+d+f'\n(assert {goal})\n(check-sat)\n'
        p=out/(name+'.smt2');p.parent.mkdir(parents=True,exist_ok=True);p.write_text(script)
        print('checking',name,flush=True);status,version=z3_eval(script);p.with_suffix('.stdout').write_text(status+'\n')
        results.append(dict(name=name,status=status,expected=expected,passed=status==expected,sha256=hashlib.sha256(script.encode()).hexdigest()))
        if status!=expected: print('FAILED',name,status,expected,flush=True)
    report=dict(passed=all(r['passed'] for r in results),checks=results,solver=version,scope='Persistent eviction service at idle transaction boundary, atomic directory prelude, residual active transaction rank')
    (out/'summary.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(dict(passed=report['passed'],checks=len(results),solver=version)),flush=True);return report
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--output-dir',type=Path,required=True);p.add_argument('--timeout-ms',type=int,default=10000);args=p.parse_args();raise SystemExit(0 if run(args.output_dir,args.timeout_ms)['passed'] else 1)
