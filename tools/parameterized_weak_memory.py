"""TSO/PSO architectural store-buffer refinement of the symbolic controller.

The existing backend and hierarchy execute actual scheduled transitions.
Architectural stores retire into a bounded per-core buffer. TSO publishes FIFO;
PSO may publish the oldest store to a selected address, with bounded bypass.
Loads forward from the youngest buffered store, otherwise use the coherence
backend. Fences and CAS require an empty buffer. This is an operational
read/write/fence/CAS fragment, not an ISA or speculative-execution model.
"""
import argparse,json,hashlib
from pathlib import Path
import parameterized_line as B
import parameterized_multiline as M
import parameterized_hierarchy as H
from parameterized_progress import A,O,neg,eq,imp,ite,sel,store,valid,z3_eval,ZERO

AI='(Array Int Int)'
AB='(Array Int Bool)'
AA='(Array Int (Array Int Int))'
CF={'len':AI,'addr':AA,'data':AA,'slot':AI,'skip':AI,'allow':AB,
    'expected':AI,'new':AI,'result':AI,'success':AB}
WF={**{'w_'+k:t for k,t in CF.items()},'w_payload':AA,'w_ref':AI}
def w(k,n=False): return 'w_'+k+('_n' if n else '')
def f(k,c='u',n=False): return sel(w(k,n),c)
def at(k,j,c='u',n=False): return sel(f(k,c,n),j)
def b(c='u',n=False): return M.cpu('busy',c,n)
def op(c='u',n=False): return M.cpu('op',c,n)
def target(c='u',n=False): return M.cpu('target',c,n)
def live(j,c='u',n=False): return A(f'(<= 0 {j})',f'(< {j} {f("len",c,n)})')
def first(j,c='u',n=False):
    return A(live(j,c,n),M.forall('qi',A(live('qi',c,n),f'(< qi {j})'),neg(eq(at('addr','qi',c,n),at('addr',j,c,n)))))
def no_match(addr,c='u',n=False):
    return M.forall('qi',live('qi',c,n),neg(eq(at('addr','qi',c,n),addr)))
def youngest(j,addr,c='u',n=False):
    return A(live(j,c,n),eq(at('addr',j,c,n),addr),
             M.forall('qi',A(live('qi',c,n),f'(> qi {j})'),neg(eq(at('addr','qi',c,n),addr))))
def selectable(j,c='u',n=False):
    return A(first(j,c,n),O(eq(j,'0'),A('pso',f'(< {f("skip",c,n)} K)')))
def cpuinv(c='u',n=False):
    length=f('len',c,n); skip=f('skip',c,n); slot=f('slot',c,n); busy=b(c,n); operation=op(c,n)
    return A(f'(<= 0 {length})',f'(<= {length} Q)',f'(<= 0 {skip})',f'(<= {skip} K)',
        imp(neg('pso'),eq(skip,'0')),
        M.forall('qi',live('qi',c,n),M.line(at('addr','qi',c,n))),
        imp(A(busy,eq(operation,'2')),A(selectable(slot,c,n),eq(at('addr',slot,c,n),target(c,n)))),
        imp(A(busy,eq(operation,'3')),eq(length,'0')),
        imp(A(busy,eq(operation,'1')),no_match(target(c,n),c,n)))
def value(l,version,n=False): return sel(sel(w('payload',n),l),version)
def latest(l,n=False): return sel(M.g('latest',n),l)
def mem(l,n=False): return value(l,latest(l,n),n)
def meminv(l,n=False): return eq(sel(w('ref',n),l),mem(l,n))
def initial():
    return A(H.initial(),*(eq(w(k),M.const(t,M.const(AI,'0') if t==AA else 'true' if k=='allow' else 'false' if t==AB else '0')) for k,t in CF.items()),
        eq(w('payload'),M.const(AA,M.const(AI,'0'))),eq(w('ref'),M.const(AI,'0')))
def setc(k,v,c='u'): return store(w(k),c,v)
def put(k,j,v): return setc(k,store(f(k),j,v))
def pop(k,j):
    # Compact the live prefix while preserving order, and retain the
    # unconstrained tail outside the new live prefix.
    return setc(k,M.lam('bi',ite(A(f'(<= {j} bi)',f'(< bi (- {f("len")} 1))'),at(k,'(+ bi 1)'),at(k,'bi'))))
def optional(): return O(b(),eq(f('len'),'0'),f('allow'))
def input_ok(): return A(optional(),O(neg(b()),eq(op(),'2')))
def spend(): return setc('allow',ite(A(neg(b()),f'(> {f("len")} 0)'),'false',f('allow')))
def publish(v):
    return {w('payload'):store(w('payload'),'x',store(sel(w('payload'),'x'),f'(+ {latest("x")} 1)',v)),
            w('ref'):store(w('ref'),'x',v)}
def readvalue(): return value('x',sel(sel('g_val','x'),'u'))
def comparison(): return eq(readvalue(),f('expected'))
def cases():
    # name, actual existing backend opcode, extra guard, explicit frontend patch
    for name in M.NAMES:
        if name not in ('issue','complete_read','complete_write','complete_cas_fail','cpu_idle'):
            yield 'backend_'+name,name,'true',{}
    yield 'drain_issue','issue',A(eq('newop','2'),selectable('idx'),eq('x',at('addr','idx'))),{w('slot'):setc('slot','idx')}
    yield 'load_issue','issue',A(eq('newop','1'),eq('x','input_addr'),optional(),no_match('x')),{w('allow'):spend()}
    yield 'cas_issue','issue',A(eq('newop','3'),eq('x','input_addr'),eq(f('len'),'0')),{w('expected'):setc('expected','input_expected'),w('new'):setc('new','input_data')}
    slot=f('slot')
    yield 'store_publish','complete_write',eq(op(),'2'),{
        w('len'):setc('len',f'(- {f("len")} 1)'),w('addr'):pop('addr',slot),w('data'):pop('data',slot),
        w('skip'):setc('skip',ite(eq(slot,'0'),'0',f'(+ {f("skip")} 1)')),w('allow'):setc('allow','true'),
        **publish(at('data',slot))}
    yield 'load_complete','complete_read',eq(op(),'1'),{w('result'):setc('result',readvalue())}
    yield 'cas_success','complete_write',A(eq(op(),'3'),comparison()),{w('result'):setc('result',readvalue()),w('success'):setc('success','true'),**publish(f('new'))}
    yield 'cas_failure','complete_cas_fail',A(eq(op(),'3'),neg(comparison())),{w('result'):setc('result',readvalue()),w('success'):setc('success','false')}
    yield 'enqueue','cpu_idle',A(input_ok(),f'(< {f("len")} Q)',M.line('input_addr')),{
        w('len'):setc('len',f'(+ {f("len")} 1)'),w('addr'):put('addr',f('len'),'input_addr'),
        w('data'):put('data',f('len'),'input_data'),w('allow'):spend()}
    yield 'forward_load','cpu_idle',A(input_ok(),M.line('input_addr'),youngest('idx','input_addr')),{w('result'):setc('result',at('data','idx')),w('allow'):spend()}
    yield 'fence','cpu_idle',A(neg(b()),eq(f('len'),'0')),{}
    yield 'frontend_idle','cpu_idle',optional(),{}

# An idle CPU with a nonempty buffer may idle once, but must spend credit.
CASES={n:(base,guard,({**patch,w('allow'):spend()} if n=='frontend_idle' else patch)) for n,base,guard,patch in cases()}
def patchrel(patch):
    return A(*(eq(k+'_n',patch.get(k,k)) for k in WF))
# A combined round visits each backend actor AND each backing-link actor.
# It is impossible to run unbounded hierarchy-only stutters inside a round.
CT={**M.CT,'hs':'(Array Int (Array Int Bool))'}
def actor_valid(k,l,c,h):
    return O(A(M.actor_valid(k,l,c),eq(h,'0')),A(eq(k,'3'),M.line(l),eq(c,'0'),H.link(h)))
def seen(k,l,c,h,s=''):
    return ite(eq(k,'3'),sel(sel('hs'+s,l),h),M.seen(k,l,c,s))
def all_seen(s=''):
    return A(M.all_seen(s),M.forall('hl',M.line('hl'),M.forall('hh',H.link('hh'),sel(sel('hs'+s,'hl'),'hh'))))
def zero(k):
    return M.const(CT[k],ZERO) if k in ('sn','hs') else ZERO
def clock():
    k,l,c,h='kind','actor_line','actor_core','actor_h'
    patches={'sd':ite(eq(k,'0'),store('sd',l,'true'),'sd'),
             'sn':ite(eq(k,'1'),store('sn',l,store(sel('sn',l),c,'true')),'sn'),
             'sc':ite(eq(k,'2'),store('sc',c,'true'),'sc'),
             'hs':ite(eq(k,'3'),store('hs',l,store(sel('hs',l),h,'true')),'hs')}
    mark=A(*(eq(a+'_mark',v) for a,v in patches.items()))
    return A(actor_valid(k,l,c,h),neg(seen(k,l,c,h)),mark,
             *(eq(a+'_n',ite(all_seen('_mark'),zero(a),a+'_mark')) for a in CT))
def actor_for(base):
    return ('0','x','0','0') if base in M.DIR+['dir_idle'] else ('1','x','u','0') if base in M.NET+['net_idle'] else ('2','0','u','0')
def schedule(actor):
    return A(*(eq(k,v) for k,v in zip(('kind','actor_line','actor_core','actor_h'),actor)),clock())
def rule(name,scheduled=False):
    base,guard,patch=CASES[name]
    clocks=schedule(actor_for(base)) if scheduled else 'true'
    return A(M.line('x'),valid('u'),H.backend(base),guard,patchrel(patch),clocks)
def hierarchy_tick(scheduled=False):
    clocks=schedule(('3','x','0','h')) if scheduled else 'true'
    return A(H.flush(),patchrel({}),clocks)
def transition():
    return O(*(rule(n,True) for n in CASES),hierarchy_tick(True))
def full_initial():
    return A(initial(),*(eq(k,zero(k)) for k in CT))
def clock_goals():
    a=('kind','actor_line','actor_core','actor_h')
    p=('akind','al','ac','ah')
    pre=A('(>= N 1)','(>= L 1)','(>= D 1)',actor_valid(*a),actor_valid(*p))
    old=seen(*p); mark=seen(*p,'_mark'); after=seen(*p,'_n')
    picked=A(*(eq(x,y) for x,y in zip(a,p)))
    T=clock(); reset=all_seen('_mark')
    out={'clock/initial_unseen':A(pre,*(eq(k,zero(k)) for k in CT),old),
         'clock/marks_exact_actor':A(pre,T,neg(eq(mark,O(old,picked)))),
         'clock/no_duplicate_tick':A(pre,T,picked,old),
         'clock/reset_only_when_all_visited':A(pre,T,reset,neg(mark)),
         'clock/mark_persists_without_reset':A(pre,T,neg(reset),neg(eq(after,mark))),
         'clock/reset_clears_all':A(pre,T,reset,after),
         'clock/no_full_mask_between_ticks':A(pre,T,all_seen('_n')),
         'clock/unseen_actor_exists':A(pre,neg(all_seen()),neg(
             '(exists ((kk Int) (ll Int) (cc Int) (hh Int)) '+A(actor_valid('kk','ll','cc','hh'),neg(seen('kk','ll','cc','hh')))+')')),
         'clock/round_covers_backend_and_hierarchy':A(pre,reset,neg(mark))}
    # The actual scheduled rules use this same clock, not an independent
    # auxiliary clock that could select a different actor.
    for name,(base,_,_) in CASES.items():
        actor=actor_for(base)
        step=rule(name,True)
        out['clock/'+name+'/actual_actor_marked']=A(pre,step,neg(seen(*actor,'_mark')))
        out['clock/'+name+'/actual_actor_was_unseen']=A(pre,step,seen(*actor))
    actor=('3','x','0','h')
    out['clock/hierarchy_actual_actor_marked']=A(pre,hierarchy_tick(True),neg(seen(*actor,'_mark')))
    out['clock/hierarchy_actual_actor_was_unseen']=A(pre,hierarchy_tick(True),seen(*actor))
    return {k:(v,'unsat') for k,v in out.items()}
def declarations(scheduled=False):
    extra=([f'(declare-const {k} Int)' for k in ('actor_h','ah')]+[f'(declare-const hs{s} {CT["hs"]})' for s in ('','_mark','_n')]) if scheduled else []
    return H.declarations(scheduled)+'\n'+'\n'.join(extra+['(declare-const Q Int)','(declare-const K Int)','(declare-const pso Bool)',
        '(declare-const idx Int)','(declare-const input_addr Int)','(declare-const input_data Int)','(declare-const input_expected Int)',
        '(declare-const pos Int)','(declare-const probe Int)']+[f'(declare-const {k}{s} {t})' for k,t in WF.items() for s in ('','_n')])
def global_inv(n=False):
    return A(M.invariant(n),H.hierarchy_inv(n),M.forall('cc',valid('cc'),cpuinv('cc',n)),M.forall('ln',M.line('ln'),meminv('ln',n)))
def cpu_contract(base):
    # Consequences of the actual backend transition, verified separately.
    updates={}
    if base=='issue': updates={'busy':store('g_busy','u','true'),'op':store('g_op','u','newop'),'target':store('g_target','u','x')}
    elif base.startswith('complete_'): updates={'busy':store('g_busy','u','false'),'op':store('g_op','u','0')}
    return A(*(eq(M.g(k,True),updates.get(k,M.g(k))) for k in M.CPU))
def latest_contract(base):
    return eq('g_latest_n',store('g_latest','x',f'(+ {latest("x")} 1)') if base=='complete_write' else 'g_latest')
def preconditions():
    return A('(>= N 1)','(>= L 1)','(>= D 1)','(>= Q 1)','(>= K 0)',valid('u'),valid('c'),M.line('x'),M.line('ell'))
def local_cpu_guard(base):
    # Only the CPU guard facts needed by the buffer induction. They are
    # checked as implications of the actual guarded transition below.
    if base=='issue': return A(neg(b()),B.is_('newop',1,2,3))
    if base.startswith('complete_'):
        kind=eq(op(),'1') if base=='complete_read' else eq(op(),'3') if base=='complete_cas_fail' else B.is_(op(),2,3)
        return A(b(),kind,eq(target(),'x'))
    if base=='cpu_idle': return eq(target(),'x')
    return 'true'
def goals():
    pre=preconditions(); ctx=A(pre,M.cpu_inv(),cpuinv('u'),cpuinv('c'),meminv('x'),meminv('ell'))
    out={'initial_cpu_buffer':(A(pre,initial(),neg(cpuinv('c'))),'unsat'),
         'initial_memory':(A(pre,initial(),neg(meminv('ell'))),'unsat'),
         'initial_nonvacuity':(A(pre,initial()),'sat')}
    # Each actual backend rule supplies the exact CPU and latest-token
    # effects used in the frontend induction; check the implication.
    for base in M.NAMES:
        actual=M.global_rule(base)[1]
        out[base+'/backend_contract']=(A(pre,actual,neg(A(cpu_contract(base),latest_contract(base),local_cpu_guard(base)))),'unsat')
    for name,(base,guard,patch) in CASES.items():
        # Stronger than checking a single trace: arbitrary acting and
        # observed cores, arbitrary sizes, explicit frame and update.
        t=A(cpu_contract(base),latest_contract(base),local_cpu_guard(base),guard,patchrel(patch))
        basectx=A(ctx,t)
        out[name+'/buffer_induction']=(A(basectx,neg(cpuinv('c',True))),'unsat')
        out[name+'/memory_refinement']=(A(basectx,neg(meminv('ell',True))),'unsat')
        # If the buffer head is not published, existing queued entries
        # cannot disappear except at the chosen publication slot.
        if name=='enqueue':
            out[name+'/append_preserves_existing']=(A(basectx,live('probe'),neg(A(eq(at('addr','probe'),at('addr','probe',n=True)),eq(at('data','probe'),at('data','probe',n=True))))),'unsat')
        if name=='store_publish':
            j=f('slot'); dst=ite(f'(< probe {j})','probe','(- probe 1)')
            out[name+'/compaction_preserves_order_and_values']=(A(basectx,live('probe'),neg(eq('probe',j)),neg(A(live(dst,n=True),eq(at('addr','probe'),at('addr',dst,n=True)),eq(at('data','probe'),at('data',dst,n=True))))),'unsat')
            out[name+'/publishes_buffered_value']=(A(basectx,neg(eq(sel(w('ref',True),'x'),at('data',j)))),'unsat')
    # These are the external memory-model rules, independently stated.
    _,_,p=CASES['store_publish']
    commit=A(ctx,cpu_contract('complete_write'),latest_contract('complete_write'),local_cpu_guard('complete_write'),eq(op(),'2'),patchrel(p))
    j=f('slot')
    out['tso_fifo_publication']=(A(commit,neg('pso'),neg(eq(j,'0'))),'unsat')
    out['pso_per_address_fifo_publication']=(A(commit,'pso',live('probe'),f'(< probe {j})',eq(at('addr','probe'),'x')),'unsat')
    out['pso_bypass_is_bounded']=(A(commit,f'(> {j} 0)',f'(>= {f("skip")} K)'),'unsat')
    # Old read/CAS guards imply coherent version; use the full line invariant.
    for base in ('complete_read','complete_write','complete_cas_fail'):
        actual=M.global_rule(base)[1]
        out[base+'/coherent_read_or_cas_token']=(A(pre,M.at(B.invariant(),'x'),actual,neg(eq(sel(sel('g_val','x'),'u'),latest('x')))),'unsat')
    fwd=A(ctx,CASES['forward_load'][1],patchrel(CASES['forward_load'][2]))
    out['forward_returns_youngest_value']=(A(fwd,neg(eq(f('result',n=True),at('data','idx')))),'unsat')
    out['forward_no_younger_same_address']=(A(fwd,live('probe'),f'(> probe idx)',eq(at('addr','probe'),'input_addr')),'unsat')
    out['load_issue_no_buffered_match']=(A(ctx,CASES['load_issue'][1],live('probe'),eq(at('addr','probe'),'x')),'unsat')
    for name in ('cas_issue','fence'):
        out[name+'/empty_buffer']=(A(ctx,CASES[name][1],f'(> {f("len")} 0)'),'unsat')
    # Committed data and the reference memory agree; correct return values.
    for name in ('load_complete','cas_success','cas_failure'):
        base,guard,patch=CASES[name]
        t=A(ctx,local_cpu_guard(base),guard,patchrel(patch),eq(sel(sel('g_val','x'),'u'),latest('x')))
        out[name+'/returns_current_memory']=(A(t,neg(eq(f('result',n=True),sel(w('ref'),'x')))),'unsat')
        if name.startswith('cas_'):
            expected=eq(sel(w('ref'),'x'),f('expected'))
            out[name+'/compare_semantics']=(A(t,neg(eq(f('success',n=True),expected))),'unsat')
    # Progress: a mandatory old CPU operation is never dropped. The only
    # split is store/CAS success/failure; CAS comparison is exhaustive.
    out['complete_write_or_cas_coverage']=(A(pre,local_cpu_guard('complete_write'),neg(O(eq(op(),'2'),A(eq(op(),'3'),comparison()),A(eq(op(),'3'),neg(comparison()))))),'unsat')
    out['forced_drain_head_available']=(A(ctx,neg(b()),f'(> {f("len")} 0)',neg(f('allow')),neg(A(selectable('0'),M.line(at('addr','0'))))),'unsat')
    for name in ('enqueue','forward_load','load_issue','frontend_idle'):
        base,guard,patch=CASES[name]
        out[name+'/idle_nonempty_spends_credit']=(A(ctx,neg(b()),f'(> {f("len")} 0)',guard,patchrel(patch),f('allow',n=True)),'unsat')
    # Bypass budget rank: track a particular accepted store by its current
    # position. Any other publication either removes an older entry or
    # spends a bypass credit. This check has symbolic Q and K.
    r=lambda p,s:f'(+ (* (+ K 1) {p}) (- K {s}))'
    rn=r(ite(f'(< {j} pos)','(- pos 1)','pos'),f('skip',n=True))
    # Isolate nonlinear arithmetic from the unrelated quantified array
    # hypotheses: these scalar bounds are explicit conjuncts of cpuinv/live.
    scalar=A('(>= Q 1)','(>= K 0)',f'(<= 0 {f("len")})',f'(<= {f("len")} Q)',
             f'(<= 0 {f("skip")})',f'(<= {f("skip")} K)',live('pos'))
    out['store_rank_range']=(A(scalar,neg(A(f'(<= 0 {r("pos",f("skip"))})',f'(< {r("pos",f("skip"))} (* Q (+ K 1)))'))),'unsat')
    out['other_publication_strictly_decreases_store_rank']=(A(commit,live('pos'),neg(eq('pos',j)),f'(>= {rn} {r("pos",f("skip"))})'),'unsat')
    for name,(base,guard,patch) in CASES.items():
        if name=='store_publish': continue
        t=A(ctx,cpu_contract(base),local_cpu_guard(base),guard,patchrel(patch))
        out[name+'/no_publication_preserves_store_rank']=(A(t,live('pos'),neg(A(eq(f('skip'),f('skip',n=True)),live('pos',n=True),eq(at('addr','pos'),at('addr','pos',n=True)),eq(at('data','pos'),at('data','pos',n=True))))),'unsat')
    # Exact connection to the original managed CPU guards. CAS comparison
    # only splits the same enabled write permission into success/failure.
    cw=M.global_rule('complete_write')[0]; cf=M.global_rule('complete_cas_fail')[0]
    out['cas_write_guard_covers_failure_branch']=(A(pre,cw,eq(op(),'3'),neg(comparison()),neg(cf)),'unsat')
    out['cas_failure_guard_covers_success_branch']=(A(pre,cf,comparison(),neg(cw)),'unsat')
    # If a buffer is nonempty the head is a constructive eligible backend
    # issue regardless of the memory model or bypass budget.
    head={'x':at('addr','0'),'idx':'0','newop':'2'}
    headguard=A(B.repl(M.global_rule('issue')[0],{k:v for k,v in head.items() if k!='idx'}),B.repl(CASES['drain_issue'][1],head))
    out['forced_drain_actual_issue_available']=(A(ctx,neg(b()),f'(> {f("len")} 0)',neg(headguard)),'unsat')
    for name in ('enqueue','forward_load','load_issue','cas_issue','fence'):
        base,guard,patch=CASES[name]
        out[name+'/no_overtaking_issued_read_or_cas']=(A(ctx,local_cpu_guard(base),guard,b(),B.is_(op(),1,3)),'unsat')
    out['load_complete_has_no_buffered_match']=(A(ctx,b(),eq(op(),'1'),neg(no_match(target()))),'unsat')
    # Every full actual rule includes the same raw backend step and retains
    # its CPU/version effects, even for a WT L1 write.
    for name,(base,_,_) in CASES.items():
        out[name+'/actual_combined_contract']=(A(pre,rule(name),neg(A(cpu_contract(base),latest_contract(base),local_cpu_guard(base)))),'unsat')
    # Nonvacuity / distinguish the allowed reorderings. A PSO selection of
    # second store to a different address is possible; same-address is not.
    demo=A(pre,cpuinv(),neg(b()),eq(f('len'),'2'),eq('Q','2'),eq('K','1'),eq(f('skip'),'0'),eq('L','2'),
        eq(at('addr','0'),'0'),eq(at('addr','1'),'1'))
    out['pso_nonfifo_selection_witness']=(A(demo,'pso',selectable('1')),'sat')
    out['tso_nonfifo_selection_rejected']=(A(demo,neg('pso'),selectable('1')),'unsat')
    out['pso_same_address_reordering_rejected']=(A(pre,cpuinv(),eq(f('len'),'2'),'pso',eq(at('addr','0'),at('addr','1')),selectable('1')),'unsat')
    # Hierarchy-only transitions are invisible to the memory model and
    # to the prior scheduled coherence backend.
    out['hierarchy_flush_frames_frontend']=(A(pre,hierarchy_tick(),neg(A(*(eq(k+'_n',k) for k in WF)))),'unsat')
    return out
def run(output,timeout):
    out=Path(output);out.mkdir(parents=True,exist_ok=True);results=[]
    for name,(goal,expected) in (goals()|clock_goals()).items():
        script=f'(set-option :timeout {timeout})\n'+declarations(name.startswith('clock/'))+f'\n(assert {goal})\n(check-sat)\n'
        path=out/(name+'.smt2');path.parent.mkdir(parents=True,exist_ok=True);path.write_text(script);print('checking',name,flush=True);status,version=z3_eval(script);path.with_suffix('.stdout').write_text(status+'\n')
        results.append(dict(name=name,status=status,expected=expected,passed=status==expected,sha256=hashlib.sha256(script.encode()).hexdigest()))
        if status!=expected: print(name,status,expected,flush=True)
    report=dict(passed=all(x['passed'] for x in results),checks=results,solver=version,scope='Symbolic N,L,D,Q,K TSO/PSO operational fragment over version-token controller with WB/WT hierarchy');(out/'summary.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(dict(passed=report['passed'],checks=len(results),solver=version)),flush=True);return report
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--output-dir',type=Path,required=True);p.add_argument('--timeout-ms',type=int,default=10000);args=p.parse_args();raise SystemExit(0 if run(args.output_dir,args.timeout_ms)['passed'] else 1)
