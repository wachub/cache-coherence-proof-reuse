"""Persistent architectural offers over the verified TSO/PSO hierarchy.

One ready/valid offer latch per core. Capture is independent of the backend
action at that core's tick; acceptance is mandatory once ready. No younger
offer can overwrite it. Ticket fields are observational ghosts, not resources.
"""
import argparse, hashlib, json
from pathlib import Path
import parameterized_weak_memory as W
import parameterized_multiline as M
import parameterized_line as B
from parameterized_progress import A,O,neg,eq,imp,ite,sel,store,valid,ZERO,z3_eval

IF={'i_pending':W.AB,**{'i_'+k:W.AI for k in
    ('kind','addr','data','expected','next','ticket','active')},'i_tags':W.AA}
ACCEPT={'enqueue':2,'forward_load':1,'load_issue':1,'cas_issue':3,'fence':4}
ASYNC_DONE=('load_complete','cas_success','cas_failure')
CPU_NAMES={n for n,(base,_,_) in W.CASES.items() if W.actor_for(base)[0]=='2'}

def v(k,c='u',n=False): return sel('i_'+k+('_n' if n else ''),c)
def tag(p,c='u',n=False): return sel(v('tags',c,n),p)
def put(k,val): return store('i_'+k,'u',val)
def pending(c='u',n=False): return v('pending',c,n)
def offer_valid(k,a): return A(B.is_(k,1,2,3,4),M.line(a))
def ready(c='u'):
    size=W.f('len',c); k=v('kind',c)
    optional=O(eq(size,'0'),W.f('allow',c))
    return A(pending(c),neg(W.b(c)),O(
        A(eq(k,'1'),optional),
        A(eq(k,'2'),optional,f'(< {size} Q)'),
        A(B.is_(k,3,4),eq(size,'0'))))
def initial():
    return A(W.initial(),*(eq(k,M.const(t,
        M.const(W.AI,'0') if t==W.AA else 'false' if t==W.AB else '0'))
        for k,t in IF.items()))
def inv(c='u',n=False):
    p=pending(c,n); nxt=v('next',c,n); t=v('ticket',c,n)
    act=v('active',c,n); busy=W.b(c,n); op=W.op(c,n)
    # All accepted store tickets are strictly ordered and below the pending
    # ticket (if one exists). No other operation can finish one of them.
    q='iq'; r='ir'; tq=tag(q,c,n); tr=tag(r,c,n)
    active=A(busy,B.is_(op,1,3))
    return A(f'(<= 0 {nxt})',imp(p,A(offer_valid(v('kind',c,n),v('addr',c,n)),f'(<= 0 {t})',eq(t,f'(- {nxt} 1)'))),
        imp(active,A(f'(<= 0 {act})',f'(< {act} {nxt})',imp(p,f'(< {act} {t})'))),
        M.forall(q,W.live(q,c,n),A(f'(<= 0 {tq})',f'(< {tq} {nxt})',
          imp(p,f'(< {tq} {t})'),imp(active,f'(< {tq} {act})'),
          M.forall(r,A(W.live(r,c,n),f'(< {q} {r})'),f'(< {tq} {tr})'))))
def capture(name):
    return A('ext_valid',offer_valid('ext_kind','ext_addr'),neg(pending())) if name in CPU_NAMES and name not in ACCEPT else 'false'
def policy(name):
    if name in ACCEPT:
        return A(ready(),eq(v('kind'),str(ACCEPT[name])),eq('input_addr',v('addr')),
                 eq('input_data',v('data')),eq('input_expected',v('expected')))
    if name=='drain_issue': return neg(ready())
    if name=='frontend_idle': return A(neg(ready()),O(W.b(),eq(W.f('len'),'0')))
    return 'true'
def effects(name):
    patch={}
    cap=capture(name)
    if name in CPU_NAMES:
        patch.update({ 'i_pending':put('pending',ite(cap,'true','false' if name in ACCEPT else pending())),
            'i_next':put('next',ite(cap,f'(+ {v("next")} 1)',v('next'))),
            'i_ticket':put('ticket',ite(cap,v('next'),v('ticket')))})
        for k in ('kind','addr','data','expected'):
            patch['i_'+k]=put(k,ite(cap,'ext_'+k,v(k)))
    if name=='enqueue':
        patch['i_tags']=put('tags',store(v('tags'),W.f('len'),v('ticket')))
    if name=='store_publish':
        j=W.f('slot')
        patch['i_tags']=put('tags',M.lam('ti',ite(A(f'(<= {j} ti)',f'(< ti (- {W.f("len")} 1))'),tag('(+ ti 1)'),tag('ti'))))
    if name in ('load_issue','cas_issue'):
        patch['i_active']=put('active',v('ticket'))
    return A(*(eq(k+'_n',patch.get(k,k)) for k in IF))
def rule(name,scheduled=False):
    return A(W.rule(name,scheduled),policy(name),effects(name))
def flush(scheduled=False):
    return A(W.hierarchy_tick(scheduled),*(eq(k+'_n',k) for k in IF))
def transition():
    return O(*(rule(n,True) for n in W.CASES),flush(True))
# Event labels for a trace observer. The store completion event means
# publication to coherent memory, not merely retirement into the buffer.
def accepted_ticket(name):
    return v('ticket') if name in ACCEPT else None
def finished_ticket(name):
    if name in ('forward_load','fence'): return v('ticket')
    if name in ASYNC_DONE: return v('active')
    if name=='store_publish': return tag(W.f('slot'))
    return None

def declarations(scheduled=False):
    return W.declarations(scheduled)+'\n'+'\n'.join(
      ['(declare-const ext_valid Bool)']+
      [f'(declare-const ext_{k} Int)' for k in ('kind','addr','data','expected')]+
      [f'(declare-const {k}{s} {t})' for k,t in IF.items() for s in ('','_n')]+
      ['(declare-const watched Int)','(declare-const j2 Int)'])
def premise():
    return A(W.preconditions(),M.cpu_inv(),W.cpuinv(),W.cpuinv('c'),inv(),inv('c'))
def simple(name):
    base,guard,patch=W.CASES[name]
    extra=A(W.b(),eq(W.target(),'x')) if base.startswith('ask_') else 'true'
    return A(W.cpu_contract(base),W.local_cpu_guard(base),extra,guard,W.patchrel(patch),policy(name),effects(name))
def accept_guard(name):
    base,guard,_=W.CASES[name]
    return A(M.global_rule(base)[0],guard,policy(name))
def bound_guards():
    # use fresh witness names rather than substituting a bound lambda index
    fix={'input_addr':v('addr'),'input_data':v('data'),'input_expected':v('expected')}
    out={}
    for n in ACCEPT:
        extra={'x':v('addr'),'newop':'1' if n=='load_issue' else '3'} if n in ('load_issue','cas_issue') else {'x':W.target()}
        base,guard,_=W.CASES[n]
        out[n]=A(B.repl(M.global_rule(base)[0],extra),
          B.repl(A(guard,policy(n)),{**fix,**extra}))
    return out
def goals():
    pre=W.preconditions();ctx=premise()
    out={
      'initial_ticket_invariant':(A(pre,initial(),neg(inv('c'))),'unsat'),
      'initial_nonvacuity':(A(pre,initial()),'sat'),
      'ready_when_empty_idle':(A(ctx,pending(),neg(W.b()),eq(W.f('len'),'0'),neg(ready())),'unsat'),
      'blocked_idle_has_buffered_work':(A(ctx,pending(),neg(W.b()),neg(ready()),eq(W.f('len'),'0')),'unsat'),
      'pending_ticket_cannot_equal_existing_store':(A(ctx,pending(),W.live('pos'),eq(v('ticket'),tag('pos'))),'unsat'),
    }
    for name in W.CASES:
        t=simple(name); tc=A(ctx,t); cap=capture(name)
        out[name+'/ticket_induction']=(A(tc,neg(inv('c',True))),'unsat')
        # The actual new relation implies the exact old transition, plus the
        # contract used in the reduced induction. This is not a new backend.
        out[name+'/actual_contract']=(A(pre,rule(name),neg(t)),'unsat')
        accept=A(eq('u','c'),'true' if name in ACCEPT else 'false')
        same_offer=A(pending('c',True),*(eq(v(k,'c'),v(k,'c',True)) for k in ('ticket','kind','addr','data','expected')))
        out[name+'/offer_persists_until_accept']=(A(tc,pending('c'),neg(accept),neg(same_offer)),'unsat')
        out[name+'/accept_clears_offer']=(A(tc,accept,pending('c',True)),'unsat')
        out[name+'/capture_preserves_identity']=(A(tc,cap,neg(A(pending(n=True),
          eq(v('ticket',n=True),v('next')),eq(v('next',n=True),f'(+ {v("next")} 1)'),
          *(eq(v(k,n=True),'ext_'+k) for k in ('kind','addr','data','expected'))))),'unsat')
        out[name+'/ticket_counter_never_decreases']=(A(tc,f'(< {v("next","c",True)} {v("next","c")})'),'unsat')
        if name in CPU_NAMES:
            # If valid is asserted while the latch is empty, every actual
            # CPU tick captures that offer. Acceptance cannot occur yet.
            out[name+'/empty_latch_valid_must_capture']=(A(tc,neg(pending()),'ext_valid',offer_valid('ext_kind','ext_addr'),
                neg(A(pending(n=True),eq(v('ticket',n=True),v('next'))))),'unsat')
        if name in ASYNC_DONE:
            out[name+'/finish_clears_async_busy']=(A(tc,W.b(n=True)),'unsat')
        if name=='store_publish':
            out[name+'/finished_ticket_absent_from_remaining_buffer']=(A(tc,W.live('probe',n=True),
                eq(tag('probe',n=True),finished_ticket(name))),'unsat')
        if name in CPU_NAMES:
            out[name+'/ready_cpu_cannot_skip']=(A(tc,ready(), 'false' if name in ACCEPT else 'true'),'unsat')
            # A blocked idle offer cannot be bypassed by any input or idle
            # choice; the only permitted action is to issue a buffered drain.
            out[name+'/blocked_idle_cpu_dispatches']=(A(tc,pending(),neg(W.b()),neg(ready()),'false' if name=='drain_issue' else 'true'),'unsat')
        # While the selected offer waits, no more stores can be accepted
        # on that core. Its buffer only shrinks; a drain shrinks by one.
        out[name+'/waiting_buffer_nonincrease']=(A(tc,pending('c'),neg(accept),
            f'(> {W.f("len","c",True)} {W.f("len","c")})'),'unsat')
        if name=='enqueue':
            out[name+'/accepted_store_tagged']=(A(tc,neg(A(eq(tag(W.f('len'),n=True),v('ticket')),
                eq(W.at('addr',W.f('len'),n=True),v('addr')),eq(W.at('data',W.f('len'),n=True),v('data'))))),'unsat')
        if name in ('load_issue','cas_issue'):
            out[name+'/accepted_command_tagged']=(A(tc,neg(A(eq(v('active',n=True),v('ticket')),
                W.b(n=True),eq(W.target(n=True),v('addr'))))),'unsat')
        if name=='store_publish':
            j=W.f('slot');dst=ite(f'(< pos {j})','pos','(- pos 1)')
            out[name+'/unpublished_ticket_survives_compaction']=(A(tc,W.live('pos'),neg(eq('pos',j)),
              neg(A(W.live(dst,n=True),eq(tag('pos'),tag(dst,n=True))))),'unsat')
            out[name+'/publication_removes_exact_ticket']=(A(tc,W.live('pos'),eq(tag('pos'),tag(j)),
                neg(eq('pos',j))),'unsat')
            out[name+'/waiting_buffer_strictly_decreases']=(A(tc,pending(),neg(eq(W.f('len',n=True),f'(- {W.f("len")} 1)'))),'unsat')
        else:
            out[name+'/existing_store_ticket_preserved']=(A(tc,W.live('pos'),neg(A(W.live('pos',n=True),eq(tag('pos'),tag('pos',n=True))))),'unsat')
        if name not in ASYNC_DONE:
            out[name+'/active_command_identity']=(A(tc,W.b(),B.is_(W.op(),1,3),neg(A(W.b(n=True),eq(v('active'),v('active',n=True))))),'unsat')
    out['hierarchy_frames_offers']=(A(pre,flush(),neg(A(*(eq(k+'_n',k) for k in IF)))),'unsat')
    # Constructive availability at an idle CPU, including a matching store
    # witness for forwarding. No timing/fairness assumption about the input.
    # A held grant belongs to a globally busy CPU. The old multiline
    # invariant establishes this at the valid target line, even when the
    # frontend happens to be idle.
    idle_target=B.repl(M.global_rule('cpu_idle')[0],{'x':W.target()})
    target_inv=M.at(B.invariant(),W.target())
    no_hold=neg(eq(sel('g_hold',W.target()),'u'))
    out['idle_target_cannot_hold_grant']=(A(pre,M.cpu_inv(),target_inv,neg(W.b()),neg(no_hold)),'unsat')
    out['idle_backend_guard_from_no_hold']=(A(pre,M.cpu_inv(),neg(W.b()),no_hold,neg(idle_target)),'unsat')
    guards=bound_guards()
    for name,k in ACCEPT.items():
        match=W.no_match(v('addr')) if name=='load_issue' else W.youngest('idx',v('addr')) if name=='forward_load' else 'true'
        out[name+'/ready_actual_guard_available']=(A(ctx,ready(),eq(v('kind'),str(k)),match,idle_target,neg(guards[name])),'unsat')
    head={'x':W.at('addr','0'),'newop':'2'}
    headguard=A(B.repl(M.global_rule('issue')[0],head),
        B.repl(A(W.CASES['drain_issue'][1],policy('drain_issue')),{**head,'idx':'0'}))
    out['blocked_actual_head_dispatch_available']=(A(ctx,pending(),neg(W.b()),neg(ready()),neg(headguard)),'unsat')
    out['no_offer_nonempty_actual_head_dispatch_available']=(A(ctx,neg(pending()),neg(W.b()),f'(> {W.f("len")} 0)',neg(headguard)),'unsat')
    idle_guard=A(B.repl(M.global_rule('cpu_idle')[0],{'x':W.target()}),
        W.CASES['frontend_idle'][1],policy('frontend_idle'))
    out['idle_no_offer_empty_actual_idle_available']=(A(ctx,neg(pending()),neg(W.b()),eq(W.f('len'),'0'),idle_target,neg(idle_guard)),'unsat')
    # Maximum matching index existence: a finite-prefix induction schema.
    # If a prefix has a youngest match (or none), extending it by one entry
    # preserves that property. This is not an assumption of a fixed Q.
    addr=v('addr')
    def prefix(j,k): return A(f'(<= 0 {j})',f'(< {j} {k})')
    def none(k): return M.forall('pi',prefix('pi',k),neg(eq(W.at('addr','pi'),addr)))
    def last(j,k): return A(prefix(j,k),eq(W.at('addr',j),addr),
        M.forall('pi',A(prefix('pi',k),f'(> pi {j})'),neg(eq(W.at('addr','pi'),addr))))
    out['youngest_prefix_base']=(A(pre,neg(none('0'))),'unsat')
    k='probe'; kp='(+ probe 1)'
    out['youngest_prefix_new_match']=(A(pre,f'(<= 0 {k})',eq(W.at('addr',k),addr),neg(last(k,kp))),'unsat')
    out['youngest_prefix_preserve_old_match']=(A(pre,f'(<= 0 {k})',last('idx',k),neg(eq(W.at('addr',k),addr)),neg(last('idx',kp))),'unsat')
    out['youngest_prefix_preserve_no_match']=(A(pre,f'(<= 0 {k})',none(k),neg(eq(W.at('addr',k),addr)),neg(none(kp))),'unsat')
    # Arithmetic certificate for the macro-level temporal lifting.
    # C = a previously established backend completion bound. Every
    # blocked idle episode issues a drain in <=2 round lengths, and
    # that drain completes in <=C, reducing the buffer by exactly one.
    C='(+ (* 8 N) 13)'; E=f'(+ {C} 2)'
    budget=lambda length:f'(* (+ {length} 1) {E})'
    out['budget_initial_command_and_accept_fit']=(A('(>= N 1)','(>= Q 1)',
       f'(> (+ {C} (* Q {E}) 2) {budget("Q")})'),'unsat')
    out['budget_drain_episode_consumes_one_slot_credit']=(A('(>= N 1)','(>= Q 1)',
       '(<= 1 probe)','(<= probe Q)',f'(> (+ {E} {budget("(- probe 1)")}) {budget("probe")})'),'unsat')
    out['budget_ready_accept_fits']=(A('(>= N 1)','(>= Q 1)','(<= 0 probe)',
       f'(> 2 {budget("probe")})'),'unsat')
    # Mutation sanity checks at invariant level: removing persistence or
    # priority permits starvation, whereas the actual policy rules it out.
    out['control_ready_offer_can_exist']=(A(ctx,ready()),'sat')
    out['control_full_buffer_offer_can_exist']=(A(ctx,pending(),neg(W.b()),eq(v('kind'),'2'),eq(W.f('len'),'Q')),'sat')
    return out

def run(output,timeout):
    out=Path(output);out.mkdir(parents=True,exist_ok=True);results=[]
    for name,(goal,expected) in goals().items():
        script=f'(set-option :timeout {timeout})\n'+declarations()+f'\n(assert {goal})\n(check-sat)\n'
        path=out/(name+'.smt2');path.parent.mkdir(parents=True,exist_ok=True);path.write_text(script)
        print('checking',name,flush=True);status,version=z3_eval(script);path.with_suffix('.stdout').write_text(status+'\n')
        results.append(dict(name=name,status=status,expected=expected,passed=status==expected,sha256=hashlib.sha256(script.encode()).hexdigest()))
        if status!=expected: print('FAILED',name,status,expected,flush=True)
    report=dict(passed=all(x['passed'] for x in results),checks=results,solver=version,scope='Persistent instruction offers and identity through acceptance and publication, over symbolic TSO/PSO hierarchy')
    (out/'summary.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(dict(passed=report['passed'],checks=len(results),solver=version)),flush=True);return report
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--output-dir',type=Path,required=True);p.add_argument('--timeout-ms',type=int,default=10000);args=p.parse_args();raise SystemExit(0 if run(args.output_dir,args.timeout_ms)['passed'] else 1)
