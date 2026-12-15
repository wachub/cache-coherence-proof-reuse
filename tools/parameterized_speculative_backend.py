"""Real speculative read transactions using the existing coherence backend.

One outstanding backend operation/core remains. A younger ROB load may
issue an ordinary coherent read miss; its completion fills only its ROB
entry. While outstanding, the architectural head is paused. A one-per-head
credit prevents unbounded speculative interference. No speculative writes.
"""
import argparse,hashlib,json
from pathlib import Path
import parameterized_rob as R
import parameterized_eviction_service as E
import parameterized_miniisa as S
import parameterized_instruction as I
import parameterized_weak_memory as W
import parameterized_hierarchy as H
import parameterized_multiline as M
import parameterized_line as B
from parameterized_progress import A,O,neg,eq,imp,ite,sel,store,valid,ZERO,z3_eval

XF={'sp_active':W.AB,'sp_used':W.AB,'sp_entry':W.AI,'sp_addr':W.AI,'sp_id':W.AI}
def sp(k,c='u',n=False): return sel('sp_'+k+('_n' if n else ''),c)
def patchrel(p): return A(*(eq(k+'_n',store(k,'u',p[k[3:]]) if k[3:] in p else k) for k in XF))
def initial(): return A(R.initial(),*(eq(k,M.const(t,'false' if t==W.AB else '0')) for k,t in XF.items()))
def projected(form,n=False):
    # Mask actual speculative backend occupancy only for the old
    # architectural interface invariants; never for coherence itself.
    suf='_n' if n else ''
    return B.repl(form,{'g_busy'+suf:M.lam('spc',A(W.b('spc',n),neg(sp('active','spc',n)))),
                        'g_op'+suf:M.lam('spc',ite(sp('active','spc',n),'0',W.op('spc',n)))})
def inv(c='u',n=False):
    a=sp('active',c,n); j=sp('entry',c,n)
    return A(projected(A(I.inv(c,n),S.inv(c,n)),n),
      imp(a,A(sp('used',c,n),eq(W.f('len',c,n),'0'),W.b(c,n),eq(W.op(c,n),'1'),eq(W.target(c,n),sp('addr',c,n)),
          R.live(j,c,n),eq(R.at('id',j,c,n),sp('id',c,n)),neg(I.pending(c,n)),
          B.is_(S.s('stage',c,n),0,3))))
def eligible():
    return A(neg(sp('active')),neg(sp('used')),neg(W.b()),neg(I.pending()),eq(W.f('len'),'0'),
         B.is_(S.s('stage'),0,3),R.spec_miss_guard())
def normal(name,variant,scheduled=False):
    cpu=name in I.CPU_NAMES
    extra=neg(sp('active')) if cpu else 'true'
    patch={'used':ite(R.advanced(),'false',sp('used'))} if cpu else {}
    return A(R.rule(name,variant,scheduled),extra,patchrel(patch))
def frames(fields): return A(*(eq(k+'_n',k) for k in fields))
def base(name,scheduled=False):
    return A(M.line('x'),valid('u'),H.backend(name),W.schedule(W.actor_for(name)) if scheduled else 'true',
             frames({**W.WF,**I.IF,**S.SF,**E.EF}))
def spec_issue(scheduled=False):
    j='exec_j'
    return A(eligible(),eq('newop','1'),eq('x',R.address(j)),base('issue',scheduled),
       R.patchrel({}),patchrel({'active':'true','used':'true','entry':j,'addr':'x','id':R.at('id',j)}))
def spec_step(name,scheduled=False):
    if name not in ('ask_rqR','complete_read','cpu_idle'): raise ValueError(name)
    extra=eq('x',sp('addr')) if name!='cpu_idle' else 'true'
    if name=='complete_read':
        j=sp('entry'); p={'done':store(R.r('done'),j,'true'),'value':store(R.r('value'),j,W.readvalue()),
                           'address':store(R.r('address'),j,sp('addr'))}
    else: p={}
    # Independent younger ALU/address operations can execute while the
    # speculative miss is outstanding. The outstanding entry cannot be
    # overwritten, retired, or issued a second request.
    rob=R.patchrel(p) if name=='complete_read' else O(R.work('idle'),R.work('fetch'),
        A(neg(eq('exec_j',sp('entry'))),R.work('execute')))
    return A(sp('active'),extra,base(name,scheduled),rob,
             patchrel({'active':'false'} if name=='complete_read' else {}))
def flush(scheduled=False): return A(R.flush(scheduled),patchrel({}))
def transition():
    return O(*(normal(n,v,True) for n in W.CASES for v in S.variants(n)),
        spec_issue(True),*(spec_step(n,True) for n in ('ask_rqR','complete_read','cpu_idle')),flush(True))
def declarations(scheduled=False):
    return R.declarations(scheduled)+'\n'+'\n'.join(f'(declare-const {k}{s} {t})' for k,t in XF.items() for s in ('','_n'))
def pre(): return R.pre()
def goals():
    ctx=A(pre(),M.cpu_inv(),W.cpuinv(),R.inv(),inv())
    out={'initial':(A(pre(),initial(),neg(inv('c'))),'unsat'),
         'issue/real_miss_only':(A(ctx,spec_issue(),neg(eq(sel(sel('g_mode','x'),'u'),'0'))),'unsat'),
         'issue/backend_busy_and_target':(A(ctx,spec_issue(),neg(A(W.b(n=True),eq(W.op(n=True),'1'),eq(W.target(n=True),'x')))),'unsat'),
         'issue/induction':(A(ctx,spec_issue(),neg(inv(n=True))),'unsat'),
         'issue/weak_buffer_invariant':(A(ctx,spec_issue(),neg(W.cpuinv(n=True))),'unsat'),
         'issue/one_per_head':(A(ctx,spec_issue(),neg(sp('used',n=True))),'unsat'),
         'issue/no_architectural_side_effect':(A(ctx,spec_issue(),neg(frames({**W.WF,**I.IF,**S.SF}))),'unsat'),
         'issue/actual_clock':(A(ctx,spec_issue(True),neg(W.seen('2','0','u','0','_mark'))),'unsat')}
    for name in ('ask_rqR','complete_read','cpu_idle'):
        t=A(ctx,spec_step(name))
        out[name+'/induction']=(A(t,neg(inv(n=True))),'unsat')
        out[name+'/rob_induction']=(A(t,neg(R.inv(n=True))),'unsat')
        out[name+'/buffer_induction']=(A(t,neg(W.cpuinv(n=True))),'unsat')
        out[name+'/private_only']=(A(t,neg(frames({**W.WF,**I.IF,**S.SF}))),'unsat')
        out[name+'/credit_not_replenished']=(A(t,neg(eq(sp('used'),sp('used',n=True)))),'unsat')
        out[name+'/actual_clock']=(A(ctx,spec_step(name,True),neg(W.seen('2','0','u','0','_mark'))),'unsat')
    out['complete/uses_coherent_result']=(A(ctx,M.at(B.invariant(),'x'),spec_step('complete_read'),
        neg(eq(R.at('value',sp('entry'),n=True),sel(W.w('ref'),'x'))),W.meminv('x')),'unsat')
    out['complete/retires_no_instruction']=(A(ctx,spec_step('complete_read'),neg(eq(S.s('retired'),S.s('retired',n=True)))),'unsat')
    out['active/empty_store_buffer']=(A(ctx,sp('active'),neg(eq(W.f('len'),'0'))),'unsat')
    out['active/no_new_speculation']=(A(ctx,sp('active'),eligible()),'unsat')
    # The normal transition for an architectural CPU has active=false.
    # For other cores, all projected occupancy and frontend state frame.
    for name in W.CASES:
        for variant in S.variants(name):
            label=variant[0]; key=name+'/'+label; t=normal(name,variant)
            out[key+'/ordinary_projection']=(A(pre(),t,neg(R.rule(name,variant))),'unsat')
            if name in I.CPU_NAMES:
                out[key+'/active_blocks_architectural_tick']=(A(pre(),sp('active'),t),'unsat')
                out[key+'/normal_head_credit']=(A(pre(),t,neg(R.advanced()),neg(eq(sp('used'),sp('used',n=True)))),'unsat')
            # A speculative observed core is unaffected by another CPU or
            # any directory/network tick, including its ROB identity.
            remote=neg(eq('u','c')) if name in I.CPU_NAMES else 'true'
            out[key+'/remote_active_invariant']=(A(pre(),inv('c'),sp('active','c'),remote,t,neg(inv('c',True))),'unsat')
    # All three actual managed choices are available exactly as for an
    # ordinary backend read. Check the inherited guard partition at target.
    target=sp('addr')
    ctx2=A(ctx,sp('active'),M.at(B.invariant(),target))
    gs=[B.repl(M.global_rule(n)[0],{'x':target}) for n in ('ask_rqR','complete_read','cpu_idle')]
    out['active/actual_cpu_choice_total']=(A(ctx2,neg(O(*gs))),'unsat')
    return out
def run(output,timeout):
    out=Path(output);out.mkdir(parents=True,exist_ok=True);results=[]
    for name,(goal,expected) in goals().items():
        script=f'(set-option :timeout {timeout})\n'+declarations(name.endswith('/actual_clock'))+f'\n(assert {goal})\n(check-sat)\n'
        p=out/(name+'.smt2');p.parent.mkdir(parents=True,exist_ok=True);p.write_text(script)
        print('checking',name,flush=True);status,version=z3_eval(script);p.with_suffix('.stdout').write_text(status+'\n')
        results.append(dict(name=name,status=status,expected=expected,passed=status==expected,sha256=hashlib.sha256(script.encode()).hexdigest()))
        if status!=expected: print('FAILED',name,status,expected,flush=True)
    report=dict(passed=all(r['passed'] for r in results),checks=results,solver=version,scope='Actual coherence speculative read, private ROB result, bounded one-per-head interference')
    (out/'summary.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(dict(passed=report['passed'],checks=len(results),solver=version)),flush=True);return report
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--output-dir',type=Path,required=True);p.add_argument('--timeout-ms',type=int,default=10000);args=p.parse_args();raise SystemExit(0 if run(args.output_dir,args.timeout_ms)['passed'] else 1)
