"""Safe voluntary private-cache eviction, at a quiescent line boundary.

A directory tick performs a single atomic writeback/invalidation macro.
No outstanding command on this line may be interrupted. Shared backing
levels are still resident. No replacement policy or eviction fairness claim.
"""
import argparse,hashlib,json
from pathlib import Path
import parameterized_instruction as I
import parameterized_weak_memory as W
import parameterized_hierarchy as H
import parameterized_multiline as M
import parameterized_line as B
import parameterized_refinement as R
from parameterized_progress import A,O,neg,eq,imp,ite,sel,store,valid,NONE,ZERO,z3_eval

def quiet():
    return A(eq('tx',NONE),eq('hold',NONE),
        M.forall('evc',valid('evc'),neg(sel('busy','evc'))),
        M.forall('evc',valid('evc'),neg(sel('pending','evc'))))
def local_guard():
    return A(quiet(),B.is_(sel('mode','u'),1,2,3,4))
def local_patch():
    owns=eq('owner','u')
    return {'mode':store('mode','u','0'),'share':store('share','u','false'),
            'owner':ite(owns,NONE,'owner'),'mem':ite(owns,'latest','mem')}
def local_relation():
    p=local_patch()
    return A(local_guard(),*(eq(k+'_n',p.get(k,k)) for k in B.F))
def rule(scheduled=False):
    p=local_patch()
    patch={M.g(k):store(M.g(k),'x',M.at(v,'x')) for k,v in p.items()}
    core=A(M.line('x'),valid('u'),M.at(local_guard(),'x'),M.local_idle('dir_idle','x'),
          *(eq(k+'_n',patch.get(k,k)) for k in M.F))
    mem=sel('g_mem_n','x')
    return A(core,eq('g_mem_raw','g_mem_n'),
        eq('hv_n',store('hv','x',H.push(H.row('x'),'0',mem))),
        *(eq(k+'_n',k) for k in W.WF),*(eq(k+'_n',k) for k in I.IF),
        W.schedule(('0','x','0','0')) if scheduled else 'true')
def goals():
    pre=W.preconditions()
    out={
      'local_induction':(A('(>= N 1)',valid('u'),B.invariant(),local_relation(),neg(B.nxt(B.invariant()))),'unsat'),
      'local_eviction_invalidates_copy':(A('(>= N 1)',valid('u'),local_relation(),neg(eq(sel('mode_n','u'),'0'))),'unsat'),
      'local_dirty_owner_writes_latest':(A('(>= N 1)',valid('u'),B.invariant(),local_relation(),eq('owner','u'),neg(A(eq('owner_n',NONE),eq('mem_n','latest')))),'unsat'),
      'local_wt_current_preserved':(A('(>= N 1)',valid('u'),local_relation(),eq('mem','latest'),neg(eq('mem_n','latest_n'))),'unsat'),
      'local_memory_monotonic':(A('(>= N 1)',valid('u'),B.invariant(),local_relation(),'(< mem_n mem)'),'unsat'),
      'local_eviction_preserves_latest':(A('(>= N 1)',valid('u'),local_relation(),neg(eq('latest_n','latest'))),'unsat'),
    }
    ctx=A(pre,M.cpu_inv(),M.at(B.invariant(),'x'),M.at(B.invariant(),'ell'),rule())
    out['global_projection_same_line']=(A(ctx,eq('x','ell'),neg(A(*(eq(M.project('ell',True)[k],M.at(local_patch().get(k,k),'ell')) for k in B.F)))),'unsat')
    out['global_projection_other_line']=(A(ctx,neg(eq('x','ell')),neg(M.same('ell'))),'unsat')
    out['no_active_command_on_evicted_line']=(A(ctx,M.busy_at('x','c')),'unsat')
    out['global_cpu_frames']=(A(ctx,neg(A(*(eq(M.g(k),M.g(k,True)) for k in M.CPU)))),'unsat')
    out['global_payload_ticket_frames']=(A(ctx,neg(A(*(eq(k+'_n',k) for k in {**W.WF,**I.IF})))),'unsat')
    out['global_reference_memory_preserved']=(A(ctx,W.meminv('ell'),neg(W.meminv('ell',True))),'unsat')
    out['global_hierarchy_other_line_frames']=(A(ctx,neg(eq('x','ell')),neg(eq(H.row('ell'),H.row('ell',True)))),'unsat')
    out['global_hierarchy_top_update']=(A(ctx,neg(eq(H.row('x',True),H.push(H.row('x'),'0',sel('g_mem_n','x'))))),'unsat')
    out['global_mem_monotonic']=(A(ctx,f'(< {sel("g_mem_n","x")} {sel("g_mem","x")})'),'unsat')
    out['global_wt_currency']=(A(ctx,'l1_wt',eq(sel('g_mem','x'),sel('g_latest','x')),neg(eq(sel('g_mem_n','x'),sel('g_latest_n','x')))),'unsat')
    out['eviction_marks_actual_dir_actor']=(A(pre,rule(True),neg(W.seen('0','x','0','0','_mark'))),'unsat')
    out['eviction_actor_was_unseen']=(A(pre,rule(True),W.seen('0','x','0','0')),'unsat')
    # Positive local witness: a quiescent dirty owner can be evicted.
    out['dirty_eviction_nonvacuity']=(A('(= N 1)','(= u 0)',B.invariant(),local_relation(),eq(sel('mode','u'),'2'),eq('owner','u'),'(< mem latest)'),'sat')
    return out
def run(output,timeout):
    out=Path(output);out.mkdir(parents=True,exist_ok=True);results=[]
    for name,(goal,expected) in goals().items():
        d=B.declarations() if name.startswith('local_') or name=='dirty_eviction_nonvacuity' else I.declarations(name.startswith('eviction_'))
        script=f'(set-option :timeout {timeout})\n'+d+f'\n(assert {goal})\n(check-sat)\n'
        p=out/(name+'.smt2');p.write_text(script);print('checking',name,flush=True);status,version=z3_eval(script);p.with_suffix('.stdout').write_text(status+'\n')
        results.append(dict(name=name,status=status,expected=expected,passed=status==expected,sha256=hashlib.sha256(script.encode()).hexdigest()))
        if status!=expected: print('FAILED',name,status,expected,flush=True)
    report=dict(passed=all(r['passed'] for r in results),checks=results,solver=version,scope='Quiescent private-cache atomic writeback eviction')
    (out/'summary.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(dict(passed=report['passed'],checks=len(results),solver=version)),flush=True);return report
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--output-dir',type=Path,required=True);p.add_argument('--timeout-ms',type=int,default=10000);args=p.parse_args();raise SystemExit(0 if run(args.output_dir,args.timeout_ms)['passed'] else 1)
