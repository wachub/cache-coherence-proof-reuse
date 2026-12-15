"""Parameterized backing hierarchy and L1 write policy for the existing controller.

The private MESI/MOESI caches use a uniform configurable WB/WT policy.
Below their shared directory are D always-resident backing cache levels
(0..D-1), followed by memory D. WT runs forward atomically; WB links drain
on independent link ticks. No capacity/replacement or physical timing claim.
"""
import argparse,json,hashlib
from pathlib import Path
import parameterized_multiline as M
import parameterized_line as B
import parameterized_refinement as R
from parameterized_progress import A,O,neg,eq,imp,ite,sel,store,valid,z3_eval

TROW='(Array Int Int)'
HT='(Array Int (Array Int Int))'
def level(h): return A(f'(<= 0 {h})',f'(<= {h} D)')
def link(h): return A(f'(<= 0 {h})',f'(< {h} D)')
def row(l,n=False): return sel('hv_n' if n else 'hv',l)
def reach(start,end):
    # A write reaching start propagates through precisely the consecutive WT links.
    return A(f'(<= {start} {end})',M.forall('hh',A(f'(<= {start} hh)',f'(< hh {end})'),sel('wt','hh')))
def push(r,start,value):
    return M.lam('zz',ite(A(level('zz'),reach(start,'zz')),value,sel(r,'zz')))
def invrow(r,mem):
    # Pairwise form avoids relying on SMT to invent induction over a symbolic
    # length of adjacent links. A WT-connected interval has equal versions.
    return A(eq(sel(r,'0'),mem),M.forall('aa',level('aa'),f'(<= 0 {sel(r,"aa")})'),
             M.forall('aa',level('aa'),M.forall('bb',A(level('bb'),'(<= aa bb)'),
                 A(f'(<= {sel(r,"bb")} {sel(r,"aa")})',imp(reach('aa','bb'),eq(sel(r,'aa'),sel(r,'bb')))))))
def hierarchy_inv(n=False):
    return M.forall('ln',M.line('ln'),A(invrow(row('ln',n),sel(M.g('mem',n),'ln')),imp('l1_wt',eq(sel(M.g('mem',n),'ln'),sel(M.g('latest',n),'ln')))))
def initial():
    return A(M.initial(),eq('hv',M.const(HT,M.const(TROW,'0'))))
def raw_backend(name,scheduled=False):
    t=M.scheduled_rule(name) if scheduled else M.global_rule(name)[1]
    return B.repl(t,{'g_mem_n':'g_mem_raw'})
def backend(name,scheduled=False):
    # The original backend chooses a successor. Only its memory token is
    # strengthened by a WT private write; all other fields remain identical.
    raw=raw_backend(name,scheduled)
    mem=ite('l1_wt',store('g_mem_raw','x',sel('g_latest_n','x')),'g_mem_raw') if name=='complete_write' else 'g_mem_raw'
    updated=push(row('x'),'0',sel('g_mem_n','x'))
    return A(raw,eq('g_mem_n',mem),eq('hv_n',store('hv','x',updated)))
def flush():
    # A WB link can drain or idle; a WT link has no deferred write.
    r=row('x'); v=sel(r,'h')
    dirty=A(neg(sel('wt','h')),f'(> {v} {sel(r,"(+ h 1)")})')
    updated=ite(dirty,push(r,'(+ h 1)',v),r)
    return A(M.line('x'),link('h'),*(eq(k+'_n',k) for k in M.F),eq('g_mem_raw','g_mem'),eq('hv_n',store('hv','x',updated)))
def declarations(scheduled=False):
    return (M.joint_declarations() if scheduled else M.declarations())+'\n'+'\n'.join([
        '(declare-const D Int)','(declare-const h Int)','(declare-const wt (Array Int Bool))','(declare-const l1_wt Bool)',
        '(declare-const hv '+HT+')','(declare-const hv_n '+HT+')','(declare-const g_mem_raw (Array Int Int))',
        '(declare-const local_row '+TROW+')','(declare-const v Int)','(declare-const oldmem Int)'])
def goals():
    pre=A('(>= N 1)','(>= L 1)','(>= D 1)',valid('u'),valid('c'),M.line('x'),M.line('ell'),link('h'))
    local='local_row'; ctx=A(pre,invrow(local,'oldmem'),f'(<= oldmem v)')
    down=push(local,'(+ h 1)',sel(local,'h'))
    up=push(local,'0','v')
    out={
        'initial_hierarchy':(A(pre,initial(),neg(invrow(row('ell'),sel('g_mem','ell')))),'unsat'),
        'top_update_preserves_hierarchy':(A(ctx,neg(invrow(up,'v'))),'unsat'),
        'writeback_link_preserves_hierarchy':(A(pre,invrow(local,'oldmem'),neg(sel('wt','h')),neg(invrow(down,'oldmem'))),'unsat'),
        'top_update_reaches_level_zero':(A(ctx,neg(eq(sel(up,'0'),'v'))),'unsat'),
        'write_through_sends_to_next_level':(A(ctx,sel('wt','0'),neg(eq(sel(up,'1'),'v'))),'unsat'),
        'writeback_can_delay_next_level':(A(ctx,eq('D','1'),eq('oldmem','0'),eq('v','1'),neg(sel('wt','0')),eq(sel(local,'1'),'0'),eq(sel(up,'1'),'0')),'sat'),
        'writeback_flush_catches_up':(A(pre,invrow(local,'oldmem'),neg(sel('wt','h')),neg(eq(sel(down,'(+ h 1)'),sel(local,'h')))),'unsat'),
        'flush_frames_upstream':(A(pre,invrow(local,'oldmem'),neg(eq(sel(down,'h'),sel(local,'h')))),'unsat'),
        'wt_private_memory_strengthening':(A('(>= N 1)',B.invariant(),neg(B.repl(B.invariant(),{'mem':'latest'}))),'unsat'),
    }
    # This lemma preserves the old actor-labelled rank projection, which
    # does not read the backing memory token. Check it rather than assume.
    proj=R.project()
    out['private_wt_rank_projection_unchanged']=(A(pre,neg(A(*(eq(v,B.repl(v,{'mem':'latest'})) for v in proj.values())))),'unsat')
    # Every original rule either frames mem or copies latest owner response.
    for name in M.NAMES:
        raw=raw_backend(name)
        base=A(pre,M.cpu_inv(),M.at(B.invariant(),'x'),raw)
        out[name+'/backing_version_monotonic']=(A(base,f'(< {sel("g_mem_raw","x")} {sel("g_mem","x")})'),'unsat')
        out[name+'/other_line_mem_frame']=(A(base,neg(eq('ell','x')),neg(eq(sel('g_mem_raw','ell'),sel('g_mem','ell')))),'unsat')
        # The strengthened actual memory field remains a valid version token.
        step=backend(name)
        actual=A(pre,M.cpu_inv(),M.at(B.invariant(),'x'),step)
        out[name+'/actual_mem_monotonic']=(A(actual,f'(< {sel("g_mem_n","x")} {sel("g_mem","x")})'),'unsat')
        out[name+'/actual_mem_not_newer_than_latest']=(A(actual,f'(> {sel("g_mem_n","x")} {sel("g_latest_n","x")})'),'unsat')
        out[name+'/private_wt_keeps_backing_current']=(A(actual,'l1_wt',eq(sel('g_mem','x'),sel('g_latest','x')),neg(eq(sel('g_mem_n','x'),sel('g_latest_n','x')))),'unsat')
        out[name+'/actual_other_line_mem_frame']=(A(actual,neg(eq('ell','x')),neg(eq(sel('g_mem_n','ell'),sel('g_mem','ell')))),'unsat')
        # The old invariant at the raw successor is justified by the
        # preceding verified multi-line induction. Strengthening mem to
        # latest preserves it, including on the modified line.
        rawinv=B.repl(M.at(B.invariant(),'ell',True),{'g_mem_n':'g_mem_raw'})
        out[name+'/raw_to_actual_line_invariant']=(A(pre,step,rawinv,neg(M.at(B.invariant(),'ell',True))),'unsat')
        # Exact composition of the nested-array update with the local row rule.
        step=backend(name)
        out[name+'/row_projection']=(A(pre,step,neg(eq(row('ell',True),ite(eq('ell','x'),push(row('x'),'0',sel('g_mem_n','x')),row('ell'))))),'unsat')
    out['flush_only_own_row']=(A(pre,flush(),neg(eq('ell','x')),neg(eq(row('ell'),row('ell',True)))),'unsat')
    out['flush_stutters_backend']=(A(pre,flush(),neg(A(*(eq(k+'_n',k) for k in M.F)))),'unsat')
    # Quiescent propagation: once a prefix is current it remains current,
    # and a tick of the next link catches up.  No physical-time conclusion.
    out['flush_prefix_preserves_current']=(A(pre,invrow(local,'oldmem'),M.forall('hh',A(level('hh'),f'(<= hh h)'),eq(sel(local,'hh'),'oldmem')),neg(M.forall('hh',A(level('hh'),f'(<= hh h)'),eq(sel(down,'hh'),'oldmem')))),'unsat')
    out['next_link_catches_up_if_dirty']=(A(pre,invrow(local,'oldmem'),eq(sel(local,'h'),'oldmem'),neg(sel('wt','h')),neg(eq(sel(down,'(+ h 1)'),'oldmem'))),'unsat')
    out['any_writeback_preserves_current_prefix']=(A(pre,invrow(local,'oldmem'),neg(sel('wt','h')),level('v'),M.forall('hh',A(level('hh'),f'(<= hh v)'),eq(sel(local,'hh'),'oldmem')),neg(M.forall('hh',A(level('hh'),f'(<= hh v)'),eq(sel(down,'hh'),'oldmem')))),'unsat')
    out['next_link_already_current_if_wt']=(A(pre,invrow(local,'oldmem'),eq(sel(local,'h'),'oldmem'),sel('wt','h'),neg(eq(sel(local,'(+ h 1)'),'oldmem'))),'unsat')
    return out
def local_declarations():
    return B.declarations()+'\n'+'\n'.join(['(declare-const L Int)','(declare-const D Int)','(declare-const c Int)','(declare-const x Int)','(declare-const ell Int)','(declare-const h Int)'])
def run(output,timeout):
    out=Path(output);out.mkdir(parents=True,exist_ok=True);results=[]
    for name,(goal,expected) in goals().items():
        d=local_declarations() if name in ('wt_private_memory_strengthening','private_wt_rank_projection_unchanged') else declarations()
        script=f'(set-option :timeout {timeout})\n'+d+f'\n(assert {goal})\n(check-sat)\n'
        path=out/(name+'.smt2');path.parent.mkdir(parents=True,exist_ok=True);path.write_text(script);status,version=z3_eval(script);path.with_suffix('.stdout').write_text(status+'\n')
        results.append(dict(name=name,status=status,expected=expected,passed=status==expected,sha256=hashlib.sha256(script.encode()).hexdigest()))
        if status!=expected: print(name,status,expected,flush=True)
    report=dict(passed=all(x['passed'] for x in results),checks=results,solver=version,scope='Symbolic N,L,D backing hierarchy and private WB/WT, resident levels, atomic WT runs');(out/'summary.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(dict(passed=report['passed'],checks=len(results),solver=version)),flush=True);return report
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--output-dir',type=Path,required=True);p.add_argument('--timeout-ms',type=int,default=10000);args=p.parse_args();raise SystemExit(0 if run(args.output_dir,args.timeout_ms)['passed'] else 1)
