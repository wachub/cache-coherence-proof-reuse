"""Small executable ISA, private speculation, precise retirement and traps.

One in-order architectural head per core, one private speculative candidate
(including a predicted branch successor). Speculative loads observe only
local valid cache data; retirement uses the authoritative old memory action.
A mismatch takes the authoritative result, with no retry loop. This is a
defined mini-ISA, not a refinement against RISC-V/x86 or a full OoO machine.
"""
import argparse,hashlib,json
from pathlib import Path
import parameterized_instruction as I
import parameterized_eviction as E
import parameterized_weak_memory as W
import parameterized_multiline as M
import parameterized_line as B
from parameterized_progress import A,O,neg,eq,imp,ite,sel,store,valid,ZERO,z3_eval

SF={**{'s_'+k:W.AI for k in ('pc','stage','epc','cause','retired','traps','replays','predpc','specpc','specop','specval')},
    **{'s_'+k:W.AB for k in ('flag','intrap','specvalid','specfault')},'s_regs':W.AA}
PF={k:W.AA for k in ('opcode','ra','rb','rc','rd','imm')}
ARCH=('pc','epc','cause','retired','traps','flag','intrap','regs')
def s(k,c='u',n=False): return sel('s_'+k+('_n' if n else ''),c)
def put(k,v): return store('s_'+k,'u',v)
def pc(c='u'): return s('pc',c)
def d(k,p=None,c='u'): return sel(sel('prog_'+k,c),pc(c) if p is None else p)
def reg(i,c='u'): return sel(s('regs',c),f'(mod {i} G)')
def op(p=None,c='u'): return d('opcode',p,c)
def addr(p=None,c='u'): return ite(eq(op(p,c),'4'),'0',f'(+ {reg(d("ra",p,c),c)} {d("imm",p,c)})')
def data(p=None,c='u'): return reg(ite(eq(op(p,c),'3'),d('rc',p,c),d('rb',p,c)),c)
def expected(p=None,c='u'): return reg(d('rb',p,c),c)
def alu(p=None,c='u'): return f'(+ {reg(d("ra",p,c),c)} {reg(d("rb",p,c),c)} {d("imm",p,c)})'
def validpc(p): return A(f'(<= 0 {p})',f'(< {p} P)')
def legal(p=None,c='u'):
    p=pc(c) if p is None else p
    return A(validpc(p),B.is_(op(p,c),1,2,3,4,5,6,7,8,9),
        imp(B.is_(op(p,c),1,2,3),M.line(addr(p,c))),
        imp(eq(op(p,c),'9'),s('intrap',c)))
def fault(p=None,c='u'):
    p=pc(c) if p is None else p
    return O(neg(legal(p,c)),eq(op(p,c),'7'))
def faultcode():
    return ite(A(validpc(pc()),eq(op(),'7')),'3',
           ite(A(validpc(pc()),B.is_(op(),1,2,3),neg(M.line(addr()))),'2','1'))
def ismem(c='u'): return A(legal(c=c),B.is_(op(c=c),1,2,3,4))
def branchpc(): return ite(eq(reg(d('ra')),'0'),d('imm'),f'(+ {pc()} 1)')
def spec_load(p):
    a=addr(p); mode=sel(sel('g_mode',a),'u')
    return A(legal(p),eq(op(p),'1'),W.no_match(a),
        O(B.is_(mode,1,2,3),A('moesi',eq(mode,'4'))))
def spec_load_value(p): return W.value(addr(p),sel(sel('g_val',addr(p)),'u'))
def candidate(p):
    good=A(legal(p),O(spec_load(p),B.is_(op(p),2,5)))
    val=ite(eq(op(p),'1'),spec_load_value(p),ite(eq(op(p),'5'),alu(p),data(p)))
    return {'specpc':p,'specop':op(p),'specvalid':good,'specval':val,'specfault':fault(p)}
def matches(k): return A(s('specvalid'),eq(s('specpc'),pc()),eq(s('specop'),str(k)))
def reset_spec(): return {'specvalid':'false','specfault':'false'}
def result_val(k,actual):
    # A predicted result is used only if it equals the authoritative value.
    return ite(A(matches(k),eq(s('specval'),actual)),s('specval'),actual)
def ret(nextpc=None):
    return {'pc':nextpc or f'(+ {pc()} 1)','retired':f'(+ {s("retired")} 1)','stage':'0',**reset_spec()}
def wr(v): return store(s('regs'),f'(mod {d("rd")} G)',v)
def retire_memory(name):
    p=ret()
    if name in ('forward_load','load_complete'):
        actual=W.f('result',n=True)
        p.update(regs=wr(result_val(1,actual)),replays=ite(A(matches(1),neg(eq(s('specval'),actual))),f'(+ {s("replays")} 1)',s('replays')))
    elif name in ('cas_success','cas_failure'):
        p.update(regs=wr(W.f('result',n=True)),flag=W.f('success',n=True))
    return p
def initial():
    return A(I.initial(),*(eq(k,M.const(t,M.const(W.AI,'0') if t==W.AA else 'false' if t==W.AB else '0')) for k,t in SF.items()))
def full_initial():
    return A(initial(),*(eq(k,W.zero(k)) for k in W.CT))
def inv(c='u',n=False):
    stage=s('stage',c,n); busy=W.b(c,n); bk=W.op(c,n)
    # Decoding of the current head at the post-state; avoid textual
    # substitution of register arrays or bound variable names.
    curr=s('pc',c,n)
    def dec(k): return sel(sel('prog_'+k,c),curr)
    def rg(i): return sel(s('regs',c,n),f'(mod {i} G)')
    opc=dec('opcode'); a=ite(eq(opc,'4'),'0',f'(+ {rg(dec("ra"))} {dec("imm")})')
    dat=rg(ite(eq(opc,'3'),dec('rc'),dec('rb')))
    ex=rg(dec('rb'))
    mem=A(validpc(curr),B.is_(opc,1,2,3,4),M.line(a))
    return A(B.is_(stage,0,1,2,3,4),
      *(f'(<= 0 {s(k,c,n)})' for k in ('retired','traps','replays')),
      eq(I.pending(c,n),eq(stage,'1')),
      eq(A(busy,B.is_(bk,1,3)),eq(stage,'2')),
      imp(eq(stage,'1'),A(mem,eq(I.v('kind',c,n),opc),eq(I.v('addr',c,n),a),
          eq(I.v('data',c,n),dat),eq(I.v('expected',c,n),ex))),
      imp(eq(stage,'2'),A(mem,B.is_(opc,1,3),eq(bk,opc),eq(W.target(c,n),a))),
      imp(eq(stage,'3'),A(validpc(curr),eq(opc,'6'))))
def stage(k): return eq(s('stage'),str(k))
def ext(p=False):
    return A('ext_valid',eq('ext_kind',op()),eq('ext_addr',addr()),eq('ext_data',data()),eq('ext_expected',expected())) if p else neg('ext_valid')
def patches(p):
    return A(*(eq(k+'_n',put(k[2:],p[k[2:]]) if k[2:] in p else k) for k in SF))
def variants(name):
    """Variants of an actual old CPU tick, or exact non-CPU stutter."""
    if name not in I.CPU_NAMES:
        yield 'remote','true',{},'stutter';return
    if name not in I.ACCEPT and name not in I.ASYNC_DONE:
        # A legal memory head is captured piggyback on an old CPU action.
        # If no branch candidate is present, try a local speculative load.
        p={'stage':'1'}
        cand=candidate(pc())
        for k,v in cand.items(): p[k]=ite(A(s('specvalid'),eq(s('specpc'),pc())),s(k),v)
        yield 'offer',A(stage(0),ismem(),ext(True)),p,'stutter'
        yield 'alu',A(stage(0),legal(),eq(op(),'5'),ext()),dict(ret(),regs=wr(result_val(5,alu()))),'alu'
        pred=ite('predict_taken',d('imm'),f'(+ {pc()} 1)')
        yield 'predict',A(stage(0),legal(),eq(op(),'6'),ext()),{'stage':'3','predpc':pred,**candidate(pred)},'stutter'
        yield 'trap',A(stage(0),fault(),ext()),{'stage':'0','pc':sel('trap_vector','u'),'epc':pc(),'cause':faultcode(),
            'intrap':'true','traps':f'(+ {s("traps")} 1)',**reset_spec()},'trap'
        yield 'halt',A(stage(0),legal(),eq(op(),'8'),ext()),dict(ret(),stage='4'),'halt'
        yield 'eret',A(stage(0),legal(),eq(op(),'9'),ext()),dict(ret(f'(+ {s("epc")} 1)'),intrap='false'),'eret'
        yield 'resolve',A(stage(3),ext()),dict(ret(branchpc()),
            specvalid=A(eq(s('predpc'),branchpc()),s('specvalid')),
            specfault=A(eq(s('predpc'),branchpc()),s('specfault'))),'branch'
        yield 'wait_accept',A(stage(1),ext()),{},'stutter'
        yield 'wait_result',A(stage(2),ext()),{},'stutter'
        yield 'halted',A(stage(4),ext()),{},'stutter'
    elif name in I.ACCEPT:
        if name in ('load_issue','cas_issue'):
            yield 'dispatch',A(stage(1),ext()),{'stage':'2'},'stutter'
        else:
            yield 'retire',A(stage(1),ext()),retire_memory(name),name
    elif name in I.ASYNC_DONE:
        yield 'retire',A(stage(2),ext()),retire_memory(name),name
def rule(name,variant,scheduled=False):
    _,guard,patch,_=variant
    return A(I.rule(name,scheduled),guard,patches(patch))
def eviction(scheduled=False): return A(E.rule(scheduled),patches({}))
def flush(scheduled=False): return A(I.flush(scheduled),patches({}))
def transition():
    return O(*(rule(n,v,True) for n in W.CASES for v in variants(n)),eviction(True),flush(True))
def reference(event):
    # Independent architectural step relation, projected onto PC, registers,
    # trap state, retirement counter and CAS flag. Memory events consume the
    # old verified TSO/PSO architectural result, not a speculative result.
    p={}
    if event!='stutter':
        if event=='trap':
            p={'pc':sel('trap_vector','u'),'epc':pc(),'cause':faultcode(),
               'intrap':'true','traps':f'(+ {s("traps")} 1)'}
        else:
            p={'pc':f'(+ {pc()} 1)','retired':f'(+ {s("retired")} 1)'}
            if event=='alu': p['regs']=wr(alu())
            if event=='branch': p['pc']=branchpc()
            if event=='eret': p.update(pc=f'(+ {s("epc")} 1)',intrap='false')
            if event in ('forward_load','load_complete','cas_success','cas_failure'):
                p['regs']=wr(W.f('result',n=True))
            if event in ('cas_success','cas_failure'): p['flag']=W.f('success',n=True)
    return A(*(eq('s_'+k+'_n',put(k,p[k]) if k in p else 's_'+k) for k in ARCH))
def program_context():
    return A('(>= P 1)','(>= G 1)',M.forall('scx',valid('scx'),validpc(sel('trap_vector','scx'))))
def declarations(scheduled=False):
    return I.declarations(scheduled)+'\n'+'\n'.join(
      ['(declare-const P Int)','(declare-const G Int)','(declare-const predict_taken Bool)',
       '(declare-const trap_vector '+W.AI+')']+
      [f'(declare-const prog_{k} {t})' for k,t in PF.items()]+
      [f'(declare-const {k}{suf} {t})' for k,t in SF.items() for suf in ('','_n')])
def goals():
    pre=A(W.preconditions(),program_context())
    ctx=A(pre,I.premise(),inv(),inv('c'))
    out={
       'initial_frontend':(A(pre,initial(),neg(inv('c'))),'unsat'),
       'initial_nonvacuity':(A(pre,initial()),'sat'),
       'memory_head_legal_at_stage1':(A(ctx,stage(1),neg(ismem())),'unsat'),
       'memory_head_legal_at_stage2':(A(ctx,stage(2),neg(ismem())),'unsat'),
       'head_partition_total':(A(ctx,stage(0),neg(O(ismem(),fault(),A(legal(),B.is_(op(),5,6,8,9))))),'unsat'),
    }
    for name in W.CASES:
        for variant in variants(name):
            label,guard,patch,event=variant
            t=A(I.simple(name),guard,patches(patch)); base=A(ctx,t)
            key=name+'/'+label
            out[key+'/frontend_induction']=(A(base,neg(inv('c',True))),'unsat')
            out[key+'/architectural_refinement']=(A(base,neg(reference(event))),'unsat')
            out[key+'/actual_contract']=(A(pre,rule(name,variant),neg(t)),'unsat')
            if name in I.CPU_NAMES:
                # The same actual CPU tick either advances a head, performs
                # its retirement/trap, or is waiting in one of the two
                # inherited bounded memory-service stages.
                out[key+'/head_stage_zero_makes_progress']=(A(base,stage(0),
                    eq(s('stage',n=True),'0'),eq(s('retired',n=True),s('retired')),
                    eq(s('traps',n=True),s('traps'))),'unsat')
                out[key+'/unresolved_branch_resolves_on_cpu_tick']=(A(base,stage(3),
                    neg(A(eq(s('stage',n=True),'0'),eq(s('pc',n=True),branchpc()),
                        eq(s('retired',n=True),f'(+ {s("retired")} 1)')))),'unsat')
            if event=='stutter':
                out[key+'/no_architectural_retirement']=(A(base,neg(eq(s('retired'),s('retired',n=True)))),'unsat')
            if label=='resolve':
                out[key+'/wrong_path_discarded']=(A(base,neg(eq(s('predpc'),branchpc())),O(s('specvalid',n=True),s('specfault',n=True))),'unsat')
            if label in ('predict','trap','resolve'):
                out[key+'/no_speculative_memory_publication']=(A(base,neg(eq('w_ref','w_ref_n'))) if name!='store_publish' else 'false','unsat')
            if event in ('forward_load','load_complete'):
                out[key+'/mismatch_uses_authoritative_result']=(A(base,matches(1),neg(eq(s('specval'),W.f('result',n=True))),
                    neg(A(eq(sel(s('regs',n=True),f'(mod {d("rd")} G)'),W.f('result',n=True)),
                    eq(s('replays',n=True),f'(+ {s("replays")} 1)')))),'unsat')
            if label=='trap':
                out[key+'/precise_exception']=(A(base,neg(A(eq(s('regs',n=True),s('regs')),eq(s('epc',n=True),pc()),
                   eq(s('pc',n=True),sel('trap_vector','u')),eq(s('retired',n=True),s('retired'))))),'unsat')
    # For every admissible previous CPU action the frontend chooses a
    # variant. Input ext is internally generated, never an adversarial port.
    for name in I.CPU_NAMES:
        base,guard,_=W.CASES[name]
        old=A(W.local_cpu_guard(base),guard,I.policy(name))
        if base.startswith('ask_'): old=A(old,W.b())
        gs=[]
        for _,g,_,_ in variants(name):
            # Instantiate the internally supplied input consistently in
            # the guard. No substitution of a bound variable is necessary.
            gs.append(B.repl(g,{'ext_valid':'true' if name not in I.ACCEPT and name not in I.ASYNC_DONE else 'false',
                'ext_kind':op(),'ext_addr':addr(),'ext_data':data(),'ext_expected':expected()}))
        # ext=False variants must also be considered for the nonoffer path.
        for _,g,_,_ in variants(name):
            gs.append(B.repl(g,{'ext_valid':'false'}))
        out[name+'/frontend_choice_total']=(A(ctx,old,neg(O(*gs))),'unsat')
    out['eviction_frames_architecture']=(A(pre,eviction(),neg(patches({}))),'unsat')
    out['hierarchy_frames_architecture']=(A(pre,flush(),neg(patches({}))),'unsat')
    # Positive witnesses for wrong-path prediction and private speculative
    # load candidate. These are invariant-level, not reachable litmus tests.
    out['branch_misprediction_possible']=(A(pre,stage(0),legal(),eq(op(),'6'),neg(eq(d('imm'),f'(+ {pc()} 1)')),
        neg(eq(reg(d('ra')),'0')),'predict_taken'),'sat')
    out['private_load_candidate_possible']=(A(pre,stage(0),spec_load(pc())),'sat')
    return out
def run(output,timeout):
    out=Path(output);out.mkdir(parents=True,exist_ok=True);results=[]
    for name,(goal,expected) in goals().items():
        script=f'(set-option :timeout {timeout})\n'+declarations()+f'\n(assert {goal})\n(check-sat)\n'
        p=out/(name+'.smt2');p.parent.mkdir(parents=True,exist_ok=True);p.write_text(script)
        print('checking',name,flush=True);status,version=z3_eval(script);p.with_suffix('.stdout').write_text(status+'\n')
        results.append(dict(name=name,status=status,expected=expected,passed=status==expected,sha256=hashlib.sha256(script.encode()).hexdigest()))
        if status!=expected: print('FAILED',name,status,expected,flush=True)
    report=dict(passed=all(r['passed'] for r in results),checks=results,solver=version,scope='Mini-ISA, in-order retirement, private speculative candidate, precise synchronous exceptions')
    (out/'summary.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(dict(passed=report['passed'],checks=len(results),solver=version)),flush=True);return report
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--output-dir',type=Path,required=True);p.add_argument('--timeout-ms',type=int,default=10000);args=p.parse_args();raise SystemExit(0 if run(args.output_dir,args.timeout_ms)['passed'] else 1)
