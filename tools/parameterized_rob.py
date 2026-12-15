"""Parameterized reorder buffer with dependency-aware execution.

In-order architectural retirement is inherited from the mini-ISA. A finite
ROB holds predicted-path dynamic entries, executes independent younger
instructions, and discards the suffix on a control-flow mismatch. Results
are candidates: the architectural head always validates against its
reference semantics. No speculative store or CAS commits.
"""
import argparse,hashlib,json
from pathlib import Path
import parameterized_eviction_service as E
import parameterized_miniisa as S
import parameterized_instruction as I
import parameterized_weak_memory as W
import parameterized_multiline as M
import parameterized_line as B
from parameterized_progress import A,O,neg,eq,imp,ite,sel,store,valid,ZERO,z3_eval

AB2='(Array Int (Array Int Bool))'
RF={'r_len':W.AI,'r_pc':W.AA,'r_id':W.AA,'r_next':W.AI,'r_done':AB2,'r_value':W.AA,'r_address':W.AA}
def r(k,c='u',n=False): return sel('r_'+k+('_n' if n else ''),c)
def at(k,j,c='u',n=False): return sel(r(k,c,n),j)
def live(j,c='u',n=False): return A(f'(<= 0 {j})',f'(< {j} {r("len",c,n)})')
def dec(k,j,c='u'): return S.d(k,at('pc',j,c),c)
def op(j,c='u'): return dec('opcode',j,c)
def dest(j,c='u'): return f'(mod {dec("rd",j,c)} G)'
def writer(j,c='u'): return B.is_(op(j,c),1,3,5)
def source(j,key): return f'(mod {dec(key,j)} G)'
def producer(p,j,reg):
    return A(live(p),f'(< {p} {j})',writer(p),eq(dest(p),reg))
def newest(p,j,reg):
    return A(producer(p,j,reg),M.forall('rp',A(producer('rp',j,reg),f'(> rp {p})'),'false'))
def operand(j,key,p):
    reg=source(j,key)
    return A(O(A(eq(p,'(- 1)'),M.forall('rp',producer('rp',j,reg),'false')),
               A(newest(p,j,reg),at('done',p))))
def val(j,key,p): return ite(eq(p,'(- 1)'),sel(S.s('regs'),source(j,key)),at('value',p))
def add(j): return f'(+ {val(j,"ra","prod_a")} {val(j,"rb","prod_b")} {dec("imm",j)})'
def address(j): return f'(+ {val(j,"ra","prod_a")} {dec("imm",j)})'
def execute_guard(j='exec_j'):
    o=op(j); operands=A(operand(j,'ra','prod_a'),imp(B.is_(o,2,5),operand(j,'rb','prod_b')))
    return A(live(j),neg(at('done',j)),S.validpc(at('pc',j)),B.is_(o,1,2,5,6),
             operands,imp(B.is_(o,1,2),M.line(address(j))))
def local_load(j):
    a=address(j); mode=sel(sel('g_mode',a),'u')
    return A(eq(op(j),'1'),W.no_match(a),O(B.is_(mode,1,2,3),A('moesi',eq(mode,'4'))),
             M.forall('rp',A(live('rp'),f'(< rp {j})'),neg(B.is_(op('rp'),2,3,4))))
def spec_miss_guard(j='exec_j'):
    # Younger loads may issue across older loads/ALU/branches, but not
    # unresolved stores, CAS or fences. The load is always revalidated.
    return A(execute_guard(j),eq(op(j),'1'),eq(sel(sel('g_mode',address(j)),'u'),'0'),W.no_match(address(j)),
             M.forall('rp',A(live('rp'),f'(< rp {j})'),neg(B.is_(op('rp'),2,3,4))))
def exec_value(j):
    o=op(j)
    return ite(eq(o,'5'),add(j),ite(eq(o,'2'),val(j,'rb','prod_b'),ite(eq(o,'6'),
         ite(eq(val(j,'ra','prod_a'),'0'),dec('imm',j),f'(+ {at("pc",j)} 1)'),
         W.value(address(j),sel(sel('g_val',address(j)),'u')))))
def initial():
    fields={k:M.const(t,M.const(W.AI,'0') if t==W.AA else M.const(W.AB,'false') if t==AB2 else '1' if k in ('r_len','r_next') else '0') for k,t in RF.items()}
    return A(E.initial(),*(eq(k,v) for k,v in fields.items()))
def inv(c='u',n=False):
    length=r('len',c,n); nxt=r('next',c,n)
    return A(f'(<= 1 {length})',f'(<= {length} R)',f'(<= 1 {nxt})',
      eq(at('pc','0',c,n),S.s('pc',c,n)),
      M.forall('ri',live('ri',c,n),A(f'(<= 0 {at("id","ri",c,n)})',f'(< {at("id","ri",c,n)} {nxt})',
        M.forall('rj',A(live('rj',c,n),'(< ri rj)'),f'(< {at("id","ri",c,n)} {at("id","rj",c,n)})'))))
def put(k,v): return store('r_'+k,'u',v)
def patchrel(p):
    return A(*(eq(k+'_n',put(k[2:],p[k[2:]]) if k[2:] in p else k) for k in RF))
def nextpc():
    j=f'(- {r("len")} 1)'
    return ite(A(eq(op(j),'6'),'rob_predict_taken'),dec('imm',j),f'(+ {at("pc",j)} 1)')
def advance():
    # At retirement/trap, retain only a suffix whose first PC is correct.
    # An explicit trap or ERET flushes all younger entries, even if PCs match.
    keep=A(f'(> {r("len")} 1)',eq(at('pc','1'),S.s('pc',n=True)),
           eq(S.s('traps',n=True),S.s('traps')),neg(eq(S.op(),'9')),neg(eq(S.op(),'8')))
    p={'len':ite(keep,f'(- {r("len")} 1)','1'),'next':ite(keep,r('next'),f'(+ {r("next")} 1)')}
    for k,default in [('pc',S.s('pc',n=True)),('id',r('next')),('done','false'),('value','0'),('address','0')]:
        # Preserve executed younger entries when the retired writer's
        # predicted value matches the architectural result. Otherwise
        # invalidate their result bits and recompute dependency chains.
        tail=M.lam('ri',at(k,'(+ ri 1)'))
        if k=='done':
            correct=O(neg(writer('0')),A(at('done','0'),eq(at('value','0'),sel(S.s('regs',n=True),dest('0')))))
            tail=ite(correct,tail,M.const(W.AB,'false'))
        p[k]=ite(keep,tail,store(r(k),'0',default))
    return p
def work(kind):
    if kind=='fetch':
        j=r('len')
        return A(f'(< {j} R)',patchrel({'len':f'(+ {j} 1)','next':f'(+ {r("next")} 1)',
            'pc':store(r('pc'),j,nextpc()),'id':store(r('id'),j,r('next')),
            'done':store(r('done'),j,'false'),'value':store(r('value'),j,'0'),'address':store(r('address'),j,'0')}))
    if kind=='execute':
        j='exec_j'
        return A(execute_guard(j),O(neg(eq(op(j),'1')),local_load(j)),
            patchrel({'done':store(r('done'),j,'true'),'value':store(r('value'),j,exec_value(j)),
                      'address':store(r('address'),j,address(j))}))
    if kind=='idle': return patchrel({})
    raise ValueError(kind)
def advanced(): return O(neg(eq(S.s('retired'),S.s('retired',n=True))),neg(eq(S.s('traps'),S.s('traps',n=True))))
def work_relation(cpu=True):
    if not cpu: return patchrel({})
    return O(A(advanced(),patchrel(advance())),
             A(neg(advanced()),*(eq(S.s(k),S.s(k,n=True)) for k in ('pc','regs','retired','traps')),
                 O(*(work(k) for k in ('fetch','execute','idle')))))
def candidate_map(variant):
    # Feed the executed ROB head into the existing authoritative
    # validation logic. This affects only private speculative fields.
    event=variant[3]
    if event not in ('forward_load','load_complete','alu'): return {}
    use=A(at('done','0'),eq(at('pc','0'),S.pc()),eq(op('0'),'5' if event=='alu' else '1'))
    return { 's_specvalid':store('s_specvalid','u',ite(use,'true',S.s('specvalid'))),
             's_specpc':store('s_specpc','u',ite(use,S.pc(),S.s('specpc'))),
             's_specop':store('s_specop','u',ite(use,op('0'),S.s('specop'))),
             's_specval':store('s_specval','u',ite(use,at('value','0'),S.s('specval'))) }
def old_rule(name,variant,scheduled=False):
    mapping=candidate_map(variant)
    raw=E.rule(name,variant,scheduled)
    return B.repl(raw,mapping) if mapping else raw
def rule(name,variant,scheduled=False):
    return A(old_rule(name,variant,scheduled),work_relation(name in I.CPU_NAMES))
def flush(scheduled=False): return A(E.flush(scheduled),patchrel({}))
def transition(): return O(*(rule(n,v,True) for n in W.CASES for v in S.variants(n)),flush(True))
def declarations(scheduled=False):
    return E.declarations(scheduled)+'\n'+'\n'.join(
      ['(declare-const R Int)','(declare-const exec_j Int)','(declare-const prod_a Int)','(declare-const prod_b Int)',
       '(declare-const rob_predict_taken Bool)']+
      [f'(declare-const {k}{s} {t})' for k,t in RF.items() for s in ('','_n')])
def pre(): return A(W.preconditions(),S.program_context(),'(>= R 1)')
def goals():
    ctx=A(pre(),inv(),inv('c'),imp(neg(eq('u','c')),eq(S.s('pc','c'),S.s('pc','c',True))))
    frame=A(*(eq(S.s(k),S.s(k,n=True)) for k in ('pc','regs','retired','traps')))
    out={'initial':(A(pre(),initial(),neg(inv('c'))),'unsat'),
         'initial_nonvacuity':(A(pre(),initial()),'sat'),
         'advance/induction':(A(ctx,patchrel(advance()),neg(inv('c',True))),'unsat'),
         'advance/head_correct':(A(ctx,patchrel(advance()),neg(eq(at('pc','0',n=True),S.s('pc',n=True)))),'unsat'),
         'advance/incorrect_path_flushes':(A(ctx,patchrel(advance()),f'(> {r("len")} 1)',neg(eq(at('pc','1'),S.s('pc',n=True))),
             neg(eq(r('len',n=True),'1'))),'unsat'),
         'advance/trap_flushes':(A(ctx,patchrel(advance()),neg(eq(S.s('traps'),S.s('traps',n=True))),neg(eq(r('len',n=True),'1'))),'unsat')}
    for kind in ('fetch','execute','idle'):
        t=A(ctx,frame,work(kind))
        out[kind+'/induction']=(A(t,neg(inv('c',True))),'unsat')
        out[kind+'/other_core_frame']=(A(t,neg(eq('u','c')),neg(A(*(eq(r(k[2:],'c'),r(k[2:],'c',True)) for k in RF)))),'unsat')
    out['execute/youngest_producer']=(A(ctx,execute_guard(),neg(eq('prod_a','(- 1)')),
        producer('pos','exec_j',source('exec_j','ra')),'(> pos prod_a)'),'unsat')
    out['execute/unready_dependency_rejected']=(A(ctx,execute_guard(),neg(eq('prod_a','(- 1)')),neg(at('done','prod_a'))),'unsat')
    # Concrete two-entry witness, separate from arbitrary-size induction.
    out['execute/independent_younger_alu_possible']=(A('(= N 1)','(= u 0)','(= G 2)','(= P 2)','(= R 2)',
        eq(r('len'),'2'),eq(at('pc','0'),'0'),eq(at('pc','1'),'1'),eq('exec_j','1'),
        neg(at('done','0')),neg(at('done','1')),eq(op('0'),'2'),eq(op('1'),'5'),
        eq('prod_a','(- 1)'),eq('prod_b','(- 1)'),execute_guard()),'sat')
    out['execute/does_not_retire']=(A(ctx,frame,work('execute'),neg(eq(S.s('retired'),S.s('retired',n=True)))),'unsat')
    out['miss/no_older_memory_barrier']=(A(ctx,spec_miss_guard(),live('pos'),'(< pos exec_j)',B.is_(op('pos'),2,3,4)),'unsat')
    keep=A(f'(> {r("len")} 1)',eq(at('pc','1'),S.s('pc',n=True)),
           eq(S.s('traps',n=True),S.s('traps')),neg(eq(S.op(),'9')),neg(eq(S.op(),'8')))
    head_correct=O(neg(writer('0')),A(at('done','0'),eq(at('value','0'),sel(S.s('regs',n=True),dest('0')))))
    out['advance/validated_younger_result_retained']=(A(ctx,patchrel(advance()),keep,head_correct,live('pos'),
        '(> pos 0)',at('done','pos'),neg(A(at('done','(- pos 1)',n=True),
        eq(at('value','(- pos 1)',n=True),at('value','pos'))))),'unsat')
    out['advance/mismatched_writer_invalidates_younger']=(A(ctx,patchrel(advance()),keep,neg(head_correct),
        live('pos'),'(> pos 0)',at('done','(- pos 1)',n=True)),'unsat')
    # The ROB wrapper does not restrict the original scheduled transition:
    # at a nonretirement CPU tick the idle micro-op is always a witness.
    for name in W.CASES:
        for variant in S.variants(name):
            label,guard,_,event=variant
            key=name+'/'+label
            if name not in I.CPU_NAMES:
                out[key+'/remote_frames_rob']=(A(pre(),rule(name,variant),neg(patchrel({}))),'unsat')
                continue
            # The prior step relation supplies the architecture event.
            old=A(pre(),I.simple(name),guard,S.reference(event))
            out[key+'/stutter_has_no_head_change']=(A(old,neg(advanced()),neg(frame)),'unsat')
            out[key+'/actual_rob_projection']=(A(pre(),rule(name,variant),neg(old_rule(name,variant))),'unsat')
            if candidate_map(variant):
                # The previous ISA reference semantics remain the same
                # with the ROB head supplying the speculative candidate.
                out[key+'/candidate_retirement_reference']=(A(pre(),rule(name,variant),neg(S.reference(event))),'unsat')
    return out
def run(output,timeout):
    out=Path(output);out.mkdir(parents=True,exist_ok=True);results=[]
    for name,(goal,expected) in goals().items():
        script=f'(set-option :timeout {timeout})\n'+declarations()+f'\n(assert {goal})\n(check-sat)\n'
        p=out/(name+'.smt2');p.parent.mkdir(parents=True,exist_ok=True);p.write_text(script)
        print('checking',name,flush=True);status,version=z3_eval(script);p.with_suffix('.stdout').write_text(status+'\n')
        results.append(dict(name=name,status=status,expected=expected,passed=status==expected,sha256=hashlib.sha256(script.encode()).hexdigest()))
        if status!=expected: print('FAILED',name,status,expected,flush=True)
    report=dict(passed=all(x['passed'] for x in results),checks=results,solver=version,scope='Symbolic ROB capacity, dependency-aware speculative execution, in-order reference retirement')
    (out/'summary.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(dict(passed=report['passed'],checks=len(results),solver=version)),flush=True);return report
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--output-dir',type=Path,required=True);p.add_argument('--timeout-ms',type=int,default=10000);args=p.parse_args();raise SystemExit(0 if run(args.output_dir,args.timeout_ms)['passed'] else 1)
