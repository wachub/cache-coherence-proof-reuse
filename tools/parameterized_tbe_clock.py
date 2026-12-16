"""Actual actor clock for the independent multi-TBE version-token model.

There is one directory and one receiver and command actor per line/core
pair. Logical lanes are an explicit abstraction, not physical hardware
ports. No fairness claim is made for offers not yet credited.
"""
import argparse,hashlib,json
from pathlib import Path
import parameterized_tbe as T
import parameterized_multiline as M
import parameterized_line as B
from parameterized_progress import A,O,neg,eq,ite,sel,store,valid,ZERO,z3_eval

CT={'td':'(Array Int Bool)','tn':'(Array Int (Array Int Bool))','tc':'(Array Int (Array Int Bool))'}
def actor_valid(k,l,c):
    return A(M.line(l),O(A(eq(k,'0'),eq(c,'0')),A(O(eq(k,'1'),eq(k,'2')),valid(c))))
def seen(k,l,c,s=''):
    return ite(eq(k,'0'),sel('td'+s,l),ite(eq(k,'1'),sel(sel('tn'+s,l),c),sel(sel('tc'+s,l),c)))
def all_seen(s=''):
    return M.forall('cl',M.line('cl'),A(sel('td'+s,'cl'),
        M.forall('cc',valid('cc'),A(sel(sel('tn'+s,'cl'),'cc'),sel(sel('tc'+s,'cl'),'cc')))))
def zero(k): return ZERO if k=='td' else M.const(CT[k],ZERO)
def clear(s=''): return A(*(eq(k+s,zero(k)) for k in CT))
def clock():
    k,l,c='kind','actor_line','actor_core'
    patches={'td':store('td',l,'true'),'tn':store('tn',l,store(sel('tn',l),c,'true')),
             'tc':store('tc',l,store(sel('tc',l),c,'true'))}
    return A(actor_valid(k,l,c),neg(seen(k,l,c)),
      *(eq(a+'_mark',ite(eq(k,str(i)),patches[a],a)) for i,a in enumerate(CT)),
      *(eq(a+'_n',ite(all_seen('_mark'),zero(a),a+'_mark')) for a in CT))
def scheduled(n):
    kind=str(T.actor(n)); core='0' if kind=='0' else 'u'
    return A(T.pre(),T.rule(n),eq('kind',kind),eq('actor_line','x'),eq('actor_core',core),clock())
def initial(): return A(T.initial(),clear())
def transition(): return O(*(scheduled(n) for n in T.NAMES))
def declarations():
    return T.declarations()+'\n'+'\n'.join([f'(declare-const {k} Int)' for k in ('kind','actor_line','actor_core','ak','al','ac')]+[f'(declare-const {k}{s} {v})' for k,v in CT.items() for s in ('','_mark','_n')])
def goals():
    k,l,c='kind','actor_line','actor_core'
    p=A('(>= N 1)','(>= L 1)',actor_valid(k,l,c),actor_valid('ak','al','ac'))
    before=seen('ak','al','ac'); marked=seen('ak','al','ac','_mark'); after=seen('ak','al','ac','_n')
    selected=A(eq(k,'ak'),eq(l,'al'),eq(c,'ac'))
    t=A(p,clock()); reset=all_seen('_mark')
    unseen=M.exists('kk',A('(<= 0 kk)','(<= kk 2)'),M.exists('ll',M.line('ll'),M.exists('cc',valid('cc'),A(actor_valid('kk','ll','cc'),neg(seen('kk','ll','cc'))))))
    out={
      'initial_unseen':(A(p,clear(),before),'unsat'),
      'exact_mark':(A(t,neg(eq(marked,O(before,selected)))),'unsat'),
      'no_duplicate':(A(t,selected,before),'unsat'),
      'reset_requires_coverage':(A(t,reset,neg(marked)),'unsat'),
      'reset_clears':(A(t,reset,after),'unsat'),
      'no_reset_keeps_mark':(A(t,neg(reset),neg(eq(marked,after))),'unsat'),
      'nonfull_between_ticks':(A(t,all_seen('_n')),'unsat'),
      'unseen_exists':(A(p,neg(all_seen()),neg(unseen)),'unsat'),
      'round_covers_line_actors':(A(T.pre(),reset,neg(A(sel('td_mark','ell'),sel(sel('tn_mark','ell'),'c'),sel(sel('tc_mark','ell'),'c')))),'unsat')}
    for n in T.NAMES:
        kind=str(T.actor(n));core='0' if kind=='0' else 'u';s=scheduled(n)
        out[n+'/actual_actor_marked']=(A(s,neg(seen(kind,'x',core,'_mark'))),'unsat')
        out[n+'/actual_actor_was_unseen']=(A(s,seen(kind,'x',core)),'unsat')
    return out
def run(output,timeout):
    output=Path(output);output.mkdir(parents=True,exist_ok=True);results=[]
    for name,(goal,expected) in goals().items():
        script=f'(set-option :timeout {timeout})\n'+declarations()+f'\n(assert {goal})\n(check-sat)\n'
        path=output/(name+'.smt2');path.parent.mkdir(parents=True,exist_ok=True);path.write_text(script)
        status,version=z3_eval(script);path.with_suffix('.stdout').write_text(status+'\n')
        results.append(dict(name=name,status=status,expected=expected,passed=status==expected,sha256=hashlib.sha256(script.encode()).hexdigest()))
        if status!=expected: print('FAILED',name,status,expected,flush=True)
    report=dict(passed=all(r['passed'] for r in results),checks=results,solver=version,scope='Multi-TBE logical line/core actor clock')
    (output/'summary.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(dict(passed=report['passed'],checks=len(results),solver=version)),flush=True);return report
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--output-dir',required=True);p.add_argument('--timeout-ms',type=int,default=10000);args=p.parse_args()
    raise SystemExit(0 if run(args.output_dir,args.timeout_ms)['passed'] else 1)
