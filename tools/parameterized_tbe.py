"""CHI-inspired finite transaction-buffer layer over the symbolic line backend.

Each core has T positive request slots. A slot is free, credited or active.
A credit binds an address and opcode; the matching line/core CPU actor must
issue it next. Distinct lines may have concurrent transactions on one core.
Snoop/network actors do not allocate request slots. This is a version-token
backend extension, not integrated ROB/TSO/PSO or CHI wire compatibility.
"""
import argparse, hashlib, json
from pathlib import Path
import parameterized_line as B
import parameterized_multiline as M
from parameterized_progress import A,O,neg,eq,imp,ite,sel,store,valid,NONE,z3_eval

LF={'t_'+k:f'(Array Int {v})' for k,v in B.F.items()}
PF={'tb_'+k:'(Array Int (Array Int Int))' for k in ('state','line','op','epoch','reverse')}
F={**LF,**PF}
def f(k,n=False): return k+('_n' if n else '')
def row(k,c='u',n=False): return sel(f('tb_'+k,n),c)
def tb(k,j,c='u',n=False): return sel(row(k,c,n),j)
def rev(l,c='u',n=False): return tb('reverse',l,c,n)
def slot(j): return A(f'(<= 0 {j})',f'(< {j} T)')
def project(l,n=False): return {k:sel(f('t_'+k,n),l) for k in B.F}
def at(expr,l,n=False): return B.repl(expr,project(l,n))
def busy(l,c='u',n=False): return sel(project(l,n)['busy'],c)
def opcode(l,c='u',n=False): return sel(project(l,n)['op'],c)
def update(k,j,v): return store('tb_'+k,'u',store(row(k),j,v))
def pre(): return A('(>= N 1)','(>= L 1)','(>= T 1)',valid('u'),valid('c'),M.line('x'),M.line('ell'),slot('s'),slot('j'))
def pool_inv(c='u',n=False):
    # Two directions of the inverse mapping. Occupied slots (including
    # credits) bind unique lines; an active line has exactly one slot.
    j='ts'; l='tl'; st=tb('state',j,c,n); a=tb('line',j,c,n)
    r=rev(l,c,n); rs=tb('state',r,c,n)
    return A(M.forall(j,slot(j),A(B.is_(st,0,1,2),f'(<= 0 {tb("epoch",j,c,n)})',
          imp(neg(eq(st,'0')),A(M.line(a),eq(rev(a,c,n),j),B.is_(tb('op',j,c,n),1,2,3))))),
        M.forall(l,M.line(l),A(O(eq(r,NONE),A(slot(r),B.is_(rs,1,2),eq(tb('line',r,c,n),l))),
           eq(busy(l,c,n),A(slot(r),eq(rs,'2'))),
           imp(busy(l,c,n),eq(opcode(l,c,n),tb('op',r,c,n))))))
def initial():
    init=M.line_init()
    return A(*(eq('t_'+k,M.const(LF['t_'+k],init[k])) for k in B.F),
      *(eq(k,M.const(v,M.const('(Array Int Int)',NONE if k in ('tb_reverse','tb_line') else '0'))) for k,v in PF.items()))
def relation(p):
    return A(*(eq(f(k,True),p.get(k,k)) for k in F))
def local_guard(n,l='x'):
    g=M.RULES[n][0]
    if n in M.DIR and n!='bulk_ack': g=A(neg(M.RULES['bulk_ack'][0]),g)
    return at(g,l)
def managed(l='x'): return O(*(local_guard(n,l) for n in M.MANAGED))
def credited(l='x'):
    r=rev(l)
    return A(slot(r),eq(tb('state',r),'1'))
def credit_patch():
    return {'tb_state':update('state','s','1'),'tb_line':update('line','s','x'),
            'tb_op':update('op','s','newop'),'tb_reverse':update('reverse','x','s'),
            'tb_epoch':update('epoch','s',f'(+ {tb("epoch","s")} 1)')}
def credit():
    # One accepted credit is a reserved TBE, not a promise to allocate later.
    return A(eq(rev('x'),NONE),neg(busy('x')),eq(tb('state','s'),'0'),B.is_('newop',1,2,3),
      relation(credit_patch()))
def parts(n):
    if n=='credit':
        return A(eq(rev('x'),NONE),neg(busy('x')),eq(tb('state','s'),'0'),B.is_('newop',1,2,3)),credit_patch()
    if n=='dir_idle':
        return neg(M.exists('du',valid('du'),B.repl(O(*(local_guard(k) for k in M.DIR)),{'u':'du'}))),{}
    if n=='net_idle': return neg(O(*(local_guard(k) for k in M.NET))),{}
    if n=='cpu_idle': return A(neg(managed()),neg(credited()),neg(eq(project('x')['hold'],'u'))),{}
    guard=local_guard(n); p={ 't_'+k:store('t_'+k,'x',at(v,'x')) for k,v in M.RULES[n][1].items()}
    if n=='issue':
        guard=A(guard,credited(),eq('s',rev('x')),eq('newop',tb('op','s')))
        p['tb_state']=update('state','s','2')
    if n.startswith('complete_'):
        guard=A(guard,eq('s',rev('x')),slot('s'),eq(tb('state','s'),'2'))
        p.update(tb_state=update('state','s','0'),tb_reverse=update('reverse','x',NONE))
    return guard,p
def rule(n):
    g,p=parts(n)
    return A(g,relation(p))
def successor(n):
    g,p=parts(n)
    return B.repl(rule(n),{f(k,True):p.get(k,k) for k in F})
NAMES=['credit']+M.NAMES
def actor(n): return 0 if n in M.DIR+['dir_idle'] else 1 if n in M.NET+['net_idle'] else 2
def transition(): return O(*(rule(n) for n in NAMES))
def declarations():
    return '\n'.join([f'(declare-const {k} Int)' for k in ('N','L','T','u','c','s','j','x','ell','newop')]+['(declare-const moesi Bool)']+[f'(declare-const {f(k,n)} {v})' for k,v in F.items() for n in (False,True)])
def local_induction_goals():
    """Recheck the exact single-line theorem in its original vocabulary.

    The actual_line_projection and off_line_frame gates in goals() supply
    the substitution and frame premises. Do not mix pool quantifiers into
    these lemmas. The line rule guard is the original, weaker guard.
    """
    out={}
    for n in NAMES:
        if n in M.RULES:
            guard,patch=M.RULES[n]
        else:
            guard,patch='true',{}
        step=A(guard,*(eq(k+'_n',patch.get(k,k)) for k in B.F))
        out[n]=(A('(>= N 1)',valid('u'),B.invariant(),step,neg(B.nxt(B.invariant()))),'unsat')
    return out

def goals():
    p=pre()
    ctx=A(p,pool_inv(),pool_inv('c'),at(B.invariant(),'x'),at(B.invariant(),'ell'))
    out={'initial_pool':(A(p,initial(),neg(pool_inv('c'))),'unsat'),
      'initial_line':(A(p,initial(),neg(at(B.invariant(),'ell'))),'unsat'),
      'initial_sat':(A(p,initial()),'sat'),
      'unique_occupied_line':(A(ctx,neg(eq('s','j')),neg(eq(tb('state','s'),'0')),neg(eq(tb('state','j'),'0')),
           eq(tb('line','s'),tb('line','j'))),'unsat'),
      'credit_cannot_overbook':(A(ctx,credit(),neg(eq(tb('state','s'),'0'))),'unsat'),
      'credit_mandatory_issue_guard':(A(ctx,credited(),eq('s',rev('x')),eq('newop',tb('op','s')),neg(local_guard('issue'))),'unsat'),
      'credit_idle_forbidden':(A(ctx,credited(),rule('cpu_idle')),'unsat'),
      'active_completion_has_slot':(A(ctx,O(*(local_guard(n) for n in M.MANAGED if n.startswith('complete_'))),
          neg(A(slot(rev('x')),eq(tb('state',rev('x')),'2')))),'unsat')}
    for n in NAMES:
        t=rule(n); c=A(ctx,t)
        out[n+'/pool_induction']=(A(c,neg(pool_inv('c',True))),'unsat')
        out[n+'/off_line_frame']=(A(c,neg(eq('x','ell')),neg(A(*(eq(v,project('ell',True)[k]) for k,v in project('ell').items())))),'unsat')
        if n in M.RULES:
            patch=M.RULES[n][1]
            expected=A(local_guard(n),*(eq(project('x',True)[k],at(patch.get(k,k),'x')) for k in B.F))
        else: expected=A(*(eq(v,project('x',True)[k]) for k,v in project('x').items()))
        out[n+'/actual_line_projection']=(A(c,neg(expected)),'unsat')
        # Observed occupied slot is never reassigned except its exact completion.
        release=A(eq('u','c'),eq('s','j'),'true' if n.startswith('complete_') else 'false')
        out[n+'/identity_persists']=(A(c,neg(eq(tb('state','j','c'),'0')),neg(release),
            neg(A(neg(eq(tb('state','j','c',True),'0')),eq(tb('epoch','j','c'),tb('epoch','j','c',True)),
              eq(tb('line','j','c'),tb('line','j','c',True)),eq(tb('op','j','c'),tb('op','j','c',True))))),'unsat')
        if n.startswith('complete_'):
            out[n+'/releases_exact_slot']=(A(c,neg(A(eq(tb('state','s',n=True),'0'),eq(rev('x',n=True),NONE)))),'unsat')
        # Construct full successor from the actual guarded assignments.
        guard,_=parts(n)
        out[n+'/constructive_successor']=(A(p,guard,neg(successor(n))),'unsat')
        if actor(n)==1:
            out[n+'/snoop_independent_of_request_pool']=(A(p,guard,neg(A(*(eq(k+'_n',k) for k in PF))),rule(n)),'unsat')
        # Full line induction is derived from three separately checked
        # premises: local_induction/n, actual_line_projection, off_line_frame.
        # Check explicitly that priority-augmented guards imply the raw
        # local guard used in the single-line theorem.
        if n in M.RULES:
            out[n+'/raw_guard_bridge']=(A(p,t,neg(at(M.RULES[n][0],'x'))),'unsat')
    # Coverage for a line/core CPU tick: a credit must be issued, a
    # managed operation must run, otherwise a legal idle exists.
    gs=[B.repl(parts(n)[0],{'s':rev('x'),'newop':tb('op',rev('x'))}) for n in M.MANAGED+['issue','cpu_idle']]
    out['cpu_choice_total']=(A(ctx,neg(O(*gs))),'unsat')
    out['net_choice_total']=(A(p,neg(O(*(parts(n)[0] for n in M.NET+['net_idle'])))),'unsat')
    # Construct an initialized sequence through the real credit and issue
    # relations: one core, two addresses, two active request slots.
    return out
def trace_goal():
    # Rename every state and step parameter between four actual steps.
    fs={**F}; decl=[]
    for i in range(5):
        decl += [f'(declare-const {k}_{i} {v})' for k,v in fs.items()]
    pieces=[B.repl(initial(),{k:k+'_0' for k in F})]
    for i,(n,l,s) in enumerate([('credit',0,0),('issue',0,0),('credit',1,1),('issue',1,1)]):
        mapping={**{k:f'{k}_{i}' for k in F},**{k+'_n':f'{k}_{i+1}' for k in F},
                 'u':'0','x':str(l),'s':str(s),'newop':'1'}
        pieces.append(B.repl(rule(n),mapping))
    pieces.extend([sel(sel('t_busy_4','0'),'0'),sel(sel('t_busy_4','1'),'0'),
        eq(sel(sel('tb_state_4','0'),'0'),'2'),eq(sel(sel('tb_state_4','0'),'1'),'2')])
    return '\n'.join(decl),A('(= N 1)','(= L 2)','(= T 2)',*pieces)
def run(output,timeout):
    output=Path(output);output.mkdir(parents=True,exist_ok=True)
    checks={k:(declarations(),g,e) for k,(g,e) in goals().items()}
    checks.update({'local_induction/'+n:(B.declarations(),g,e) for n,(g,e) in local_induction_goals().items()})
    d,g=trace_goal();checks['reachable_two_outstanding']=(declarations()+'\n'+d,g,'sat')
    results=[]
    for name,(decl,goal,expected) in checks.items():
        script=f'(set-option :timeout {timeout})\n{decl}\n(assert {goal})\n(check-sat)\n'
        path=output/(name+'.smt2');path.parent.mkdir(parents=True,exist_ok=True);path.write_text(script)
        status,version=z3_eval(script);path.with_suffix('.stdout').write_text(status+'\n')
        results.append(dict(name=name,status=status,expected=expected,passed=status==expected,sha256=hashlib.sha256(script.encode()).hexdigest()))
        if status!=expected: print('FAILED',name,status,expected,flush=True)
    statuses={r['name']:r['passed'] for r in results}
    derived=[]
    for n in NAMES:
        dependencies=['local_induction/'+n,n+'/actual_line_projection',n+'/off_line_frame']
        if n in M.RULES: dependencies.append(n+'/raw_guard_bridge')
        derived.append(dict(name=n+'/line_induction',method='pointwise projection, substitute local theorem at x; frame at ell != x',dependencies=dependencies,passed=all(statuses.get(k,False) for k in dependencies)))
    report=dict(passed=all(r['passed'] for r in results) and all(r['passed'] for r in derived),checks=results,derived=derived,solver=version,scope='Multiple version-token backend transactions, finite TBE credits, no integrated ISA/order claim')
    (output/'summary.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(dict(passed=report['passed'],checks=len(results),derived=len(derived),solver=version)),flush=True)
    return report
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--output-dir',required=True);p.add_argument('--timeout-ms',type=int,default=10000);args=p.parse_args()
    raise SystemExit(0 if run(args.output_dir,args.timeout_ms)['passed'] else 1)
