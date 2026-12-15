"""Symbolic N,L composition of the verified version-token line controller.
Every transition is a guarded assignment to nested arrays and shared CPU
state. SMT proves pointwise projection to a line step or actor-labelled idle.
"""
import argparse, json, hashlib
from pathlib import Path
import parameterized_line as B
from parameterized_progress import A,O,neg,eq,imp,ite,sel,store,valid,NONE,ZERO,z3_eval

CPU={'busy':'(Array Int Bool)','op':'(Array Int Int)','target':'(Array Int Int)'}
LF={k:t for k,t in B.F.items() if k not in ('busy','op')}
F={**{'g_'+k:t for k,t in CPU.items()},**{'g_'+k:f'(Array Int {t})' for k,t in LF.items()}}
RULES={n:(g,p) for n,g,p in B.rules()}
DIR=[n for n in RULES if n.startswith(('start_','grant_','accept_wb_')) or n in ('bulk_ack','accept_gack')]
NET=[n for n in RULES if n.startswith(('recall_','deliver_')) or n=='invalidate']
MANAGED=[n for n in RULES if n.startswith(('ask_','complete_'))]
CPU_RULES=MANAGED+['issue']
NAMES=DIR+NET+CPU_RULES+['dir_idle','net_idle','cpu_idle']
if set(RULES)-set(NAMES)!={'accept_ack','other_stutter'}:
    raise ValueError('Unclassified line rule; single ack is replaced by bulk')

def line(i): return A(f'(<= 0 {i})',f'(< {i} L)')
def lam(i,body): return f'(lambda (({i} Int)) {body})'
def const(t,v): return f'((as const {t}) {v})'
def g(k,n=False): return 'g_'+k+('_n' if n else '')
def cpu(k,i='u',n=False): return sel(g(k,n),i)
def busy_at(l,i,n=False): return A(cpu('busy',i,n),eq(cpu('target',i,n),l))
def project(l,n=False):
    return {**{k:sel(g(k,n),l) for k in LF},'busy':lam('idx',busy_at(l,'idx',n)),'op':lam('idx',ite(busy_at(l,'idx',n),cpu('op','idx',n),'0'))}
def at(form,l,n=False): return B.repl(form,project(l,n))
def same(l): return A(*(eq(project(l)[k],project(l,True)[k]) for k in B.F))
def forall(var,domain,body): return f'(forall (({var} Int)) {imp(domain,body)})'
def exists(var,domain,body): return f'(exists (({var} Int)) {A(domain,body)})'
def cpu_inv(n=False):
    b=cpu('busy','ci',n); op=cpu('op','ci',n)
    return forall('ci',valid('ci'),A(line(cpu('target','ci',n)),imp(b,B.is_(op,1,2,3)),imp(neg(b),eq(op,'0'))))
def line_init():
    return {**{k:ZERO for k in B.BOOL},**{k:const('(Array Int Int)','0') for k in B.INT},**{k:NONE for k in ('owner','tx','hold')},**{k:'0' for k in ('phase','kind','mem','latest','rr')}}
def invariant(n=False):
    return A(cpu_inv(n),forall('ln',line('ln'),at(B.invariant(),'ln',n)))

def initial():
    init=line_init(); return A(eq(g('busy'),ZERO),eq(g('op'),const(CPU['op'],'0')),eq(g('target'),const(CPU['target'],'0')),*(eq(g(k),const(F[g(k)],init[k])) for k in LF))
def local_guard(name,l):
    guard=RULES[name][0]
    if name in DIR and name!='bulk_ack': guard=A(neg(RULES['bulk_ack'][0]),guard)
    return at(guard,l)
def any_dir(l): return exists('who',valid('who'),B.repl(O(*(local_guard(n,l) for n in DIR)),{'u':'who'}))
def managed(l): return O(*(local_guard(n,l) for n in MANAGED))
def no_managed(l): return A(neg(eq(sel(g('hold'),l),'u')),neg(managed(l)))
def local_idle(kind,l):
    if kind=='dir_idle': return neg(any_dir(l))
    if kind=='net_idle': return neg(O(*(local_guard(n,l) for n in NET)))
    if kind=='cpu_idle': return no_managed(l)
    raise ValueError(kind)

def line_relation(name,l):
    if name.endswith('_idle'): return A(local_idle(name,l),same(l))
    guard=local_guard(name,l); patch=RULES[name][1]; pr=project(l)
    return A(guard,*(eq(project(l,True)[k],B.repl(patch.get(k,k),pr)) for k in B.F))
def global_rule(name):
    """x is the affected line, u the acting core (directory witness for DIR)."""
    if name in ('dir_idle','net_idle','cpu_idle'):
        guard=local_idle(name,'x'); patch={}
        if name=='cpu_idle': guard=A(eq('x',cpu('target')),guard)
    else:
        guard=local_guard(name,'x'); lp=RULES[name][1]
        patch={g(k):store(g(k),'x',at(v,'x')) for k,v in lp.items() if k in LF}
        if name=='issue':
            guard=A(neg(cpu('busy')),guard)
            patch.update({g('busy'):store(g('busy'),'u','true'),g('op'):store(g('op'),'u','newop'),g('target'):store(g('target'),'u','x')})
        elif name in MANAGED:
            guard=A(busy_at('x','u'),guard)
            if name.startswith('complete_'):
                patch.update({g('busy'):store(g('busy'),'u','false'),g('op'):store(g('op'),'u','0')})
    return guard,A(guard,*(eq(k+'_n',patch.get(k,k)) for k in F))

def declarations():
    return '\n'.join([f'(declare-const {k} Int)' for k in ('N','L','x','ell','other','u','c','newop')]+['(declare-const moesi Bool)']+[f'(declare-const {k}{s} {t})' for k,t in F.items() for s in ('','_n')])
def goals():
    pre=A('(>= N 1)','(>= L 1)',valid('u'),valid('c'),line('ell'),line('x'),line('other'))
    # Instantiate the quantified global invariant at the arbitrary lines needed.
    inv=lambda l:at(B.invariant(),l)
    ctx=A(pre,cpu_inv(),inv('x'),inv('ell'))
    init=line_init()
    out={'initial_cpu':(A(pre,initial(),neg(cpu_inv())), 'unsat'),
         'initial_projection':(A(pre,initial(),neg(A(*(eq(project('ell')[k],v) for k,v in init.items())))), 'unsat'),
         'initial_nonvacuity':(A(pre,initial()),'sat'),
         'pending_implies_global_target':(A(ctx,sel(project('ell')['pending'],'c'),neg(busy_at('ell','c'))),'unsat'),
         'hold_implies_global_target':(A(ctx,eq(project('ell')['hold'],'c'),neg(busy_at('ell','c'))),'unsat'),
         'distinct_lines_cannot_hold_same_core':(A(pre,neg(eq('x','ell')),eq(project('x')['hold'],'c'),eq(project('ell')['hold'],'c'),imp(eq(project('x')['hold'],'c'),busy_at('x','c')),imp(eq(project('ell')['hold'],'c'),busy_at('ell','c'))),'unsat'),
         'distinct_lines_cannot_have_same_pending_core':(A(pre,neg(eq('x','ell')),sel(project('x')['pending'],'c'),sel(project('ell')['pending'],'c'),imp(sel(project('x')['pending'],'c'),busy_at('x','c')),imp(sel(project('ell')['pending'],'c'),busy_at('ell','c'))),'unsat')}
    for name in NAMES:
        guard,T=global_rule(name); base=A(ctx,T)
        out[name+'/cpu_invariant']=(A(base,neg(cpu_inv(True))),'unsat')
        out[name+'/same_line_projection']=(A(base,eq('x','ell'),neg(line_relation(name,'ell'))),'unsat')
        # Preserve the SAME CPU actor for an unrelated-line CPU tick.
        other=A(same('ell'),local_idle('cpu_idle','ell')) if name in CPU_RULES+['cpu_idle'] else same('ell')
        out[name+'/other_line_projection']=(A(base,neg(eq('x','ell')),neg(other)),'unsat')
        comp=A(eq('u','c'),'true' if name.startswith('complete_') else 'false')
        out[name+'/busy_persists']=(A(base,cpu('busy','c'),neg(comp),neg(cpu('busy','c',True))),'unsat')
        out[name+'/command_identity']=(A(base,cpu('busy','c'),cpu('busy','c',True),neg(A(eq(cpu('target','c'),cpu('target','c',True)),eq(cpu('op','c'),cpu('op','c',True))))),'unsat')
    out['cpu_idle_requires_no_target_work']=(A(ctx,cpu('busy'),eq(cpu('target'),'ell'),eq('x',cpu('target')),local_idle('cpu_idle','x'),managed('ell')),'unsat')
    out['held_cpu_idle_impossible']=(A(ctx,eq(project('ell')['hold'],'u'),eq('x',cpu('target')),local_idle('cpu_idle','x')),'unsat')
    # Local choice coverage (explicit guarded assignments provide successors).
    out['directory_choice_total']=(A(pre,neg(O(any_dir('ell'),local_idle('dir_idle','ell')))),'unsat')
    out['network_choice_total']=(A(pre,neg(O(*(local_guard(n,'ell') for n in NET),local_idle('net_idle','ell')))),'unsat')
    out['cpu_choice_total_at_target']=(A(ctx,eq('x',cpu('target')),neg(O(managed('x'),local_idle('cpu_idle','x')))),'unsat')
    # With no managed action on a target line, a CPU tick is legal idle even
    # if it does not accept a new optional input.
    out['cpu_target_always_valid']=(A(pre,cpu_inv(),neg(line(cpu('target')))),'unsat')
    return out

# Three symbolic visitation masks for the actual N+L+NL actors.
CT={'sd':'(Array Int Bool)','sn':'(Array Int (Array Int Bool))','sc':'(Array Int Bool)'}
def actor_valid(k,l,c):
    return O(A(eq(k,'0'),line(l),eq(c,'0')),A(eq(k,'1'),line(l),valid(c)),A(eq(k,'2'),eq(l,'0'),valid(c)))
def seen(k,l,c,s=''):
    return ite(eq(k,'0'),sel('sd'+s,l),ite(eq(k,'1'),sel(sel('sn'+s,l),c),sel('sc'+s,c)))
def all_seen(s=''):
    return A(forall('cl',line('cl'),sel('sd'+s,'cl')),forall('cc',valid('cc'),sel('sc'+s,'cc')),forall('cl',line('cl'),forall('cc',valid('cc'),sel(sel('sn'+s,'cl'),'cc'))))
def clear(s=''):
    return A(eq('sd'+s,ZERO),eq('sc'+s,ZERO),eq('sn'+s,const(CT['sn'],ZERO)))
def clock_declarations():
    return '\n'.join([f'(declare-const {k} Int)' for k in ('N','L','kind','x','u','akind','al','ac')]+[f'(declare-const {k}{s} {t})' for k,t in CT.items() for s in ('','_mark','_n')])
def clock_relation():
    step=A(neg(seen('kind','actor_line','actor_core')),eq('sd_mark',ite(eq('kind','0'),store('sd','actor_line','true'),'sd')),eq('sn_mark',ite(eq('kind','1'),store('sn','actor_line',store(sel('sn','actor_line'),'actor_core','true')),'sn')),eq('sc_mark',ite(eq('kind','2'),store('sc','actor_core','true'),'sc')))
    reset=all_seen('_mark'); zero={'sd':ZERO,'sc':ZERO,'sn':const(CT['sn'],ZERO)}
    return A(actor_valid('kind','actor_line','actor_core'),step,*(eq(k+'_n',ite(reset,zero[k],k+'_mark')) for k in CT))

def scheduled_rule(name):
    # x/u identify the transition; actor_line/core identify its real tick.
    # A directory's recipient u is NOT the identity of the directory actor.
    _,T=global_rule(name)
    kind,al,ac=('0','x','0') if name in DIR+['dir_idle'] else ('1','x','u') if name in NET+['net_idle'] else ('2','0','u')
    return A(line('x'),valid('u'),eq('kind',kind),eq('actor_line',al),eq('actor_core',ac),T,clock_relation())

def global_transition():
    return O(*(scheduled_rule(name) for name in NAMES))

def joint_declarations():
    # Avoid redeclaring N,L,x,u, already declared by the protocol.
    extras=[f'(declare-const {k} Int)' for k in ('kind','actor_line','actor_core','akind','al','ac')]
    extras += [f'(declare-const {k}{s} {t})' for k,t in CT.items() for s in ('','_mark','_n')]
    return declarations()+'\n'+'\n'.join(extras)

def joint_goals():
    pre=A('(>= N 1)','(>= L 1)',line('ell'),valid('c'))
    out={}
    for name in NAMES:
        k,al,ac=('0','x','0') if name in DIR+['dir_idle'] else ('1','x','u') if name in NET+['net_idle'] else ('2','0','u')
        step=scheduled_rule(name)
        out[name+'/actual_actor_marked']=(A(pre,step,neg(seen(k,al,ac,'_mark'))),'unsat')
        out[name+'/actual_actor_was_unseen']=(A(pre,step,seen(k,al,ac)),'unsat')
    # At a global round boundary every relevant actor of any selected line
    # has ticked, including the shared CPUs (not just that line's lanes).
    out['round_covers_every_projected_actor']=(A(pre,all_seen('_mark'),neg(A(sel('sd_mark','ell'),sel(sel('sn_mark','ell'),'c'),sel('sc_mark','c')))),'unsat')
    return out

def clock_goals():
    pre=A('(>= N 1)','(>= L 1)',actor_valid('kind','x','u'),actor_valid('akind','al','ac'))
    old=seen('akind','al','ac'); mark=seen('akind','al','ac','_mark'); after=seen('akind','al','ac','_n')
    picked=A(eq('kind','akind'),eq('x','al'),eq('u','ac'))
    step=B.repl(clock_relation(),{'actor_line':'x','actor_core':'u'})
    reset=all_seen('_mark')
    return {n:(q,'unsat') for n,q in {
        'initial_unseen':A(pre,clear(),old),
        'mark_exactly_selected':A(pre,step,neg(eq(mark,O(old,picked)))),
        'selected_was_unseen':A(pre,step,picked,old),
        'reset_only_after_all_visited':A(pre,step,reset,neg(mark)),
        'no_reset_preserves_mark':A(pre,step,neg(reset),neg(eq(after,mark))),
        'reset_clears_all':A(pre,step,reset,after),
        'clock_never_all_seen_between_ticks':A(pre,step,all_seen('_n')),
        'unseen_actor_exists':A(pre,neg(all_seen()),neg(exists('kk',A('(<= 0 kk)','(<= kk 2)'),exists('ll',line('ll'),exists('cc',valid('cc'),A(actor_valid('kk','ll','cc'),neg(seen('kk','ll','cc'))))))))
    }.items()}

def run(output,timeout):
    out=Path(output);out.mkdir(parents=True,exist_ok=True);results=[]
    for prefix,decl,qs in [('composition',declarations(),goals()),('clock',clock_declarations(),clock_goals()),('joint',joint_declarations(),joint_goals())]:
        for name,(goal,expected) in qs.items():
            script=f'(set-option :timeout {timeout})\n'+decl+f'\n(assert {goal})\n(check-sat)\n'; path=out/prefix/(name+'.smt2');path.parent.mkdir(parents=True,exist_ok=True);path.write_text(script)
            status,version=z3_eval(script);path.with_suffix('.stdout').write_text(status+'\n');results.append(dict(name=prefix+'/'+name,status=status,expected=expected,passed=status==expected,sha256=hashlib.sha256(script.encode()).hexdigest()))
            if status!=expected: print(prefix,name,status,expected,flush=True)
    report=dict(passed=all(r['passed'] for r in results),solver=version,scope='Symbolic positive N,L composition of version-token controller; relies on previously checked single-line and generic round lemmas',checks=results);(out/'summary.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(dict(passed=report['passed'],checks=len(results),solver=version)),flush=True);return report
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--output-dir',required=True);p.add_argument('--timeout-ms',type=int,default=10000);args=p.parse_args();raise SystemExit(0 if run(args.output_dir,args.timeout_ms)['passed'] else 1)
