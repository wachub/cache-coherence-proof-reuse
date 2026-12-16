"""Two-level virtual memory, finite TLB, protection and coherent page walks.

A separate executable symbolic wrapper over parameterized_weak_memory.
Addresses are abstract physical line units; four lines/page and four
leaf entries/table. Page tables are immutable during execution and stored
in a protected physical prefix. Trusted control events switch ASID/mode.
The external interface is one persistent virtual request per core, not
the integrated mini-ISA/ROB. User/supervisor, R/W/X/U and faults.
"""
import argparse,hashlib,json
from pathlib import Path
import parameterized_weak_memory as W
import parameterized_multiline as M
import parameterized_hierarchy as H
import parameterized_line as B
from parameterized_progress import A,O,neg,eq,imp,ite,sel,store,valid,z3_eval

AB2='(Array Int (Array Int Bool))'
VF={**{'vm_'+k:W.AI for k in ('stage','asid','priv','saved','va','op','data','expected','ptr','pte','pa','code','result','next','ticket')},
    **{'vm_'+k:W.AB for k in ('trap','success')},
    'vm_tv':AB2,**{'vm_'+k:W.AA for k in ('ta','tp','te')}}
def v(k,c='u',n=False): return sel('vm_'+k+('_n' if n else ''),c)
def at(k,j,c='u',n=False): return sel(v(k,c,n),j)
def stage(k,c='u',n=False): return eq(v('stage',c,n),str(k))
def asid(a): return A(f'(<= 0 {a})',f'(< {a} AS)')
def vpn_valid(p): return A(f'(<= 0 {p})',f'(< {p} VP)')
def vpn(a): return f'(div {a} 4)'
def offset(a): return f'(mod {a} 4)'
def virtual(a): return A(f'(<= 0 {a})',vpn_valid(vpn(a)))
def table(a): return A(f'(<= 0 {a})',f'(< {a} PT)')
def dataaddr(a): return A(f'(<= PT {a})',M.line(a))
def root(a,p): return f'(+ {sel("vm_root",a)} (div {p} 4))'
def pointer(a): return A(f'(<= 0 {a})',f'(< (+ {a} 3) PT)')
def leaf(ptr,p): return f'(+ {ptr} (mod {p} 4))'
def image(a): return sel('vm_image',a)
def rootval(a,p): return image(root(a,p))
def canonical(a,p): return image(leaf(rootval(a,p),p))
def base(e): return f'(+ PT (* 4 (div {e} 16)))'
def mapped(e): return A(f'(<= 0 {e})',f'(< (+ {base(e)} 3) L)')
def bit(e,b): return eq(f'(mod (div {e} {b}) 2)','1')
def permitted(e,op,priv):
    return A(mapped(e),O(eq(priv,'1'),bit(e,8)),
       O(A(eq(op,'1'),bit(e,1)),A(eq(op,'2'),bit(e,2)),
         A(eq(op,'3'),bit(e,1),bit(e,2)),A(eq(op,'5'),bit(e,4))))
def physical(e,a): return f'(+ {base(e)} {offset(a)})'
def p(c='u',n=False): return vpn(v('va',c,n))
def raddr(c='u',n=False): return root(v('asid',c,n),p(c,n))
def laddr(c='u',n=False): return leaf(v('ptr',c,n),p(c,n))
def ts(c='u',n=False): return f'(mod {p(c,n)} TL)'
def hit(c='u',n=False):
    j=ts(c,n)
    return A(at('tv',j,c,n),eq(at('ta',j,c,n),v('asid',c,n)),eq(at('tp',j,c,n),p(c,n)))
def entry(c='u',n=False): return at('te',ts(c,n),c,n)
def cfg():
    return A('(>= AS 1)','(>= VP 1)','(>= TL 1)','(>= PT 1)','(< PT L)',
      M.forall('va_as',asid('va_as'),A(f'(<= 0 {sel("vm_root","va_as")})',
        f'(< (+ {sel("vm_root","va_as")} (div (- VP 1) 4)) PT)')))
def pre(): return A(W.preconditions(),cfg())
def initial():
    # Seed the protected physical prefix in the existing memory model.
    # Version rows there are constant; ordinary data starts at zero.
    row=M.lam('vi',ite(table('vi'),image('vi'),'0'))
    payload=M.lam('vi',M.const(W.AI,ite(table('vi'),image('vi'),'0')))
    init=W.initial().replace(eq('w_payload',M.const(W.AA,M.const(W.AI,'0'))),eq('w_payload',payload))
    init=init.replace(eq('w_ref',M.const(W.AI,'0')),eq('w_ref',row))
    return A(init,*(eq(k,M.const(t,M.const(W.AB,'false') if t==AB2 else
        M.const(W.AI,'0') if t==W.AA else 'false' if t==W.AB else '1' if k=='vm_priv' else '0')) for k,t in VF.items()))
def full_initial(): return A(initial(),*(eq(k,W.zero(k)) for k in W.CT))
def tlb_inv(c='u',n=False):
    j='tj'; a=at('ta',j,c,n); q=at('tp',j,c,n); e=at('te',j,c,n)
    return M.forall(j,A('(<= 0 tj)','(< tj TL)'),imp(at('tv',j,c,n),
      A(asid(a),vpn_valid(q),eq(f'(mod {q} TL)',j),pointer(rootval(a,q)),
        eq(e,canonical(a,q)),mapped(e))))
def authorization(c='u',n=False):
    e=v('pte',c,n);a=v('va',c,n);q=p(c,n);z=v('asid',c,n)
    return A(virtual(a),pointer(rootval(z,q)),eq(e,canonical(z,q)),
        permitted(e,v('op',c,n),v('priv',c,n)),eq(v('pa',c,n),physical(e,a)),dataaddr(v('pa',c,n)))
def core_inv(c='u',n=False):
    st=v('stage',c,n); busy=W.b(c,n); op=W.op(c,n); target=W.target(c,n)
    normal=O(stage(0,c,n),stage(8,c,n))
    walking=O(stage(3,c,n),stage(5,c,n))
    active=stage(7,c,n)
    return A(f'(<= 0 {st})',f'(<= {st} 8)',asid(v('asid',c,n)),B.is_(v('priv',c,n),0,1),
      B.is_(v('saved',c,n),0,1),f'(<= 0 {v("next",c,n)})',
      imp(neg(stage(0,c,n)),A(B.is_(v('op',c,n),1,2,3,5),f'(<= 0 {v("ticket",c,n)})',eq(v('ticket',c,n),f'(- {v("next",c,n)} 1)'))),
      imp(neg(normal),eq(W.f('len',c,n),'0')),
      imp(normal,imp(busy,A(eq(op,'2'),dataaddr(target)))),
      imp(neg(normal),eq(busy,O(walking,active))),
      imp(O(stage(2,c,n),stage(3,c,n),stage(4,c,n),stage(5,c,n)),virtual(v('va',c,n))),
      imp(O(stage(4,c,n),stage(5,c,n)),A(pointer(v('ptr',c,n)),eq(v('ptr',c,n),rootval(v('asid',c,n),p(c,n))))),
      imp(stage(3,c,n),A(eq(op,'1'),eq(target,raddr(c,n)))),
      imp(stage(5,c,n),A(eq(op,'1'),eq(target,laddr(c,n)))),
      imp(O(stage(6,c,n),stage(7,c,n)),authorization(c,n)),
      imp(active,A(B.is_(v('op',c,n),1,3,5),eq(op,ite(eq(v('op',c,n),'3'),'3','1')),eq(target,v('pa',c,n)))),
      imp(stage(8,c,n),A(B.is_(v('code',c,n),0,1,2),imp(neg(eq(v('code',c,n),'0')),A(v('trap',c,n),eq(v('priv',c,n),'1'))))),
      M.forall('vb',W.live('vb',c,n),dataaddr(W.at('addr','vb',c,n))))
def table_inv(l,n=False):
    return imp(table(l),A(eq(sel(W.w('ref',n),l),image(l)),eq(sel(W.w('payload',n),l),M.const(W.AI,image(l)))))
def patches(d):
    return A(*(eq(k+'_n',store(k,'u',d[k[3:]]) if k[3:] in d else k) for k in VF))
def fault(code):
    return {'stage':'8','code':str(code),'result':'0','success':'false','trap':'true','priv':'1',
            'saved':ite(v('trap'),v('saved'),v('priv'))}
def ok(e):
    return {'stage':'6','pte':e,'pa':physical(e,v('va'))}
def response(val='0',success='false'):
    return {'stage':'8','code':'0','result':val,'success':success}
def fill(e):
    j=ts()
    return {'tv':store(v('tv'),j,'true'),'ta':store(v('ta'),j,v('asid')),
            'tp':store(v('tp'),j,p()),'te':store(v('te'),j,e)}
def drained(): return A(neg(W.b()),eq(W.f('len'),'0'))
def waitstage(): return O(stage(3),stage(5),stage(7),stage(0),stage(8))
def read_args(a): return A(eq('x',a),eq('input_addr',a),eq('newop','1'))
def data_args(): return A(eq('input_addr',v('pa')),eq('input_data',v('data')),eq('input_expected',v('expected')))
def versions():
    # name, actual physical action, virtual guard, virtual patch
    for n,(b,_,_) in W.CASES.items():
        if W.actor_for(b)[0]!='2': yield 'remote_'+n,n,'true',{};continue
        if n in ('backend_ask_rqR','backend_ask_rqW','store_publish'):
            yield n,n,waitstage(),{}
    yield 'drain','drain_issue',O(stage(0),stage(8)),{}
    idle='frontend_idle'
    yield 'idle',idle,A(waitstage(),O(W.b(),A(stage(0),neg('vm_request'),neg('vm_switch'),neg('vm_return')),A(stage(8),neg('vm_ack')))),{}
    yield 'capture',idle,A(stage(0),drained(),'vm_request',B.is_('request_op',1,2,3,5)),{
       'stage':'1','va':'request_va','op':'request_op','data':'request_data','expected':'request_expected',
       'ticket':v('next'),'next':f'(+ {v("next")} 1)'}
    yield 'switch',idle,A(stage(0),drained(),'vm_switch',neg('vm_request'),asid('switch_asid'),B.is_('switch_priv',0,1)),{
       'asid':'switch_asid','priv':'switch_priv','trap':'false'}
    yield 'return',idle,A(stage(0),drained(),'vm_return',neg('vm_request'),neg('vm_switch'),v('trap'),eq(v('priv'),'1')),{
       'priv':v('saved'),'trap':'false'}
    # Invalid external controls cannot suppress a legal idle.
    yield 'idle_control_rejected',idle,A(stage(0),drained(),neg(O(A('vm_request',B.is_('request_op',1,2,3,5)),
       A(neg('vm_request'),'vm_switch',asid('switch_asid'),B.is_('switch_priv',0,1)),
       A(neg('vm_request'),neg('vm_switch'),'vm_return',v('trap'),eq(v('priv'),'1'))))),{}
    yield 'ack',idle,A(stage(8),drained(),'vm_ack'),{'stage':'0'}
    yield 'lookup_bad_address',idle,A(stage(1),neg(virtual(v('va')))),fault(1)
    yield 'lookup_miss',idle,A(stage(1),virtual(v('va')),neg(hit())),{'stage':'2'}
    yield 'lookup_hit',idle,A(stage(1),virtual(v('va')),hit(),permitted(entry(),v('op'),v('priv'))),ok(entry())
    yield 'lookup_denied',idle,A(stage(1),virtual(v('va')),hit(),neg(permitted(entry(),v('op'),v('priv')))),fault(2)
    yield 'root_issue','load_issue',A(stage(2),read_args(raddr())),{'stage':'3'}
    result=W.f('result',n=True)
    yield 'root_complete','load_complete',A(stage(3),pointer(result)),{'stage':'4','ptr':result}
    yield 'root_fault','load_complete',A(stage(3),neg(pointer(result))),fault(1)
    yield 'leaf_issue','load_issue',A(stage(4),read_args(laddr())),{'stage':'5'}
    yield 'leaf_complete','load_complete',A(stage(5),permitted(result,v('op'),v('priv'))),{**ok(result),**fill(result)}
    yield 'leaf_unmapped','load_complete',A(stage(5),neg(mapped(result))),fault(1)
    yield 'leaf_denied','load_complete',A(stage(5),mapped(result),neg(permitted(result,v('op'),v('priv')))),fault(2)
    yield 'data_read','load_issue',A(stage(6),B.is_(v('op'),1,5),data_args(),read_args(v('pa'))),{'stage':'7'}
    yield 'data_store','enqueue',A(stage(6),eq(v('op'),'2'),data_args()),response()
    yield 'data_cas','cas_issue',A(stage(6),eq(v('op'),'3'),data_args(),eq('x',v('pa')),eq('newop','3')),{'stage':'7'}
    for n in ('load_complete','cas_success','cas_failure'):
        yield 'data_'+n,n,stage(7),response(result,W.f('success',n=True) if n!='load_complete' else 'false')
CASES={n:(b,g,d) for n,b,g,d in versions()}
def rule(n,scheduled=False):
    b,g,d=CASES[n]
    return A(W.rule(b,scheduled),g,patches(d))
def hierarchy(scheduled=False): return A(W.hierarchy_tick(scheduled),patches({}))
def transition(): return O(*(rule(n,True) for n in CASES),hierarchy(True))
def declarations(scheduled=False):
    return W.declarations(scheduled)+'\n'+'\n'.join(
      [f'(declare-const {k} Int)' for k in ('AS','VP','TL','PT','request_op','request_va','request_data','request_expected','switch_asid','switch_priv','vm_other')]+
      [f'(declare-const {k} Bool)' for k in ('vm_request','vm_switch','vm_return','vm_ack')]+
      [f'(declare-const {k} {W.AI})' for k in ('vm_root','vm_image')]+
      [f'(declare-const {k}{s} {t})' for k,t in VF.items() for s in ('','_n')])
def goals():
    p0=pre()
    ctx=A(p0,core_inv(),core_inv('c'),tlb_inv(),tlb_inv('c'),W.cpuinv(),W.cpuinv('c'),
          M.cpu_inv(),table_inv('x'),table_inv('ell'))
    out={'initial/core':(A(p0,initial(),neg(core_inv('c'))),'unsat'),
         'initial/tlb':(A(p0,initial(),neg(tlb_inv('c'))),'unsat'),
         'initial/table':(A(p0,initial(),neg(table_inv('ell'))),'unsat'),
         'initial/nonvacuous':(A(p0,initial(),eq('N','1'),eq('L','16'),eq('AS','1'),eq('VP','4'),eq('TL','2'),eq('PT','8')),'sat'),
         'geometry/root_in_table':(A(p0,asid(v('asid')),virtual(v('va')),neg(table(raddr()))),'unsat'),
         'geometry/leaf_in_table':(A(p0,pointer(v('ptr')),neg(table(laddr()))),'unsat'),
         'geometry/physical_in_data':(A(p0,mapped(v('pte')),neg(dataaddr(physical(v('pte'),v('va'))))),'unsat'),
         'permission/user_needs_U':(A(p0,permitted(v('pte'),v('op'),'0'),neg(bit(v('pte'),8))),'unsat'),
         'permission/cas_needs_RW':(A(p0,permitted(v('pte'),'3',v('priv')),neg(A(bit(v('pte'),1),bit(v('pte'),2)))),'unsat'),
         'permission/fetch_needs_X':(A(p0,permitted(v('pte'),'5',v('priv')),neg(bit(v('pte'),4))),'unsat')}
    for n,(b,g,d) in CASES.items():
        actual=rule(n)
        # Local CPU contract and actual data update, not an invented
        # memory result. Read-only table row supplies the PTE return.
        out[n+'/table_preserved']=(A(ctx,actual,neg(table_inv('ell',True))),'unsat')
        out[n+'/core_induction']=(A(ctx,actual,neg(core_inv('c',True))),'unsat')
        out[n+'/tlb_induction']=(A(ctx,actual,neg(tlb_inv('c',True))),'unsat')
        if n in ('root_complete','root_fault','leaf_complete','leaf_denied','leaf_unmapped'):
            out[n+'/actual_pte_read']=(A(ctx,actual,neg(eq(W.f('result',n=True),image('x')))),'unsat')
        if n in ('data_read','data_store','data_cas'):
            out[n+'/authorized_data_access']=(A(ctx,actual,neg(A(authorization(),dataaddr('input_addr'),
                 eq('input_addr',physical(canonical(v('asid'),p()),v('va')))))),'unsat')
        if n.endswith('fault') or n in ('lookup_bad_address','lookup_denied','leaf_unmapped','leaf_denied'):
            out[n+'/fault_no_data_publication']=(A(ctx,actual,neg(A(eq('w_ref_n','w_ref'),eq('w_len_n','w_len'),stage(8,n=True),v('trap',n=True),eq(v('priv',n=True),'1')))),'unsat')
        if n=='switch':
            out[n+'/asid_and_privilege']=(A(ctx,actual,neg(A(eq(v('asid',n=True),'switch_asid'),eq(v('priv',n=True),'switch_priv'),eq('vm_tv_n','vm_tv')))),'unsat')
    out['hierarchy/core_frame']=(A(ctx,hierarchy(),neg(core_inv('c',True))),'unsat')
    out['hierarchy/tlb_frame']=(A(ctx,hierarchy(),neg(tlb_inv('c',True))),'unsat')
    out['hierarchy/table_frame']=(A(ctx,hierarchy(),neg(table_inv('ell',True))),'unsat')
    # Request identity stays fixed from capture until response ack.
    for n in CASES:
        if n not in ('capture','switch','return'):
            out[n+'/request_identity']=(A(ctx,rule(n),neg(stage(0)),neg(A(*(eq(v(k),v(k,n=True)) for k in ('ticket','asid','va','op','data','expected'))))),'unsat')
    return out

def trace_goal(user_allowed=True):
    # Initialized one-core path using actual coherence transactions.
    # The leaf PTE grants user read but not write, or supervisor read only.
    F={**M.F,'hv':H.HT,**W.WF,**VF}
    steps=[]
    def add(n,x,**args): steps.append((n,x,args))
    def read_path(label,addr):
        add('data_read' if label=='data' else label+'_issue',addr,newop=1,input_addr=addr)
        add('backend_ask_rqR',addr)
        add('remote_backend_start_rqR',addr)
        add('remote_backend_grant_E',addr)
        add('remote_backend_deliver_grS',addr)
        add(label+'_complete' if label!='data' else 'data_load_complete',addr)
        add('remote_backend_accept_gack',addr)
    add('switch',0,vm_switch=True,switch_priv=0,switch_asid=0)
    add('capture',0,vm_request=True,request_op=1,request_va=1)
    add('lookup_miss',0)
    read_path('root',0)
    add('leaf_issue',4,newop=1,input_addr=4)
    add('backend_ask_rqR',4)
    add('remote_backend_start_rqR',4)
    add('remote_backend_grant_E',4)
    add('remote_backend_deliver_grS',4)
    add('leaf_complete' if user_allowed else 'leaf_denied',4)
    add('remote_backend_accept_gack',4)
    if user_allowed:
        read_path('data',9)
        add('ack',9,vm_ack=True)
        add('capture',9,vm_request=True,request_op=2,request_va=1)
        add('lookup_denied',9)
    ds=[];terms=[]
    for i in range(len(steps)+1):
        ds.extend(f'(declare-const {k}_{i} {t})' for k,t in F.items())
    terms.append(B.repl(initial(),{k:k+'_0' for k in F}))
    for i,(n,x,args) in enumerate(steps):
        ds.append(f'(declare-const g_mem_raw_{i} (Array Int Int))')
        m={**{k:f'{k}_{i}' for k in F},**{k+'_n':f'{k}_{i+1}' for k in F},
            'g_mem_raw':f'g_mem_raw_{i}','u':'0','x':str(x)}
        defaults={'newop':1,'input_addr':0,'input_data':0,'input_expected':0,'idx':0,
            'vm_request':False,'vm_switch':False,'vm_return':False,'vm_ack':False,
            'request_op':1,'request_va':0,'request_data':0,'request_expected':0,'switch_asid':0,'switch_priv':0}
        defaults.update(args)
        m.update({k:str(v).lower() for k,v in defaults.items()})
        terms.append(B.repl(rule(n),m))
    last=len(steps)
    terms.extend([eq(sel(f'vm_stage_{last}','0'),'8'),eq(sel(f'vm_code_{last}','0'),'2'),
                  eq(sel(f'vm_priv_{last}','0'),'1'),sel(f'vm_trap_{last}','0')])
    # No page-table or data publication along either read/fault trace.
    terms.append(eq(f'w_ref_{last}','w_ref_0'))
    if user_allowed:
        terms.append(sel(sel(f'vm_tv_{last}','0'),'0'))
    return '\n'.join(ds),A('(= N 1)','(= L 16)','(= D 1)','(= Q 1)','(= K 0)',
        '(= AS 1)','(= VP 4)','(= TL 2)','(= PT 8)',neg('pso'),neg('moesi'),neg('l1_wt'),
        eq('vm_root',M.const(W.AI,'0')),
        eq('vm_image',store(store(M.const(W.AI,'(- 1)'),'0','4'),'4','9' if user_allowed else '1')),
        cfg(),*terms)
def run(output,timeout):
    output=Path(output);output.mkdir(parents=True,exist_ok=True);results=[]
    checks={n:(declarations(),g,e) for n,(g,e) in goals().items()}
    for allowed,name in ((True,'trace/coherent_walk_tlb_hit_write_denial'),(False,'trace/user_denied_supervisor_page')):
        d,g=trace_goal(allowed);checks[name]=(declarations()+'\n'+d,g,'sat')
    for name,(decl,goal,expected) in checks.items():
        script=f'(set-option :timeout {timeout})\n'+decl+f'\n(assert {goal})\n(check-sat)\n'
        path=output/(name+'.smt2');path.parent.mkdir(parents=True,exist_ok=True);path.write_text(script)
        status,version=z3_eval(script);path.with_suffix('.stdout').write_text(status+'\n')
        results.append(dict(name=name,status=status,expected=expected,passed=status==expected,sha256=hashlib.sha256(script.encode()).hexdigest()))
        if status!=expected: print('FAILED',name,status,expected,flush=True)
    report=dict(passed=all(r['passed'] for r in results),checks=results,solver=version,scope='Virtual request interface over physical TSO/PSO backend; immutable two-level page tables, finite TLB and U/S protection')
    (output/'summary.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(dict(passed=report['passed'],checks=len(results),solver=version)),flush=True);return report
if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--output-dir',required=True);parser.add_argument('--timeout-ms',type=int,default=10000);args=parser.parse_args()
    raise SystemExit(0 if run(args.output_dir,args.timeout_ms)['passed'] else 1)
