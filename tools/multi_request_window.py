"""C32: integrated multi-request read-around window on the frozen C31.

Slot zero is the original authoritative (allocating read/write/CAS, drain or
speculative) command. Slots 1..J-1 are actual nonallocating coherent read
requests associated with dynamic ROB identities. Requests sample a physical
authority, hold an explicitly tagged response, and complete independently.
No cache ownership or architectural commit is performed by the extra port.
"""
import configurable_transport as U
import finite_shared_cache as F
import verify_integrated_totality as T
from verify_integrated_induction import M,W,R,S,X,A,O,neg,eq,imp,sel
from parameterized_progress import ite,store,valid,NONE

AI=W.AI; AA=W.AA; AB2=R.AB2
STATIC={'J':'Int'}
# foreground slot 0 is represented by the existing actual g_busy command.
STATE={'mp_phase':'Int','mp_core':'Int','mp_slot':'Int',
       'mp_fore_epoch':AI,
       **{'mp_'+k:AA for k in ('state','line','id','epoch','reverse','rx_epoch','rx_id','rx_line','rx_v','rx_data')},
       'mp_slow':AB2,'mp_result':AB2}
EVENT={'mp_base_tick':'Bool','mp_admit':'Bool','mp_sample':'Bool','mp_complete':'Bool',
       'mp_discard':'Bool','mp_dependency_used':'Bool','mp_event_core':'Int','mp_event_slot':'Int','mp_event_epoch':'Int',
       'mp_event_id':'Int','mp_event_line':'Int','mp_event_version':'Int','mp_event_data':'Int',
       'mp_validate':'Bool','mp_value_hit':'Bool','mp_commit_value':'Int'}
BASE_STATE={**U.SOURCE,**U.STATE}
assert not set(STATE)&set(BASE_STATE)
# Separate inputs from state. mp_entry refers to a current ROB index;
# mp_prod_* are speculative operand producer indices; mp_wait_reply is a
# bounded extra trip, not an arbitrary external fairness premise.
INPUT={'mp_entry':'Int','mp_prod_a':'Int','mp_prod_b':'Int','mp_wait_reply':'Bool',
       'mp_check_slot':'Int','mp_dep_slot':'Int','mp_obs_core':'Int','mp_obs_slot':'Int','mp_obs_line':'Int','mp_obs_other':'Int','mp_obs_id':'Int'}

def s(k,n=False):return k+('_n' if n else '')
def field(k,c='mp_core',n=False):return sel(s('mp_'+k,n),c)
def tb(k,j='mp_slot',c='mp_core',n=False):return sel(field(k,c,n),j)
def slot(j):return A(f'(<= 1 {j})',f'(< {j} J)')
def occupied(j='mp_slot',c='mp_core',n=False):return neg(eq(tb('state',j,c,n),'0'))
def reverse(a,c='mp_core',n=False):return tb('reverse',a,c,n)
def st(k,j,v,c='mp_core'):return store('mp_'+k,c,store(field(k,c),j,v))
def ready(n=False):return eq(s('mp_phase',n),'0')
def small_static():return A('(>= N 1)','(>= L 1)','(>= J 1)')
def static():return A(F.static(),U.static(),'(>= J 1)')
def initial_terms():
    return {'mp_phase':'0','mp_core':'0','mp_slot':'1','mp_fore_epoch':M.const(AI,'0'),
        **{'mp_'+k:M.const(AA,M.const(AI,NONE if k in ('line','reverse','id','rx_id','rx_line') else '0'))
           for k in ('state','line','id','epoch','reverse','rx_epoch','rx_id','rx_line','rx_v','rx_data')},
        **{'mp_'+k:M.const(AB2,M.const(W.AB,'false')) for k in ('slow','result')}}
def initial():return A(U.initial(),'(>= J 1)',*(eq(k,v) for k,v in initial_terms().items()))
def assign(p):return A(*(eq(s(k,True),p.get(k,k)) for k in STATE))
def freeze():return A(*(eq(s(k,True),k) for k in BASE_STATE))
def phase_start():
    # Insert one complete slot scan only at a C31 READY boundary.
    return {'mp_phase':ite(A(eq('nt_phase_n','0'),' (> J 1)'),'1','0'),
            'mp_core':'0','mp_slot':'1',
            'mp_fore_epoch':M.lam('mp_fc',ite(A(valid('mp_fc'),neg(W.b('mp_fc')),W.b('mp_fc',True)),
                          f'(+ {field("fore_epoch","mp_fc")} 1)',field('fore_epoch','mp_fc')))}
def bound():return '(* N (- J 1))'
def rank(n=False):
    return ite(ready(n),'0',f'(+ (* (- N 1 {s("mp_core",n)}) (- J 1)) (- J {s("mp_slot",n)}))')
def control_shape(n=False):
    return A(O(ready(n),eq(s('mp_phase',n),'1')),valid(s('mp_core',n)),
        imp(ready(n),A(eq(s('mp_core',n),'0'),eq(s('mp_slot',n),'1'))),
        imp(neg(ready(n)),A(slot(s('mp_slot',n)),eq(s('nt_phase',n),'0'))))
def control_inv(n=False):
    return A(control_shape(n),f'(<= 0 {rank(n)})',f'(<= {rank(n)} {bound()})',
             imp(neg(ready(n)),f'(> {rank(n)} 0)'))
def advance():
    lastslot=eq('mp_slot','(- J 1)');lastcore=eq('mp_core','(- N 1)')
    return {'mp_phase':ite(A(lastslot,lastcore),'0','1'),
             'mp_core':ite(lastslot,ite(lastcore,'0','(+ mp_core 1)'),'mp_core'),
             'mp_slot':ite(lastslot,'1','(+ mp_slot 1)')}
# Actual coherent authority: RAM if current; otherwise owner private data
# (M/O), or the owner's outstanding writeback token. W.value interprets
# the payload of a private version, as in the original C30 representation.
def owner(a):return sel('g_owner',a)
def owner_mode(a):return sel(sel('g_mode',a),owner(a))
def private_token(a):return sel(sel('g_val',a),owner(a))
def wb_token(a):return sel(sel('g_wbv',a),owner(a))
def ram_current(a):return eq(F.ram('v',a),W.latest(a))
def private_current(a):
    return A(valid(owner(a)),O(eq(owner_mode(a),'2'),A('moesi',eq(owner_mode(a),'4'))),
             eq(private_token(a),W.latest(a)))
def wb_current(a):
    return A(valid(owner(a)),sel(sel('g_wb',a),owner(a)),eq(wb_token(a),W.latest(a)))
def authority(a):return O(ram_current(a),private_current(a),wb_current(a))
def sample_v(a):return ite(ram_current(a),F.ram('v',a),ite(private_current(a),private_token(a),wb_token(a)))
def sample_data(a):return ite(ram_current(a),F.ram('d',a),W.value(a,sample_v(a)))
def dependency():
    # A completed read-around result is a private ROB operand candidate.
    # It can unlock a dependent younger read without changing any old field.
    # Only the actual youngest producer of this dynamic register is usable;
    # R.spec_miss_guard below still checks that producer and all old barriers.
    p='mp_prod_a';j='mp_dep_slot';c='mp_core'
    return A(slot(j),tb('result',j,c),response_match(j,c),R.live(p,c),
             eq(R.op(p,c),'1'),neg(R.at('done',p,c)),eq(tb('id',j,c),R.at('id',p,c)))
def rob_view(expr,use_dependency=True):
    mapping={'exec_j':'mp_entry','prod_a':'mp_prod_a','prod_b':'mp_prod_b','u':'mp_core'}
    out=T.inst(expr,mapping)
    if not use_dependency:return out
    p='mp_prod_a';j='mp_dep_slot';c='mp_core'
    # A localized read-only view, not an actual ROB mutation. If the
    # producer has no matching candidate, the source guard is unchanged.
    return T.inst(out,{'r_done':ite(dependency(),store('r_done',c,store(R.r('done',c),p,'true')),'r_done'),
                       'r_value':ite(dependency(),store('r_value',c,store(R.r('value',c),p,tb('rx_data',j,c))),'r_value')})
def address():return rob_view(R.address('exec_j'))
def rob_miss_guard():return rob_view(R.spec_miss_guard())
def request_id():return R.at('id','mp_entry','mp_core')
def admission():
    guard=rob_miss_guard()
    return A(eq(tb('state'),'0'),guard,eq(reverse(address()),NONE),
        M.forall('mp_j',slot('mp_j'),imp(occupied('mp_j'),neg(eq(tb('id','mp_j'),request_id())))))
def id_live(c,rid,n=False):
    return M.exists('mp_rj',R.live('mp_rj',c,n),eq(R.at('id','mp_rj',c,n),rid))
def response_match(j='mp_slot',c='mp_core',n=False):
    return A(*(eq(tb(k,j,c,n),tb('rx_'+k,j,c,n)) for k in ('epoch','id','line')))
def active_inv(j,c,n=False):
    q=tb('state',j,c,n);a=tb('line',j,c,n);i=tb('id',j,c,n);g=tb('epoch',j,c,n)
    return A(O(*(eq(q,str(v)) for v in range(4))),f'(<= 0 {g})',
       imp(occupied(j,c,n),A(M.line(a),f'(<= 0 {i})',eq(reverse(a,c,n),j),neg(tb('result',j,c,n)))),
       imp(O(eq(q,'2'),eq(q,'3'),tb('result',j,c,n)),A(response_match(j,c,n),M.line(a),
            f'(<= 0 {i})',f'(<= 0 {tb("rx_v",j,c,n)})',
            f'(<= {tb("rx_v",j,c,n)} {W.latest(a,n)})',eq(tb('rx_data',j,c,n),W.value(a,tb('rx_v',j,c,n),n)))),
       imp(tb('result',j,c,n),eq(q,'0')))
def reverse_inv(a,c,n=False):
    r=reverse(a,c,n)
    return O(eq(r,NONE),A(slot(r),occupied(r,c,n),eq(tb('line',r,c,n),a)))
def unique_id(j,k,c,n=False):
    return imp(A(slot(j),slot(k),occupied(j,c,n),occupied(k,c,n),eq(tb('id',j,c,n),tb('id',k,c,n))),eq(j,k))
def specs():
    a=tb('line');j='mp_slot';q=tb('state');base=advance()
    yield 'skip',eq(q,'0'),base,'none'
    p={**base,'mp_state':st('state',j,'1'),'mp_line':st('line',j,address()),'mp_id':st('id',j,request_id()),
       'mp_epoch':st('epoch',j,f'(+ {tb("epoch")} 1)'),'mp_reverse':st('reverse',address(),j),
       'mp_slow':st('slow',j,'mp_wait_reply'),'mp_result':st('result',j,'false')}
    yield 'admit',admission(),p,'admit'
    p={**base,'mp_state':st('state',j,ite(O(tb('slow'),neg(ram_current(a))),'2','3'))}
    p.update({'mp_rx_'+k:st('rx_'+k,j,v) for k,v in [('epoch',tb('epoch')),('id',tb('id')),('line',a),('v',sample_v(a)),('data',sample_data(a))]})
    yield 'sample',A(eq(q,'1'),authority(a)),p,'sample'
    yield 'delay',eq(q,'2'),{**base,'mp_state':st('state',j,'3')},'none'
    # Actual tagged response. A flushed or retired ROB entry is discarded;
    # release happens regardless of architectural liveness, with no leak.
    alive=id_live('mp_core',tb('rx_id'))
    p={**base,'mp_state':st('state',j,'0'),'mp_reverse':st('reverse',a,NONE),
       'mp_result':st('result',j,alive)}
    yield 'reply',A(eq(q,'3'),response_match()),p,'reply'
def match_candidate(c='u'):
    j='mp_check_slot'
    # Only a source retirement of an authoritative load can observe the
    # prediction. Even if a register dependency or branch changed, exact
    # dynamic ID/address and comparison with actual data are required.
    a=ite(eq(W.op(c),'1'),W.target(c),T.C.I.v('addr',c))
    return A(slot(j),tb('result',j,c),response_match(j,c),eq(tb('id',j,c),R.at('id','0',c)),
             eq(tb('line',j,c),a))
def events(action='none',label=None):
    base=label is not None
    p={k:'false' if t=='Bool' else '0' for k,t in EVENT.items()}
    p['mp_base_tick']=str(base).lower()
    if action!='none':
        p.update(mp_event_core='mp_core',mp_event_slot='mp_slot',
                 mp_event_epoch=f'(+ {tb("epoch")} 1)' if action=='admit' else tb('epoch'),
                 mp_event_id=request_id() if action=='admit' else tb('id'),
                 mp_event_line=address() if action=='admit' else tb('line'))
        if action=='admit':p.update(mp_admit='true',mp_dependency_used=dependency())
        if action=='sample':
            p.update(mp_sample='true',mp_event_version=sample_v(tb('line')),mp_event_data=sample_data(tb('line')))
        if action=='reply':
            p.update(mp_complete='true',mp_discard=neg(id_live('mp_core',tb('rx_id'))),
                     mp_event_version=tb('rx_v'),mp_event_data=tb('rx_data'))
    if label in ('source/load_complete','source/forward_load'):
        match=match_candidate();actual=W.f('result',n=True);prediction=tb('rx_data','mp_check_slot','u')
        hit=A(match,eq(prediction,actual))
        p.update(mp_validate=match,mp_value_hit=hit,mp_commit_value=ite(hit,prediction,actual))
    return A(*(eq(k,v) for k,v in p.items()))
def base_case(label,t):return A(ready(),t,assign(phase_start()),events(label=label))
def micro_case(label):
    g,p,event={k:(g,p,e) for k,g,p,e in specs()}[label]
    return A(neg(ready()),g,freeze(),assign(p),U.events(),events(event))
def catalogue():
    for label,t in U.catalogue():yield 'base/'+label,base_case(label,t)
    for label,*_ in specs():yield 'window/'+label,micro_case(label)
def transition():return O(*(t for _,t in catalogue()))
def decls(full=True):
    base=U.declarations()
    # Small obligations omit inherited non-state witnesses but retain original
    # typed source arrays and parameters necessary for actual ROB/authority.
    if not full:
        # Source declarations can remain: unused symbols do not restrict SMT.
        base=U.declarations()
    return base+'\n'+'\n'.join(f'(declare-const {k} {v})' for k,v in {**STATIC,**{s(k,n):v for k,v in STATE.items() for n in (False,True)},**EVENT,**INPUT}.items())

def transport_bound():
    return ite(eq('nt_mode','0'),'0',U.bound())
def combined_rank(n=False):
    # Reserve an entire future slot scan while C31 is in flight. Its
    # terminal microstep hands the reserve to the scanner, without a jump.
    return f'(+ {U.rank(n)} {rank(n)} {ite(eq(s("nt_phase",n),"0"),"0",bound())})'
def combined_bound():return f'(+ {transport_bound()} {bound()})'
