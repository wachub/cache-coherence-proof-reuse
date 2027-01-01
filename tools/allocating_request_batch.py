"""C33 candidate: bounded allocating permission batches at quiescent C32 cuts.

Each core has T optional credits (T=0 disables the extension). Shared read
misses and RFOs use the actual old line controller, not read-around probes.
An RFO acquires permission only; no speculative store publication. Admission
reserves private slots; conflicting resident/reserved victims are not admitted.
Ordinary architectural execution is paused during a batch. Logical line lanes
are used for the batch; the inherited C31 physical FIFO applies to C32 ticks.
"""
import multi_request_window as P
import parameterized_tbe as Q
import parameterized_capacity as C
import finite_shared_cache as F
from parameterized_progress import A,O,neg,eq,imp,ite,sel,store,valid,NONE,ZERO
from verify_integrated_induction import M,W,R,B
from verify_integrated_totality import inst

BASE={**P.BASE_STATE,**P.STATE}
MAP={k:('ab_'+k if k in ('t_busy','t_op') or k.startswith('tb_') else
       'sc_ram_v' if k=='t_mem' else 'g_'+k[2:]) for k in Q.F}
STATE={**{MAP[k]:v for k,v in Q.F.items() if MAP[k].startswith('ab_')},
       'ab_phase':'Int','ab_core':'Int','ab_slot':'Int','ab_index':'Int',
       'ab_origin_kind':W.AA,'ab_origin_id':W.AA}
INPUT={'T':'Int','ab_begin':'Bool','ab_buffer':'Bool','ab_entry':'Int','ab_obs':'Int',
       'ab_j':'Int','ab_c':'Int','ab_l':'Int','ab_h':'Int','ab_k':'Int','s':'Int','j':'Int'}
assert not set(STATE)&set(BASE)
NAMES=[n for n in Q.NAMES if n!='complete_write']
CHANGED=set(MAP.values())|{'cap_tag'}|set(F.STATE)
def suf(k,n=False):return k+('_n' if n else '')
def qmap(raw=False):
    return {**MAP,**{k+'_n':('sc_raw_ram_v' if k=='t_mem' and raw else v+'_n') for k,v in MAP.items()}}
def q(expr,raw=False):return B.repl(expr,qmap(raw))
def project(a,n=False):return {k:q(v) for k,v in Q.project(a,n).items()}
def line_inv(a,n=False):return q(Q.at(B.invariant(),a,n))
def pool(c,n=False):return q(Q.pool_inv(c,n))
def tb(k,j,c,n=False):return q(Q.tb(k,j,c,n))
def rev(a,c,n=False):return q(Q.rev(a,c,n))
def occupied(j,c,n=False):return neg(eq(tb('state',j,c,n),'0'))
def slot(j):return Q.slot(j)
def private_slot(a):return C.slot(a)
def tag(a,c,n=False):return C.tag(a,c,n)
def reservation(a,c,n=False):
    r=rev(a,c,n)
    return imp(neg(eq(r,NONE)),eq(tag(a,c,n),a))
def permission_only(j,c,n=False):
    return imp(occupied(j,c,n),B.is_(tb('op',j,c,n),1,3))
def quiet(n=False):
    return A(M.forall('ab_qc',valid('ab_qc'),M.forall('ab_qs',slot('ab_qs'),
                    neg(occupied('ab_qs','ab_qc',n)))),
             M.forall('ab_ql',M.line('ab_ql'),eq(sel(suf('g_tx',n),'ab_ql'),NONE)))
def old_idle(n=False):
    return A(eq(suf('mp_phase',n),'0'),eq(suf('nt_phase',n),'0'),
             M.forall('ab_qc',valid('ab_qc'),A(neg(W.b('ab_qc',n)),
                neg(C.c('wait','ab_qc',n)),M.forall('ab_qj',P.slot('ab_qj'),neg(P.occupied('ab_qj','ab_qc',n))))),
             M.forall('ab_ql',M.line('ab_ql'),A(eq(sel(suf('g_tx',n),'ab_ql'),NONE),neg(sel(suf('e_pending',n),'ab_ql')))))
def ready(n=False):return eq(suf('ab_phase',n),'0')
def admitting(n=False):return eq(suf('ab_phase',n),'1')
def servicing(n=False):return eq(suf('ab_phase',n),'2')
def actor_count():return '(* L (+ 1 (* 2 N)))'
def control(n=False):
    return A(B.is_(suf('ab_phase',n),0,1,2),imp(neg(ready(n)),'(> T 0)'),
        imp(admitting(n),A(valid(suf('ab_core',n)),slot(suf('ab_slot',n)),eq(suf('ab_index',n),'0'))),
        imp(servicing(n),A(f'(<= 0 {suf("ab_index",n)})',f'(< {suf("ab_index",n)} {actor_count()})')))
def init_terms():
    return {**{v:M.const(Q.F[k],M.const('(Array Int Int)',NONE if k in ('tb_reverse','tb_line') else '0')) for k,v in MAP.items() if k.startswith('tb_')},
        'ab_t_busy':M.const(Q.F['t_busy'],ZERO),'ab_t_op':M.const(Q.F['t_op'],M.const(W.AI,'0')),
        'ab_phase':'0','ab_core':'0','ab_slot':'0','ab_index':'0',
        'ab_origin_kind':M.const(W.AA,M.const(W.AI,'0')),'ab_origin_id':M.const(W.AA,M.const(W.AI,'0'))}
def initial():return A(P.initial(),'(>= T 0)',*(eq(k,v) for k,v in init_terms().items()))
def assign(p):return A(*(eq(k+'_n',p.get(k,k)) for k in STATE))
def frames(keys):return A(*(eq(k+'_n',k) for k in sorted(keys)))
def set_nested(k,c,j,v):return store(k,c,store(sel(k,c),j,v))
def admission_guard():
    # Actual frozen ROB or retired-buffer entry; no new architectural event.
    rob=A(R.execute_guard('ab_entry'),eq('x',R.address('ab_entry')),
          O(A(eq('newop','1'),R.spec_miss_guard('ab_entry')),A(eq('newop','3'),eq(R.op('ab_entry'),'2'))))
    buf=A(eq('newop','3'),W.live('ab_entry'),eq('x',W.at('addr','ab_entry')))
    oldtag=tag('x','u')
    return A(admitting(),eq('u','ab_core'),eq('s','ab_slot'),M.line('x'),
        ite('ab_buffer',buf,rob),neg(C.conflict('x')),
        O(eq(oldtag,'x'),eq(oldtag,NONE),eq(rev(oldtag,'u'),NONE)),
        O(A(eq('newop','1'),eq(C.mode('x'),'0')),A(eq('newop','3'),B.is_(C.mode('x'),0,1,4))))
def advance_admit():
    last=eq('ab_slot','(- T 1)');end=eq('ab_core','(- N 1)')
    return {'ab_phase':ite(A(last,end),'2','1'),'ab_core':ite(last,ite(end,'0','(+ ab_core 1)'),'ab_core'),
            'ab_slot':ite(last,'0','(+ ab_slot 1)'),'ab_index':'0'}
def origin_id():return ite('ab_buffer',C.I.tag('ab_entry'),R.at('id','ab_entry'))
def patch(n):
    guard,p=Q.parts(n)
    return q(guard),{MAP[k]:q(v) for k,v in p.items()}
def extras():
    return A(P.U.events(),P.events())
def step(n):
    if n=='skip':
        return A(admitting(),assign(advance_admit()),frames(BASE),extras())
    if n=='finish':
        return A(servicing(),quiet(),assign({'ab_phase':'0','ab_index':'0'}),frames(BASE),extras())
    g,p=patch(n)
    if n=='credit':
        extra={**advance_admit(),'ab_origin_kind':set_nested('ab_origin_kind','u','s',ite('ab_buffer','2','1')),
              'ab_origin_id':set_nested('ab_origin_id','u','s',origin_id())}
        return A(admission_guard(),g,assign({**p,**extra}),
                 eq('cap_tag_n',store('cap_tag','u',store(C.c('tag'),C.slot('x'),'x'))),
                 frames(set(BASE)-{'cap_tag'}),extras())
    # Fixed complete rounds: directory, N receivers, N CPUs for each line.
    k=Q.actor(n);width='(+ 1 (* 2 N))';i=f'(mod ab_index {width})'
    actor=A(eq('x',f'(div ab_index {width})'),valid('u'),
            eq(i,'0') if k==0 else eq(i,f'(+ 1 {"0" if k==1 else "N"} u)'))
    # For all CPU steps the reverse map selects the only credited/active slot.
    # A no-slot witness can be -1 on idle; only actual issue/completion accesses it.
    if k==2:g=A(g,eq('s',rev('x','u')),imp(slot('s'),eq('newop',tb('op','s','u'))))
    ram=p.get('sc_ram_v','sc_ram_v');wr=neg(eq(sel(ram,'x'),F.ram('v')))
    real={k:v for k,v in p.items() if k in BASE and k!='sc_ram_v'}
    # RAM is a legal bypass of the non-inclusive shared caches; writebacks
    # use the existing write-through update of every matching resident copy.
    macro=F.macro('false',wr,'x',sel(ram,'x'),sel('w_ref','x'))
    return A(servicing(),neg(quiet()),actor,g,
             assign({**p,'ab_index':f'(mod (+ ab_index 1) {actor_count()})'}),
             *(eq(k+'_n',v) for k,v in real.items()),macro,
             frames(set(BASE)-set(real)-set(F.STATE)),extras())
def base_case(n,t):
    begin=A('ab_begin','(> T 0)',old_idle(True))
    return A(ready(),t,assign({'ab_phase':ite(begin,'1','0'),'ab_core':'0','ab_slot':'0','ab_index':'0'}))
def catalogue():
    for n,t in P.catalogue():yield 'base/'+n,base_case(n,t)
    for n in ['skip','finish',*NAMES]:yield 'batch/'+n,step(n)
def transition():return O(*(t for _,t in catalogue()))
def declarations():
    return P.decls()+'\n'+'\n'.join(f'(declare-const {k} {v})' for k,v in
        {**INPUT,**{suf(k,n):v for k,v in STATE.items() for n in (False,True)}}.items())
def batch_bound():return '(+ (* N T) (* (+ (* 8 N) 20) '+actor_count()+') 1)'
