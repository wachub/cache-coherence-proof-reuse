"""C31: optional, capacity-parametric FIFO transport around the frozen C30.

Epochs serialize source steps with physical message transmission. Frozen source
lanes are one-slot endpoint reservations; no protocol actor may read a newly
produced lane until the entire transport epoch has drained. A zero capacity
denotes an unbounded FIFO, not a queue of size zero.
"""
import finite_shared_cache as F
from verify_integrated_induction import M,W,A,O,neg,eq,imp,sel
from parameterized_progress import ite,store,valid
import verify_integrated_totality as T

KINDS=('rqR','rqW','inv','recall','grS','grM','ack','gack','wb')
J=len(KINDS)
AI=W.AI; AA=W.AA
AB='(Array Int Bool)'; AAB='(Array Int (Array Int Bool))'; AAAB='(Array Int (Array Int (Array Int Bool)))'
STATIC={'nt_mode':'Int','nt_cap':AI}  # 0 abstract; 1 explicit, each cap >=0
STATE={'nt_phase':'Int','nt_kind':'Int','nt_line':'Int','nt_core':'Int',
       'nt_len':AI,'nt_due':AAAB,'nt_received':AAAB,
       **{'nt_q'+f:AA for f in ('line','core','version','data')}}
EVENT={'nt_source_tick':'Bool','nt_delivery':'Bool','nt_rx_kind':'Int','nt_rx_line':'Int','nt_rx_core':'Int','nt_rx_version':'Int','nt_rx_data':'Int'}
SOURCE={k[:-2]:T.TYPES[k] for k in sorted(T.STATE_NEXT) if k not in ('g_mem_n','hv_n')}
SOURCE.update(F.STATE)
assert not set(SOURCE)&set(STATE)
assert all('g_'+k in SOURCE for k in KINDS)

def s(k,n=False):return k+('_n' if n else '')
def kind(t):return A(f'(<= 0 {t})',f'(< {t} {J})')
def row(k,t='nt_kind',n=False):return sel(s(k,n),t)
def length(t='nt_kind',n=False):return row('nt_len',t,n)
def cap(t='nt_kind'):return sel('nt_cap',t)
def credit(t='nt_kind',n=False):return f'(- {cap(t)} {length(t,n)})'
def bit(k,t,a,c,n=False):return sel(sel(row(k,t,n),a),c)
def setbit(k,t,a,c,value):return store(k,t,store(row(k,t),a,store(sel(row(k,t),a),c,value)))
def slot(f,i,t='nt_kind',n=False):return sel(row('nt_q'+f,t,n),i)
def choose(t,values,default):
    out=default
    for i,v in reversed(list(enumerate(values))):out=ite(eq(t,str(i)),v,out)
    return out
def lane(t,a,c,n=False):
    return choose(t,[sel(sel(s('g_'+k,n),a),c) for k in KINDS],'false')
def version(t,a,c,n=False):
    return choose(t,[sel(sel(s('g_'+('grv' if k in ('grS','grM') else 'wbv'),n),a),c)
                     if k in ('grS','grM','wb') else '0' for k in KINDS],'0')
def data(t,a,c,n=False):
    return ite(O(*(eq(t,str(KINDS.index(k))) for k in ('grS','grM','wb'))),W.value(a,version(t,a,c,n),n),'0')
def produced(t,a,c):
    return A(kind(t),M.line(a),valid(c),lane(t,a,c,True),
             O(neg(lane(t,a,c)),neg(eq(version(t,a,c),version(t,a,c,True))),
               neg(eq(data(t,a,c),data(t,a,c,True)))))
def bits_empty():return M.const(AAAB,M.const(AAB,M.const(AB,'false')))
def due_map():return M.lam('nt_t',M.lam('nt_a',M.lam('nt_c',produced('nt_t','nt_a','nt_c'))))
def empty_queue():return M.const(AA,M.const(AI,'0'))
def static():return A(O(eq('nt_mode','0'),eq('nt_mode','1')),M.forall('nt_t',kind('nt_t'),f'(>= {cap("nt_t")} 0)'))
def small_static():return A('(>= N 1)','(>= L 1)',static())
def fresh(explicit=False):
    return {'nt_phase':ite(eq('nt_mode','1'),'1','0') if explicit else '0',
            'nt_kind':'0','nt_line':'0','nt_core':'0','nt_len':M.const(AI,'0'),
            'nt_due':ite(eq('nt_mode','1'),due_map(),bits_empty()) if explicit else bits_empty(),
            'nt_received':bits_empty(),**{k:empty_queue() for k in STATE if k.startswith('nt_q')}}
def assignments(p):return A(*(eq(s(k,True),p.get(k,k)) for k in STATE))
def events(delivery=False,source=False):
    fields={'nt_source_tick':'true' if source else 'false','nt_delivery':'true' if delivery else 'false'}
    fields.update({'nt_rx_'+f:slot(f,'0') if delivery else '0' for f in ('line','core','version','data')})
    fields['nt_rx_kind']='nt_kind' if delivery else '0'
    return A(*(eq(k,v) for k,v in fields.items()))
def initial():return A(F.initial(),static(),*(eq(k,v) for k,v in fresh().items()))
def source_case(label):
    return A(eq('nt_phase','0'),F.actual_case(label),assignments(fresh(True)),events(source=True))
def source_case_components(label):
    # Exactly the source relation conjoined with a deterministic, total extension.
    return [eq('nt_phase','0'),F.actual_case(label),assignments(fresh(True)),events(source=True)]
def freeze():return A(*(eq(s(k,True),k) for k in SOURCE))
def advance():
    endc=eq('nt_core','(- N 1)'); enda=eq('nt_line','(- L 1)')
    return {'nt_core':ite(endc,'0','(+ nt_core 1)'),
            'nt_line':ite(endc,ite(enda,'0','(+ nt_line 1)'),'nt_line'),
            'nt_phase':ite(A(endc,enda),'2','1')}
def append():
    p=advance()
    p['nt_len']=store('nt_len','nt_kind',f'(+ {length()} 1)')
    for f,v in [('line','nt_line'),('core','nt_core'),('version',version('nt_kind','nt_line','nt_core')),('data',data('nt_kind','nt_line','nt_core'))]:
        k='nt_q'+f;p[k]=store(k,'nt_kind',store(row(k),length(),v))
    return p
def pop():
    p={'nt_len':store('nt_len','nt_kind',f'(- {length()} 1)'),
       'nt_received':setbit('nt_received','nt_kind',slot('line','0'),slot('core','0'),'true')}
    for f in ('line','core','version','data'):
        k='nt_q'+f
        # Dense live prefix, no reading or storing at a physical index >= capacity.
        p[k]=store(k,'nt_kind',M.lam('nt_i',ite(A('(<= 0 nt_i)',f'(< nt_i (- {length()} 1))'),
              slot(f,'(+ nt_i 1)'), '0')))
    return p
def next_kind():
    last=eq('nt_kind',str(J-1))
    return {'nt_phase':ite(last,'0','1'),'nt_kind':ite(last,'0','(+ nt_kind 1)'),
            'nt_line':'0','nt_core':'0'}
def specs():
    scanning=eq('nt_phase','1');draining=eq('nt_phase','2')
    wants=bit('nt_due','nt_kind','nt_line','nt_core')
    room=O(eq(cap(),'0'),f'(> {credit()} 0)')
    yield 'skip',A(scanning,neg(wants)),advance(),False
    yield 'enqueue',A(scanning,wants,room),append(),False
    yield 'full_backpressure',A(scanning,wants,neg(room),f'(> {length()} 0)'),pop(),True
    yield 'drain',A(draining,f'(> {length()} 0)'),pop(),True
    yield 'next_kind',A(draining,eq(length(),'0')),next_kind(),False
def micro_case(label):
    guard,patch,delivery={k:(g,p,d) for k,g,p,d in specs()}[label]
    return A(eq('nt_mode','1'),guard,freeze(),assignments(patch),events(delivery))
def catalogue():
    for label,_ in F.catalogue():yield 'source/'+label,source_case(label)
    for k,*_ in specs():yield 'transport/'+k,micro_case(k)
def transition():return O(*(v for _,v in catalogue()))
def rank(n=False):
    p,t,a,c=(s(k,n) for k in ('nt_phase','nt_kind','nt_line','nt_core'))
    later=f'(- {J-1} {t})'; remaining=f'(+ (* (- L 1 {a}) N) (- N {c}))'
    return ite(eq(p,'0'),'0',f'(+ (* 2 {later} L N) (* 2 (- {J} {t})) {length(t,n)} {ite(eq(p,"1"),f"(* 2 {remaining})","(- 1)")})')
def bound():return f'(+ (* {2*J} N L) {2*J})'
def control_shape(n=False):
    p,t,a,c=(s(k,n) for k in ('nt_phase','nt_kind','nt_line','nt_core'))
    return A(O(eq(p,'0'),eq(p,'1'),eq(p,'2')),kind(t),M.line(a),valid(c),
             imp(eq('nt_mode','0'),eq(p,'0')),imp(eq(p,'0'),A(eq(t,'0'),eq(a,'0'),eq(c,'0'))),
             imp(eq(p,'2'),A(eq(a,'0'),eq(c,'0'))))
def control_inv(n=False):
    p=s('nt_phase',n)
    return A(control_shape(n),f'(<= 0 {rank(n)})',f'(<= {rank(n)} {bound()})',imp(neg(eq(p,'0')),f'(> {rank(n)} 0)'))
def length_inv(t,n=False):
    p=s('nt_phase',n);active=s('nt_kind',n);b=length(t,n)
    return A(f'(<= 0 {b})',imp(neg(eq(cap(t),'0')),f'(<= {b} {cap(t)})'),
             imp(O(eq(p,'0'),neg(eq(t,active))),eq(b,'0')))
def before(a,c,b,d):return O(f'(< {a} {b})',A(eq(a,b),f'(< {c} {d})'))
def live(t,i,n=False):return A(kind(t),f'(<= 0 {i})',f'(< {i} {length(t,n)})')
def packet_inv(t,i,n=False):
    a=slot('line',i,t,n);c=slot('core',i,t,n)
    return imp(live(t,i,n),A(M.line(a),valid(c),lane(t,a,c,n),bit('nt_due',t,a,c,n),
        neg(bit('nt_received',t,a,c,n)),eq(slot('version',i,t,n),version(t,a,c,n)),
        eq(slot('data',i,t,n),data(t,a,c,n)),
        imp(eq(s('nt_phase',n),'1'),before(a,c,s('nt_line',n),s('nt_core',n)))))
def order_inv(t,i,j,n=False):
    return imp(A(live(t,i,n),live(t,j,n),f'(< {i} {j})'),
        before(slot('line',i,t,n),slot('core',i,t,n),slot('line',j,t,n),slot('core',j,t,n)))
def declarations(full=True):
    base=F.declarations() if full else '\n'.join(f'(declare-const {k} {v})' for k,v in {'N':'Int','L':'Int',**{s(k,n):v for k,v in SOURCE.items() if k in ('w_payload','g_grv','g_wbv') or k in ('g_'+x for x in KINDS) for n in (False,True)}}.items())
    return base+'\n'+'\n'.join(f'(declare-const {k} {v})' for k,v in {**STATIC,**{s(k,n):v for k,v in STATE.items() for n in (False,True)},**EVENT,**{k:'Int' for k in ('nt_ot','nt_oi','nt_oj','nt_oa','nt_oc')}}.items())

def scanned(t,a,c,n=False):
    p,k,x,u=(s(v,n) for v in ('nt_phase','nt_kind','nt_line','nt_core'))
    return O(eq(p,'0'),f'(< {t} {k})',A(eq(t,k),O(eq(p,'2'),before(a,c,x,u))))
def lane_domain(t,a,c):return A(kind(t),M.line(a),valid(c))
def outstanding(t,a,c,n=False):
    return A(bit('nt_due',t,a,c,n),scanned(t,a,c,n),neg(bit('nt_received',t,a,c,n)))
def entry(t,a,c,i,n=False):
    return A(live(t,i,n),eq(slot('line',i,t,n),a),eq(slot('core',i,t,n),c))
def endpoint_inv(t,a,c,n=False):
    return A(imp(bit('nt_due',t,a,c,n),lane(t,a,c,n)),
             imp(bit('nt_received',t,a,c,n),A(bit('nt_due',t,a,c,n),scanned(t,a,c,n))))
