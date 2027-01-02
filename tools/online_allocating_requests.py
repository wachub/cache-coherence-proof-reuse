"""C35 candidate: continuous allocating credits, per-line ownership transfer.

No global batch boundary. Source, admission, one TBE actor, and local return
are interleaved by a four-stage clock. A finite per-core/line admission
budget between successful source ticks prevents adversarial refill. Receipts
are optional H>=0 hints. Original architectural publication remains authoritative.
"""
import overlapping_allocating_requests as P
import p2_local_composition as LC
import verify_integrated_induction as V
import verify_integrated_totality as VT
from parameterized_progress import A,O,neg,eq,imp,ite,sel,store,valid,NONE,ZERO
from verify_integrated_induction import M,W,R,B,S,C

Q=P.Q; F=P.F; MP=P.P; U=MP.U
EXTRA={'on_used':R.AB2,**{'rc_'+k:f'(Array Int (Array Int {t}))' for k,t in LC.RF.items()}}
STATE={**P.STATE,**EXTRA}; BASE=P.BASE
INPUT={'rh_h':'Int','rh_slot':'Int','rh_ri':'Int','rh_v':'Int'} # H is static; other names are proof witnesses
EVENT={'on_credit':'Bool','on_take':'Bool','on_return':'Bool','on_receipt':'Bool','on_receipt_value':'Int'}
def suf(k,n=False):return k+('_n' if n else '')
def phase(i,n=False):return eq(suf('lo_phase',n),str(i))
def used(c,a,n=False):return sel(sel(suf('on_used',n),c),a)
def clear_used():return M.const(R.AB2,ZERO)
def rc(k,c='u',j=None,n=False):
    if j is None:j=f'(mod {R.at("id","0",c,n)} rh_h)'
    return sel(sel(suf('rc_'+k,n),c),j)
def initial_terms():
    return {**P.init_terms(),'on_used':clear_used(),
       **{'rc_'+k:M.const(EXTRA['rc_'+k],M.const(f'(Array Int {t})','false' if t=='Bool' else '0')) for k,t in LC.RF.items()}}
def initial():return A(MP.initial(),'(>= T 0)','(>= rh_h 0)',*(eq(k,v) for k,v in initial_terms().items()))
def control(n=False):
    return A(B.is_(suf('lo_phase',n),0,1,2,3),
        imp(eq('T','0'),phase(0,n)),imp(neg(phase(0,n)),'(> T 0)'),
        valid(suf('lo_core',n)),imp('(> T 0)',Q.slot(suf('lo_slot',n))),
        f'(<= 0 {suf("lo_index",n)})',f'(< {suf("lo_index",n)} {P.actors()})')
def assign(p):return A(*(eq(k+'_n',p.get(k,k)) for k in STATE))
def rel(p):
    return A(*(eq(k+'_n',p.get(k,k)) for k in BASE|STATE))
def frames(keys):return P.frames(keys)
def events(credit=False,take=False,ret=False,receipt=False,value='0'):
    return A(*(eq(k,v) for k,v in {'on_credit':str(credit).lower(),'on_take':str(take).lower(),
         'on_return':str(ret).lower(),'on_receipt':str(receipt).lower(),'on_receipt_value':value}.items()))
def no_old_events(n=None):return A(U.events(),MP.events(),P.event(n))
def line():return f'(div lo_index (+ 1 (* 2 N)))'
def next_admit():
    last=eq('lo_slot','(- T 1)')
    return {'lo_phase':'2','lo_slot':ite(last,'0','(+ lo_slot 1)'),
       'lo_core':ite(last,f'(mod (+ lo_core 1) N)','lo_core')}
def next_service():return {'lo_phase':'3'}
def next_return():return {'lo_phase':'0','lo_index':f'(mod (+ lo_index 1) {P.actors()})'}
def next_source(success):
    p={'lo_phase':ite('(> T 0)','1','0')}
    if success:p['on_used']=clear_used()
    return p
def has_lease(n=False):
    return M.exists('on_a',M.line('on_a'),P.lease('on_a',n))
def receipt_patch(n):
    if n!='complete_read':return {}
    capture=A('(> rh_h 0)',neg('lo_stale'),eq('lo_event_kind','1'))
    idx='(mod lo_event_id rh_h)'; v=sel(P.project('x')['val'],'u')
    payload={'ok':'true','id':'lo_event_id','epoch':'lo_event_epoch','addr':'lo_event_line','ver':v,'value':W.value('x',v)}
    return {'rc_'+k:ite(capture,P.nested('rc_'+k,'lo_event_core',idx,q),'rc_'+k) for k,q in payload.items()}
def credit_guard():
    # Use the actual physical view, not the frozen base cache image.
    rob_miss=VT.inst(R.spec_miss_guard('ab_entry'),{'g_mode':M.lam('on_l',M.lam('on_c',P.mode('on_l','on_c')))})
    rob=A(R.execute_guard('ab_entry'),eq('x',R.address('ab_entry')),
          O(A(eq('newop','1'),rob_miss),A(eq('newop','3'),eq(R.op('ab_entry'),'2'))))
    buf=A(eq('newop','3'),W.live('ab_entry'),eq('x',W.at('addr','ab_entry')))
    t=P.actual_tag('x','u')
    conflict=A(M.line(t),neg(eq(t,'x')),O(neg(eq(P.mode(t,'u'),'0')),neg(eq(P.rev(t,'u'),NONE))))
    # If the old physical tag is for another lease, do not steal it even
    # if invalid: its protected relationship is needed until local return.
    return A(phase(1),eq('u','lo_core'),eq('s','lo_slot'),valid('u'),Q.slot('s'),M.line('x'),
       MP.ready(),eq('nt_phase','0'),neg(used('u','x')),ite('ab_buffer',buf,rob),
       neg(conflict),imp(P.protected('u',C.slot('x')),eq(t,'x')),
       P.no_slot_use('u',C.slot('x')),
       O(A(eq('newop','1'),eq(P.mode('x','u'),'0')),A(eq('newop','3'),B.is_(P.mode('x','u'),0,1,4))))
def credit_parts(fresh):
    g,p=P.patch('credit')
    p.update(lo_tag=P.nested('lo_tag','u',C.slot('x'),'x'),
       lo_origin_kind=P.nested('lo_origin_kind','u','s',ite('ab_buffer','2','1')),
       lo_origin_id=P.nested('lo_origin_id','u','s',P.A33.origin_id()))
    # Compose the exact local take patch with the credit update using
    # capture-avoiding simultaneous substitution. No intermediate state
    # is visible to the scheduler. Base source state is unchanged.
    if fresh:
        take=LC.take_terms()
        g=VT.inst(g,take)
        p={**take,**{k:VT.inst(v,take) for k,v in p.items()}}
    guard=A(credit_guard(),LC.take_ready() if fresh else P.lease('x'),g)
    patch={**p,**next_admit(),'on_used':P.nested('on_used','u','x','true')}
    return guard,patch
def credit(fresh):
    g,p=credit_parts(fresh)
    return A(g,rel(p),no_old_events(),events(credit=True,take=fresh))
def local_parts(n):
    if n=='skip_admit':return phase(1),next_admit()
    if n=='skip_source':return A(phase(0),'(> T 0)',has_lease()),next_source(False)
    if n=='skip_unleased':return A(phase(2),eq('x',line()),M.line('x'),neg(P.lease('x'))),next_service()
    if n=='return':
        return A(phase(3),eq('x',line()),LC.local_ready()),{**LC.return_terms(),**next_return()}
    if n=='skip_return':
        return A(phase(3),eq('x',line()),M.line('x'),neg(LC.local_ready())),next_return()
    g,p=P.patch(n)
    if Q.actor(n)==2:g=A(g,eq('s',P.rev('x','u')),imp(Q.slot('s'),eq('newop',P.tb('op','s','u'))))
    return A(phase(2),P.actor(n),P.lease('x'),g),{**p,**next_service(),**receipt_patch(n)}
def local(n):
    g,p=local_parts(n)
    return A(g,rel(p),no_old_events(n),events(ret=n=='return'))
def base(label,t):
    # Reuse every old source relation exactly, with the C34 separation arbiter.
    # T=0 no inserted ticks. Source success is the only admission-budget reset.
    return A(phase(0),t,P.observable_guard(label),P.source_arbiter(),assign(next_source(True)),
         P.event(foreground=True),events())
def receipt_guard():
    a=S.addr();mode=P.mode(a,'u')
    return A(phase(0),MP.ready(),eq('nt_phase','0'),valid('u'),'(> rh_h 0)',S.legal(),eq(S.op(),'1'),S.stage(0),
       neg(W.b()),neg(C.c('wait')),neg(V.X.sp('active')),W.input_ok(),W.no_match(a),
       R.live('0'),rc('ok'),eq(rc('id'),R.at('id','0')),eq(rc('addr'),a),M.line(a),neg(P.lease(a)),
       eq(P.actual_tag(a,'u'),a),O(B.is_(mode,1,2,3),A('moesi',eq(mode,'4'))),
       eq(rc('ver'),sel(sel('g_val',a),'u')))
def receipt_source():
    a=S.addr();v=rc('value')
    action=S.patches(dict(S.ret(),regs=S.wr(v)))
    changes=set(S.SF)|set(W.WF)|set(R.RF)|set(V.X.XF)|set(W.CT)|set(U.STATE)|set(MP.STATE)
    # The actual clock mark, transport epoch and request-window scan are
    # exactly those of an ordinary architectural CPU source tick.
    return A(receipt_guard(),action,R.patchrel(R.advance()),W.patchrel({'w_allow':W.spend(),'w_result':W.setc('result',v)}),
       V.X.patchrel({'used':'false'}),W.schedule(('2','0','u','0')),frames(set(BASE)-changes),
       U.assignments(U.fresh(True)),U.events(source=True),MP.assign(MP.phase_start()),MP.events(label='source/receipt'),
       P.source_arbiter(),assign(next_source(True)),P.event(foreground=True),events(receipt=True,value=v))
LOCAL=['skip_source','skip_admit','skip_unleased','return','skip_return',*[n for n in P.NAMES if n!='credit']]
def catalogue():
    for label,t in MP.catalogue():yield 'base/'+label,base(label,t)
    yield 'base/receipt',receipt_source()
    yield 'online/credit_new',credit(True)
    yield 'online/credit_existing',credit(False)
    for n in LOCAL:yield 'online/'+n,local(n)
def transition():return O(*(t for _,t in catalogue()))
def declarations():
    return P.declarations()+'\n'+'\n'.join(f'(declare-const {k} {v})' for k,v in {**INPUT,**EVENT,
       **{suf(k,n):v for k,v in EXTRA.items() for n in (False,True)}}.items())
