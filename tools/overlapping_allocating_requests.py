"""C34: overlapping foreground and allocating permission engines via line leases.

The base C32 arrays on leased lines are frozen logical snapshots, NOT an
additional physical cache. The actual per-line controller is the overlay on a
leased line, base elsewhere. New backing-version updates reside in a private
writeback escrow until join. The foreground executes exact C32 transitions on
unleased lines/nonconflicting private slots while the permission engine runs.
No architectural data publication by permission engine; no cancellation of
in-flight coherence, only exact stale-consumer discard on completion.
"""
import allocating_request_batch as A33
import multi_request_window as P
import parameterized_tbe as Q
import parameterized_capacity as C
import finite_shared_cache as F
from verify_integrated_induction import M,W,R,B,S
import verify_integrated_totality as VT
from parameterized_progress import A,O,neg,eq,imp,ite,sel,store,valid,NONE,ZERO

BASE=A33.BASE
MAP={k:'lo_'+k for k in Q.F}
STATE={**{MAP[k]:v for k,v in Q.F.items()},'lo_tag':W.AA,'lo_lease':W.AB,
       'lo_phase':'Int','lo_core':'Int','lo_slot':'Int','lo_index':'Int',
       'lo_origin_kind':W.AA,'lo_origin_id':W.AA}
INPUT={**A33.INPUT,'lo_begin':'Bool','lo_obs_slot':'Int','lo_obs_core':'Int','lo_obs_line':'Int','lo_obs_level':'Int','lo_obs_pos':'Int'}
EVENT={'lo_done':'Bool','lo_stale':'Bool','lo_event_core':'Int','lo_event_slot':'Int',
       'lo_event_line':'Int','lo_event_epoch':'Int','lo_event_kind':'Int','lo_event_id':'Int',
       'lo_foreground':'Bool'}
NAMES=A33.NAMES
LF=tuple(k for k in B.F if k not in ('busy','op'))
def suf(k,n=False):return k+('_n' if n else '')
def q(s):return B.repl(s,{**MAP,**{k+'_n':v+'_n' for k,v in MAP.items()}})
def project(a,n=False):return {k:q(v) for k,v in Q.project(a,n).items()}
def line_inv(a,n=False):return q(Q.at(B.invariant(),a,n))
def pool(c,n=False):return q(Q.pool_inv(c,n))
def tb(k,j,c,n=False):return q(Q.tb(k,j,c,n))
def rev(a,c,n=False):return q(Q.rev(a,c,n))
def occupied(j,c,n=False):return neg(eq(tb('state',j,c,n),'0'))
def lease(a,n=False):return sel(suf('lo_lease',n),a)
def tag(a,c,n=False):return sel(sel(suf('lo_tag',n),c),C.slot(a))
def protected(c,k,n=False):
    a=sel(sel(suf('lo_tag',n),c),k)
    return A(M.line(a),lease(a,n))
def old_tag_protected(c,k,n=False):
    a=sel(sel(suf('cap_tag',n),c),k)
    return imp(A(M.line(a),lease(a,n)),protected(c,k,n))
def actual_tag(a,c,n=False):return ite(protected(c,C.slot(a),n),tag(a,c,n),C.tag(a,c,n))
def mode(a,c,n=False):return ite(lease(a,n),sel(project(a,n)['mode'],c),C.mode(a,c,n))
def private_capacity(a,c,n=False):
    return A(imp(neg(eq(mode(a,c,n),'0')),eq(actual_tag(a,c,n),a)),
        imp(neg(eq(rev(a,c,n),NONE)),A(lease(a,n),eq(actual_tag(a,c,n),a))))
def permission_only(j,c,n=False):
    return imp(occupied(j,c,n),A(B.is_(tb('op',j,c,n),1,3),lease(tb('line',j,c,n),n)))
def old_line_quiet(a,n=False):
    return A(eq(sel(suf('g_tx',n),a),NONE),neg(sel(suf('e_pending',n),a)),
        M.forall('lo_qc',valid('lo_qc'),A(neg(A(W.b('lo_qc',n),eq(W.target('lo_qc',n),a))),
          neg(A(C.c('wait','lo_qc',n),eq(C.c('want','lo_qc',n),a))))))
def no_slot_use(c,k,n=False):
    return A(neg(A(W.b(c,n),eq(C.slot(W.target(c,n)),k))),
             neg(A(C.c('wait',c,n),eq(C.slot(C.c('want',c,n)),k))))
def separation(n=False):
    return A(M.forall('lo_la',A(M.line('lo_la'),lease('lo_la',n)),old_line_quiet('lo_la',n)),
        M.forall('lo_lc',valid('lo_lc'),M.forall('lo_lk',A('(<= 0 lo_lk)','(< lo_lk C)',protected('lo_lc','lo_lk',n)),
            no_slot_use('lo_lc','lo_lk',n))))
def quiet(n=False):
    return A(M.forall('lo_qc',valid('lo_qc'),M.forall('lo_qs',Q.slot('lo_qs'),neg(occupied('lo_qs','lo_qc',n)))),
             M.forall('lo_qa',A(M.line('lo_qa'),lease('lo_qa',n)),eq(project('lo_qa',n)['tx'],NONE)))
def ready(n=False):return eq(suf('lo_phase',n),'0')
def admitting(n=False):return eq(suf('lo_phase',n),'1')
def service(n=False):return eq(suf('lo_phase',n),'2')
def opportunity(n=False):return eq(suf('lo_phase',n),'3')
def actors():return A33.actor_count()
def control(n=False):
    return A(B.is_(suf('lo_phase',n),0,1,2,3),imp(neg(ready(n)),'(> T 0)'),
        imp(admitting(n),A(valid(suf('lo_core',n)),Q.slot(suf('lo_slot',n)),eq(suf('lo_index',n),'0'))),
        imp(O(service(n),opportunity(n)),A(f'(<= 0 {suf("lo_index",n)})',f'(< {suf("lo_index",n)} {actors()})')))
def copy_terms(n=False):
    # Source snapshot made at admission start, which is finite and atomic
    # with respect to source ticks. Nonleased overlay rows are inactive.
    return {MAP['t_'+k]:suf('sc_ram_v' if k=='mem' else 'g_'+k,n) for k in LF}|{'lo_tag':suf('cap_tag',n)}
def init_terms():
    terms={}
    for k,v in Q.F.items():
        if k.startswith('tb_'):
            terms[MAP[k]]=M.const(v,M.const(W.AI,NONE if k in ('tb_reverse','tb_line') else '0'))
        else:terms[MAP[k]]=M.const(v,M.line_init()[k[2:]])
    return {**terms,'lo_tag':M.const(W.AA,M.const(W.AI,NONE)),'lo_lease':ZERO,
        'lo_phase':'0','lo_core':'0','lo_slot':'0','lo_index':'0',
        'lo_origin_kind':M.const(W.AA,M.const(W.AI,'0')),'lo_origin_id':M.const(W.AA,M.const(W.AI,'0'))}
def initial():return A(P.initial(),'(>= T 0)',*(eq(k,v) for k,v in init_terms().items()))
def assign(p):return A(*(eq(k+'_n',p.get(k,k)) for k in STATE))
def frames(keys):return A(*(eq(k+'_n',k) for k in sorted(keys)))
def nested(k,c,j,v):return store(k,c,store(sel(k,c),j,v))
def origin(k,j='s',c='u',n=False):return sel(sel(suf('lo_origin_'+k,n),c),j)
def origin_live():
    rid=origin('id');kind=origin('kind')
    return ite(eq(kind,'1'),P.id_live('u',rid),
        M.exists('lo_bi',W.live('lo_bi'),eq(C.I.tag('lo_bi'),rid)))
def event(n=None,foreground=False):
    done=n is not None and n.startswith('complete_')
    p={k:'false' if v=='Bool' else '0' for k,v in EVENT.items()}
    p['lo_foreground']='true' if foreground else 'false'
    if done:p.update(lo_done='true',lo_stale=neg(origin_live()),lo_event_core='u',lo_event_slot='s',
        lo_event_line='x',lo_event_epoch=tb('epoch','s','u'),lo_event_kind=origin('kind'),lo_event_id=origin('id'))
    return A(*(eq(k,v) for k,v in p.items()))
def extras(n=None):return A(P.U.events(),P.events(),event(n))
def admission():
    rob=A(R.execute_guard('ab_entry'),eq('x',R.address('ab_entry')),
          O(A(eq('newop','1'),R.spec_miss_guard('ab_entry')),A(eq('newop','3'),eq(R.op('ab_entry'),'2'))))
    buf=A(eq('newop','3'),W.live('ab_entry'),eq('x',W.at('addr','ab_entry')))
    t=tag('x','u')
    # Snapshot old physical modes during the frozen admission scan.
    conflict=A(M.line(t),neg(eq(t,'x')),neg(eq(sel(project(t)['mode'],'u'),'0')))
    return A(admitting(),eq('u','lo_core'),eq('s','lo_slot'),M.line('x'),
        ite('ab_buffer',buf,rob),old_line_quiet('x'),neg(conflict),
        O(eq(t,'x'),eq(t,NONE),eq(rev(t,'u'),NONE)),
        M.forall('lo_ac',A(valid('lo_ac'),O(eq('lo_ac','u'),eq(tag('x','lo_ac'),'x'))),
            no_slot_use('lo_ac',C.slot('x'))),
        O(A(eq('newop','1'),eq(C.mode('x'),'0')),A(eq('newop','3'),B.is_(C.mode('x'),0,1,4))))
def advance():
    last=eq('lo_slot','(- T 1)');end=eq('lo_core','(- N 1)')
    return {'lo_phase':ite(A(last,end),'2','1'),'lo_core':ite(last,ite(end,'0','(+ lo_core 1)'),'lo_core'),
            'lo_slot':ite(last,'0','(+ lo_slot 1)'),'lo_index':'0'}
def patch(n):
    g,p=Q.parts(n)
    return q(g),{MAP[k]:q(v) for k,v in p.items()}
def actor(n):
    k=Q.actor(n);width='(+ 1 (* 2 N))';i=f'(mod lo_index {width})'
    return A(eq('x',f'(div lo_index {width})'),valid('u'),eq(i,'0') if k==0 else eq(i,f'(+ 1 {"0" if k==1 else "N"} u)'))
def next_service():return {'lo_phase':'3','lo_index':f'(mod (+ lo_index 1) {actors()})'}
def join_terms():
    # Atomically return leased lines (the physical coherence controller)
    # and commit escrowed dirty writebacks to real RAM and matching shared
    # WT copies. Foreground fills/other RAM writes are retained exactly.
    a='lo_ja';c='lo_jc';k='lo_jk';h='lo_jh';i='lo_ji'
    out={'g_'+f:M.lam(a,ite(A(M.line(a),lease(a)),project(a)[f],sel('g_'+f,a))) for f in LF if f!='mem'}
    ram_v=M.lam(a,ite(A(M.line(a),lease(a)),project(a)['mem'],F.ram('v',a)))
    ram_d=M.lam(a,ite(A(M.line(a),lease(a)),W.value(a,project(a)['mem']),F.ram('d',a)))
    out.update(sc_ram_v=ram_v,sc_ram_d=ram_d,cap_tag=M.lam(c,M.lam(k,ite(A(valid(c),'(<= 0 lo_jk)','(< lo_jk C)',protected(c,k)),
        sel(sel('lo_tag',c),k),sel(sel('cap_tag',c),k)))))
    a=F.cell('sc_tag',h,i)
    wr=A(F.domain(h,i),F.vld(h,i),M.line(a),lease(a))
    out['sc_version']=M.lam(h,M.lam(i,ite(wr,project(a)['mem'],F.cell('sc_version',h,i))))
    out['sc_data']=M.lam(h,M.lam(i,ite(wr,W.value(a,project(a)['mem']),F.cell('sc_data',h,i))))
    return out
def step(n):
    if n=='skip_admit':return A(admitting(),assign(advance()),frames(BASE),extras())
    if n=='skip_foreground':return A(opportunity(),assign({'lo_phase':'2'}),frames(BASE),extras())
    if n=='skip_unleased':
        return A(service(),neg(quiet()),eq('x',f'(div lo_index (+ 1 (* 2 N)))'),M.line('x'),neg(lease('x')),
                 assign(next_service()),frames(BASE),extras())
    if n=='join':
        p=join_terms()
        return A(service(),quiet(),assign({'lo_phase':'0','lo_lease':ZERO,'lo_index':'0','lo_t_busy':M.const(Q.F['t_busy'],ZERO),
                     'lo_t_op':M.const(Q.F['t_op'],M.const(W.AI,'0')),
                     'lo_tb_state':M.const(W.AA,M.const(W.AI,'0')),'lo_tb_reverse':M.const(W.AA,M.const(W.AI,NONE))}),
                 *(eq(k+'_n',v) for k,v in p.items()),frames(set(BASE)-set(p)),extras())
    g,p=patch(n)
    if n=='credit':
        return A(admission(),g,assign({**p,**advance(),'lo_lease':store('lo_lease','x','true'),
            'lo_tag':nested('lo_tag','u',C.slot('x'),'x'),'lo_origin_kind':nested('lo_origin_kind','u','s',ite('ab_buffer','2','1')),
            'lo_origin_id':nested('lo_origin_id','u','s',A33.origin_id())}),frames(BASE),extras())
    if Q.actor(n)==2:g=A(g,eq('s',rev('x','u')),imp(Q.slot('s'),eq('newop',tb('op','s','u'))))
    return A(service(),neg(quiet()),actor(n),lease('x'),g,assign({**p,**next_service()}),frames(BASE),extras(n))

def line_frame(a):
    return A(*(eq(sel(('sc_ram_v' if k=='mem' else 'g_'+k)+'_n',a),sel('sc_ram_v' if k=='mem' else 'g_'+k,a)) for k in LF),
        eq(F.ram('d',a,True),F.ram('d',a)),eq(sel('w_payload_n',a),sel('w_payload',a)),eq(sel('w_ref_n',a),sel('w_ref',a)))
def source_arbiter():
    # A foreground proposal is legal only if it preserves every leased
    # line and every protected physical slot. A conflicting proposal waits;
    # skip_foreground ensures the permission engine cannot be obstructed.
    return A(M.forall('lo_fa',A(M.line('lo_fa'),lease('lo_fa')),line_frame('lo_fa')),
        M.forall('lo_fc',valid('lo_fc'),M.forall('lo_fk',A('(<= 0 lo_fk)','(< lo_fk C)',protected('lo_fc','lo_fk')),
            eq(sel(sel('cap_tag_n','lo_fc'),'lo_fk'),sel(sel('cap_tag','lo_fc'),'lo_fk')))),
        # Overlay state (including mask/slots) frames on every old tick.
        # No acquisition or eviction plan can use lease-bound resources.
        separation(True),
        M.forall('lo_fc',valid('lo_fc'),M.forall('lo_fk',A('(<= 0 lo_fk)','(< lo_fk C)'),old_tag_protected('lo_fc','lo_fk',True))),
        M.forall('lo_fc',valid('lo_fc'),M.forall('lo_fa',A(M.line('lo_fa'),neg(lease('lo_fa')),C.resident('lo_fa','lo_fc',True)),
            eq(actual_tag('lo_fa','lo_fc',True),'lo_fa'))))
def observable_guard(label):
    """Prohibit source reads of the logical snapshot as physical hits.
    Nonallocating transport scans only old lanes; old messages on leased
    lines are absent. CPU candidate prefetches from any leased line wait.
    """
    if label.startswith('base/source/'):
        name=label.removeprefix('base/source/')
        # An old directory/receiver idle or all-WT flush tick has no
        # physical message/line access on the leased lane; allow its clock
        # mark if the explicit line-frame arbiter succeeds. Similarly
        # architectural buffer/ALU ticks do not use the old target witness.
        nonaccess=name in ('backend_dir_idle','backend_net_idle','flush','enqueue','forward_load','fence','wait','spec_cpu_idle') or name.startswith(('frontend_idle','start_wait_'))
        g=[] if nonaccess else [neg(lease('x'))]
        if name.startswith('start_wait_'):g.append(neg(lease('want_line')))
        normal=VT.NORMAL.get(name)
        cpu=(normal and normal[0] in C.I.CPU_NAMES) or name.startswith(('spec_','start_wait_')) or name=='wait'
        if cpu:
            # Guard every potentially evaluated speculative cache read,
            # even if an optional candidate is not used. Store enqueue,
            # branch/ALU/head retirement can otherwise proceed normally.
            pred=ite('predict_taken',S.d('imm'),f'(+ {S.pc()} 1)')
            g.extend([imp(A(R.live('exec_j'),eq(R.op('exec_j'),'1'),M.line(R.address('exec_j'))),neg(lease(R.address('exec_j')))),
                imp(A(eq(S.op(),'1'),M.line(S.addr())),neg(lease(S.addr()))),
                imp(A(eq(S.op(),'6'),S.validpc(pred),eq(S.op(pred),'1'),M.line(S.addr(pred))),neg(lease(S.addr(pred))))])
        return A(*g)
    if label=='window/admit':return neg(lease(P.address()))
    if label=='window/sample':return neg(lease(P.tb('line')))
    return 'true'
def start_patch():
    begin=A('lo_begin','(> T 0)',P.ready(True),eq('nt_phase_n','0'))
    return {**{k:ite(begin,v,k) for k,v in copy_terms(True).items()},
            'lo_phase':ite(begin,'1','0'),'lo_core':'0','lo_slot':'0','lo_index':'0'}
def base_ready(t):return A(ready(),t,assign(start_patch()),event(foreground=True))
def base_overlap(label,t):return A(opportunity(),t,observable_guard(label),source_arbiter(),assign({'lo_phase':'2'}),event(foreground=True))
def base_case(label,t):return O(base_ready(t),base_overlap(label,t))
def catalogue():
    for n,t in P.catalogue():yield 'base/'+n,base_case(n,t)
    for n in ['skip_admit','skip_foreground','skip_unleased','join',*NAMES]:yield 'lease/'+n,step(n)
def transition():return O(*(t for _,t in catalogue()))
def declarations():
    return P.decls()+'\n'+'\n'.join(f'(declare-const {k} {v})' for k,v in
      {**INPUT,**EVENT,**{suf(k,n):v for k,v in STATE.items() for n in (False,True)}}.items())
def bound():return '(+ (* N T) (* 2 (+ (* 8 N) 20) '+actors()+') 1)'
