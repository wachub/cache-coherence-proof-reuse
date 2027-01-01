"""P2 proof engineering: source-derived effect quotient and stable completion contracts.
This is a proof-only experiment. It does not change C34 or install a new retire action.
"""
import argparse, concurrent.futures, hashlib, json
from pathlib import Path
from collections import defaultdict, Counter
from functools import lru_cache
import overlapping_allocating_requests as P
import parameterized_tbe as Q
import parameterized_tbe_clock as QC
import verify_integrated_induction as V
import verify_integrated_totality as VT
import verify_integrated_memory as MEM
import architectural_memory_reference as REF
import finite_shared_cache_gate as CHECK
from verify_integrated_induction import M,W,R,B,S
from parameterized_progress import A,O,neg,eq,imp,ite,sel,store,valid,NONE

I=P.C.I
FIELDS={'i_tags_n','w_addr_n','w_data_n','w_len_n','w_skip_n'}
HERE=Path(__file__).resolve().parent

def mandatory(t):
    """Only positive mandatory conjuncts: AND union / OR intersection.
    Other syntax (incl. implication, negation, quantifier) is opaque.
    Each returned formula is a logical consequence of the input.
    """
    if isinstance(t,list) and t[0]=='and':
        return set().union(*(mandatory(x) for x in t[1:]))
    if isinstance(t,list) and t[0]=='or' and len(t)>1:
        return set.intersection(*(mandatory(x) for x in t[1:]))
    return {VT.fmt(t)}

def structural_controls():
    # A guard is not an assignment, and a fact on only one OR branch
    # cannot justify proof reuse on its siblings.
    assert mandatory(VT.parse('(or (and (= x_n x) a) (and (= x_n x) b))'))=={'(= x_n x)'}
    assert '(= x_n x)' not in mandatory(VT.parse('(or (= x_n x) (= x_n y))'))
    assert '(= x_n x)' not in mandatory(VT.parse('(=> a (= x_n x))'))
    assert '(= x_n x)' not in mandatory(VT.parse('(not (= x_n x))'))

@lru_cache(maxsize=1)
def effect_classes():
    structural_controls()
    cat=list(P.catalogue())
    assert len(cat)==127 and len(dict(cat))==len(cat) and P.transition()==O(*(t for _,t in cat))
    groups=defaultdict(list); atoms={}
    for name,t in cat:
        at=mandatory(VT.parse(t));atoms[name]=at; found={}
        for q in at:
            a=VT.parse(q)
            if isinstance(a,list) and len(a)==3 and a[0]=='=' and isinstance(a[1],str) and a[1] in FIELDS:
                assert a[1] not in found or found[a[1]]==q,(name,a[1])
                found[a[1]]=q
        assert set(found)==FIELDS,(name,set(found)^FIELDS)
        groups[tuple(sorted(found.values()))].append(name)
    # Identify exact effects by source assignment (not rule label).
    out={}
    for effects,names in groups.items():
        delta=next(a for a in effects if a.startswith('(= w_len_n '))
        shape={eq('w_len_n','w_len'):'frame',
               eq('w_len_n',W.setc('len',f'(+ {W.f("len")} 1)')):'append',
               eq('w_len_n',W.setc('len',f'(- {W.f("len")} 1)')):'remove'}
        assert delta in shape,delta
        kind=shape[delta];assert kind not in out
        common=set.intersection(*(atoms[n] for n in names))
        guard=[]
        if kind=='remove':
            guard=[W.b(),eq(W.op(),'2')]
            assert all(g in common for g in guard),(kind,'missing actual publication guard')
        out[kind]=(effects,guard,names)
    assert set(out)=={'frame','append','remove'}
    assert sum(len(v[2]) for v in out.values())==len(cat)
    return out

def ticket_goals():
    d=P.declarations(); p=A('(>= N 1)','(>= L 1)','(>= Q 1)','(>= K 0)',valid('u'),valid('c'))
    pos='pos'; obs='lo_obs_pos'; c='c'; slot=W.f('slot')
    k=I.tag(pos,c); old_live=W.live(pos,c)
    for kind,(effects,guards,names) in effect_classes().items():
        post=A(*effects,*guards)
        # All proof contexts are weaker than the actual grouped relation:
        # identity fields only, plus actual busy/op guard on publication.
        common=A(p,W.cpuinv('u'),W.cpuinv(c),post)
        removed=A(eq('u',c),eq(pos,slot)) if kind=='remove' else 'false'
        moved=A(eq('u',c),f'(< {slot} {pos})') if kind=='remove' else 'false'
        new=ite(moved,f'(- {pos} 1)',pos)
        identity=A(W.live(new,c,True),eq(I.tag(new,c,True),k),
                   eq(W.at('addr',new,c,True),W.at('addr',pos,c)),
                   eq(W.at('data',new,c,True),W.at('data',pos,c)))
        survive=A(common,old_live,neg(removed))
        rank=lambda j,n=False:f'(+ (* (+ K 1) {j}) (- K {W.f("skip",c,n)}))'
        def q(n,g,e='unsat'):return f'ticket/{kind}/{n}',d,g,e
        yield q('identity',A(survive,neg(identity)))
        yield q('first_same_line',A(survive,W.first(pos,c),neg(W.first(new,c,True))))
        yield q('head_stays_head',A(survive,eq(pos,'0'),neg(eq(new,'0'))))
        relation=ite(eq('u',c),f'(< {rank(new,True)} {rank(pos)})',eq(rank(new,True),rank(pos))) if kind=='remove' else eq(rank(new,True),rank(pos))
        yield q('rank',A(survive,neg(relation)))
        if kind=='remove':
            # Any live post slot has an exact other old preimage. This
            # eliminates the need to quantify over all prior interleavings.
            preimage=ite(f'(>= {obs} {slot})',f'(+ {obs} 1)',obs)
            ctx=A(common,eq('u',c),W.live(obs,c,True))
            yield q('inverse_compaction',A(ctx,neg(A(W.live(preimage,c),neg(eq(preimage,slot)),
                eq(I.tag(obs,c,True),I.tag(preimage,c))))))
            # The strictly increasing ticket invariant makes the removed
            # ticket distinct from every surviving preimage.
            yield q('removed_identity_absent',A(ctx,I.inv(c),eq(I.tag(obs,c,True),I.tag(slot,c))))
            yield q('publication_eligible',A(common,neg(W.selectable(slot))))
        elif kind=='append':
            yield q('new_tail',A(common,neg(A(W.live(W.f('len'),'u',True),
                eq(I.tag(W.f('len'),'u',True),I.v('ticket')),eq(W.at('addr',W.f('len'),'u',True),'input_addr'),
                eq(W.at('data',W.f('len'),'u',True),'input_data')))))
    # Position-based correspondence fails even with ordered unique tickets.
    # Exact group assignments, not a fabricated counterexample to its model.
    effects,guards,_=effect_classes()['remove'];ctx=A(p,eq('N','1'),eq('u','0'),eq('c','0'),
      eq('Q','2'),eq('K','0'),eq('L','2'),neg('pso'),W.cpuinv('u'),I.inv(),*effects,*guards,
      eq(W.f('len'),'2'),eq(slot,'0'),eq('pos','1'),eq(I.tag('0'),'5'),eq(I.tag('1'),'6'))
    yield 'control/position_is_not_identity',d,A(ctx,neg(eq(I.tag('0','u',True),I.tag('0')))),'sat'
    # PSO bypass credit can be exhausted by another publication while a
    # younger prepared ticket is still live and first at its own address.
    # Therefore eligibility must be checked at consumption, not cached.
    pso=A(p,eq('N','1'),eq('u','0'),eq('c','0'),eq('Q','3'),eq('K','1'),eq('L','3'),
        'pso',W.cpuinv(),I.inv(),*effects,*guards,eq(W.f('len'),'3'),eq(W.f('skip'),'0'),
        eq(slot,'1'),*(eq(W.at('addr',str(i)),str(i)) for i in range(3)),
        W.selectable('2'),W.first('1','u',True),neg(W.selectable('1','u',True)))
    yield 'control/pso_eligibility_can_expire',d,pso,'sat'

def receipt_goals():
    d=P.declarations()+'\n'+'\n'.join(f'(declare-const cr_{k} {t})' for k,t in
        [('valid','Bool'),('id','Int'),('address','Int'),('version','Int'),('value','Int')])
    p=A('(>= N 1)','(>= L 1)','(>= G 1)','(>= P 1)',valid('u'),valid('c'),M.line('ell'),M.line('x'))
    # Obtain the version from the actual C34 allocating read's local
    # controller, not from reference memory. The lease history bridge is
    # an explicit premise (C34 snapshot/line-frame/latest-frame).
    version=sel(P.project('x')['val'],'u'); latest=P.project('x')['latest']
    complete=A(p,'(>= T 1)',P.step('complete_read'),P.line_inv('x'),P.pool('u'),P.permission_only('s','u'),
        eq(latest,W.latest('x')),W.meminv('x'))
    yield 'receipt/actual_allocating_read_version',d,A(complete,neg(A(eq(version,latest),eq(W.value('x',version),sel('w_ref','x'))))),'unsat'
    yield 'receipt/actual_slot_identity',d,A(complete,neg(A('lo_done',eq('lo_event_id',P.origin('id')),
        eq('lo_event_epoch',P.tb('epoch','s','u')),eq('lo_event_line','x'),eq('lo_event_slot','s')))),'unsat'
    # Physical local validator: a current coherent private cache hit
    # certifies the version equality, without reading the abstract latest
    # oracle from the core. Use leased overlay or unleased old data as
    # appropriate. Receipt payload integrity remains a separate invariant.
    a='cr_address'; mode=P.mode(a,'u')
    physical=A(M.line(a),eq(P.actual_tag(a,'u'),a),O(B.is_(mode,1,2,3),A('moesi',eq(mode,'4'))),
       eq('cr_version',ite(P.lease(a),sel(P.project(a)['val'],'u'),sel(sel('g_val',a),'u'))))
    old_space=A(neg(P.lease(a)),P.F.project(V.LINE['coherence'](a)))
    new_space=A(P.lease(a),P.line_inv(a),eq(P.project(a)['latest'],W.latest(a)))
    for label,local in [('unleased',old_space),('leased',new_space)]:
        yield 'receipt/physical_validation/'+label,d,A(p,physical,local,neg(eq('cr_version',W.latest(a)))),'unsat'
    # PROPOSED interface: an immutable receipt carries id/address/version/
    # value, and is consumed only against the current architectural head.
    # This does not modify C34; it proves the independent reference cases
    # for the prospective shortcut's architectural projection.
    match=A('cr_valid',R.live('0'),eq('cr_id',R.at('id','0')),eq('cr_address',S.addr()),
         eq('cr_version',W.latest('cr_address')),eq('cr_value',W.value('cr_address','cr_version')))
    guard=A(S.legal(),eq(S.op(),'1'),S.stage(0),neg(W.b()),neg(P.C.c('wait')),W.input_ok(),W.no_match(S.addr()),match)
    # Construct actual mini-ISA retirement fields using its existing ret/wr
    # helpers, plus the projected architecture frames. No reference oracle
    # appears in the candidate result or state update.
    action=S.patches(dict(S.ret(),regs=S.wr('cr_value')))
    frames=A(*(eq(k+'_n',k) for k in ('w_ref','w_len','w_addr','w_data')))
    ctx=A(p,guard,W.meminv('cr_address'),action,frames)
    goals,events=REF.step('load_memory')
    for name,g in goals.items():
        # The independent reference uses an arbitrary live post-buffer slot.
        # ref_pos is not declared by the C34 source.
        yield 'receipt/reference/'+name,d+'\n(declare-const ref_pos Int)',A(ctx,neg(MEM.adapt(g))),'unsat'
    yield 'receipt/reference/event',d,A(ctx,neg(A(eq('cr_address',MEM.adapt(events['address'])),eq('cr_value',MEM.adapt(events['result']))))),'unsat'
    # A prospective consumption macro uses the existing actual ROB advance,
    # optional-issue credit spend, and CPU actor clock. Prove the old core
    # interfaces as separate obligations, not as a new installed transition.
    # Restrict physical direct consumption to an unleased local hit for
    # this candidate. Active speculative source command is excluded.
    changes=set(S.SF)|set(W.WF)|set(R.RF)|set(V.X.XF)|set(W.CT)
    macro=A(action, R.patchrel(R.advance()),W.patchrel({'w_allow':W.spend(),'w_result':W.setc('result','cr_value')}),
      V.X.patchrel({'used':'false'}),W.schedule(('2','0','u','0')),P.frames((set(P.BASE)|set(P.STATE))-changes))
    mpre=A(p,guard,physical,old_space,W.meminv(a),neg(V.X.sp('active')),
      *(f('u') for f in V.CORE.values()),*(f('c') for f in V.CORE.values()))
    for key,f in V.CORE.items():
        yield 'receipt/proposed_macro/core/'+key,d,A(mpre,macro,neg(f('c',True))),'unsat'
    yield 'receipt/proposed_macro/retirement',d,A(mpre,macro,neg(A(eq(S.s('retired',n=True),f'(+ {S.s("retired")} 1)'),
        eq(S.s('traps',n=True),S.s('traps')),eq(W.f('len',n=True),W.f('len'))))),'unsat'
    yield 'receipt/proposed_macro/nonempty_spends_credit',d,A(mpre,macro,f'(> {W.f("len")} 0)',
        neg(A(W.f('allow'),neg(W.f('allow',n=True))))),'unsat'
    yield 'receipt/proposed_macro/clock',d,A(mpre,macro,V.clock_inv(),neg(V.clock_inv(True))),'unsat'
    # A stale version with the same numerical address and dynamic ID is not
    # enough: the old payload may differ from current reference memory.
    small=A(p,eq('N','1'),eq('L','1'),eq('P','1'),eq('G','1'),eq('u','0'),eq('c','0'),eq('cr_address','0'),
        eq(S.pc(),'0'),eq(S.op(),'1'),eq(S.addr(),'0'),eq(R.r('len'),'1'),eq(R.at('id','0'),'7'),eq('cr_id','7'),
        neg(S.stage(4)),W.no_match('0'),eq(W.f('len'),'0'),'cr_valid',eq('cr_version','0'),eq(W.latest('0'),'1'),
        eq('cr_value','0'),eq(W.value('0','0'),'0'),eq(W.value('0','1'),'1'),W.meminv('0'))
    yield 'control/stale_receipt_value',d,A(small,neg(eq('cr_value',sel('w_ref','0')))),'sat'

def online_goals():
    # Independent TBE backend, NOT integrated C34. Inspect actual round-
    # scheduled catalogue, including ongoing credits rather than a batch.
    d=QC.declarations();p=Q.pre()
    ctx=A(p,Q.pool_inv('c'),Q.pool_inv('u'),Q.at(B.invariant(),'ell'),Q.at(B.invariant(),'x'))
    state=Q.tb('state','j','c');addr=Q.tb('line','j','c')
    picked=A(eq('kind','2'),eq('actor_core','c'),eq('actor_line',addr))
    for n in Q.NAMES:
        t=QC.scheduled(n)
        # A credited request cannot be overtaken by another credit or an
        # idle/other CPU action on its matching line/core actor.
        target=A(eq(Q.tb('state','j','c',True),'2'),eq(Q.tb('epoch','j','c',True),Q.tb('epoch','j','c')),
                 eq(Q.tb('line','j','c',True),addr),eq(Q.tb('op','j','c',True),Q.tb('op','j','c')))
        yield 'online/'+n+'/credited_actor_mandatory_issue',d,A(ctx,t,eq(state,'1'),eq(addr,'ell'),picked,neg(target if n=='issue' else 'false')),'unsat'
        own_release=A(eq('c','u'),eq('j','s')) if n.startswith('complete_') else 'false'
        survives=A(neg(eq(Q.tb('state','j','c',True),'0')),eq(Q.tb('epoch','j','c',True),Q.tb('epoch','j','c')),
                   eq(Q.tb('line','j','c',True),addr),eq(Q.tb('op','j','c',True),Q.tb('op','j','c')))
        yield 'online/'+n+'/occupied_identity_persists',d,A(ctx,t,neg(eq(state,'0')),neg(own_release),neg(survives)),'unsat'
        if n.startswith('complete_'):
            yield 'online/'+n+'/exact_release',d,A(ctx,t,own_release,neg(A(eq(Q.tb('state','j','c',True),'0'),eq(Q.rev('x','c',True),NONE)))),'unsat'
    credit=QC.scheduled('credit')
    yield 'online/credit_frames_all_line_state',d,A(p,credit,neg(A(*(eq(k+'_n',k) for k in Q.LF)))),'unsat'
    yield 'online/credit_cannot_steal_occupied_actor',d,A(ctx,credit,neg(eq(state,'0')),eq(addr,'ell'),picked),'unsat'
    yield 'online/credit_preserves_occupied_identity',d,A(ctx,credit,neg(eq(state,'0')),
       neg(A(eq(Q.tb('state','j','c',True),state),eq(Q.tb('line','j','c',True),addr),
             eq(Q.tb('epoch','j','c',True),Q.tb('epoch','j','c')),eq(Q.tb('op','j','c',True),Q.tb('op','j','c'))))),'unsat'

def goals():
    yield from ticket_goals()
    yield from receipt_goals()
    yield from online_goals()

def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
C34_SHA='a5e2b8e4a4e5105a24df425530126701003f9dba1ad7fa1acf6122d6339e044b'
def binding(evidence):
    CHECK.binding(evidence)
    path=evidence/'overlapping-allocating-requests/overlapping-allocating-requests-coverage.json'
    assert sha(path)==C34_SHA,('changed C34 evidence',path)
    data=json.loads(path.read_text())
    assert data['passed'] and data['total_queries']==3075 and not data['uncovered_local_queries']
    for k,h in data['source_sha256'].items():
        assert sha(HERE/k.removeprefix('tools/'))==h,('changed C34-bound source',k)
    assert data['catalogue']==list(dict(P.catalogue()))
    return data['source_sha256']

def gate(root,evidence):
    sources=binding(evidence)
    s=json.loads((root/'summary.json').read_text())
    rs=CHECK.check_records(root,s,goals())
    groups={k:v[2] for k,v in effect_classes().items()}
    assert s['effect_classes']==groups and s['checks']==len(rs)==99
    counts={k:len(v) for k,v in groups.items()}
    out={'passed':True,'scope':'proof-only P2 effect quotient, physical receipt validation, proposed local retirement interface and independent online TBE credit lemmas; not C35 integration',
         'preceding_c34_sha256':C34_SHA,'catalogue_cases':sum(counts.values()),'effect_classes':groups,
         'generic_ticket_obligations_before_grouping':4*sum(counts.values()),
         'generic_ticket_obligations_after_grouping':4*len(groups),
         'checks':len(rs),'status_counts':dict(Counter(r['status'] for r in rs)),
         'status_by_family':{k:dict(Counter(r['status'] for r in rs if r['name'].split('/')[0]==k)) for k in ('ticket','receipt','online','control')},
         'query_index_sha256':hashlib.sha256(''.join(f'{r["name"]}\t{r["status"]}\t{r["expected"]}\t{r["sha256"]}\n' for r in rs).encode()).hexdigest(),
         'source_sha256':{**sources,**{'tools/'+n:sha(HERE/n) for n in ('architectural_memory_reference.py','finite_shared_cache_gate.py',Path(__file__).name)}},
         'solver':rs[0]['solver']}
    (root/'p2-completion-contract-coverage.json').write_text(json.dumps(out,indent=2)+'\n')
    ref=evidence/'p2-completion-contract/p2-completion-contract-coverage.json'
    if ref.exists():assert out==json.loads(ref.read_text()),'recorded evidence changed'
    print({k:out[k] for k in ('passed','checks','status_counts','status_by_family','generic_ticket_obligations_before_grouping','generic_ticket_obligations_after_grouping')},flush=True)
    return out
def run(out,jobs,timeout):
    out=Path(out);out.mkdir(parents=True,exist_ok=True)
    tasks=[(n,g,e,d,str(out),timeout) for n,d,g,e in goals()]
    print('checks',len(tasks),flush=True)
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:rows=list(pool.map(V.run_one,tasks))
    for row in rows:
        if not row['passed']:print('FAILED',row['name'],row['status'],flush=True)
    groups={k:v[2] for k,v in effect_classes().items()}
    summary={'passed':all(r['passed'] for r in rows),'checks':len(rows),'results':rows,'effect_classes':groups}
    (out/'summary.json').write_text(json.dumps(summary,indent=2)+'\n')
    print({'passed':summary['passed'],'checks':len(rows),'classes':{k:len(v) for k,v in groups.items()},
           'status':dict(Counter(r['status'] for r in rows))},flush=True)
    return summary
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--output-dir',type=Path,required=True)
    ap.add_argument('--jobs',type=int,default=6);ap.add_argument('--timeout-ms',type=int,default=10000)
    ap.add_argument('--evidence-dir',type=Path,default=HERE.parent/'proofs/evidence')
    ap.add_argument('--check-existing',action='store_true');a=ap.parse_args()
    binding(a.evidence_dir)
    if not a.check_existing and not run(a.output_dir,a.jobs,a.timeout_ms)['passed']:raise SystemExit(1)
    gate(a.output_dir,a.evidence_dir)
