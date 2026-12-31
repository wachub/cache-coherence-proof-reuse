"""Resolve remaining progress goals by exact source-effect slicing."""
import argparse, concurrent.futures, json
from pathlib import Path
import verify_integrated_progress as G
from verify_integrated_progress import C,X,R,E,S,W,H,M,B,A,O,neg,eq,imp,valid,I
from parameterized_progress import ite
import verify_integrated_induction as V

def goals():
    # Scalar PSO rank range and strict descent of any other publication.
    rank=lambda p,s:f'(+ (* (+ K 1) {p}) (- K {s}))'
    old=rank('pos','probe');nxt=rank('j2','watched')
    scalar=A('(>= Q 1)','(>= K 0)','(<= 0 pos)','(< pos Q)','(<= 0 probe)','(<= probe K)')
    yield 'publication_scalar/source_bounds',A(G.pre(),W.cpuinv('c'),W.live('pos','c'),neg(A('(<= 0 pos)','(< pos Q)',f'(<= 0 {W.f("skip","c")})',f'(<= {W.f("skip","c")} K)'))),'unsat'
    yield 'publication_scalar/range',A(scalar,neg(A(f'(<= 0 {old})',f'(< {old} (* Q (+ K 1)))'))),'unsat'
    # Use idx for old selected store index; j2 and watched represent
    # projected successor position and skip.
    update=A('(<= 0 idx)','(< idx Q)',neg(eq('idx','pos')),
        eq('j2',ite('(< idx pos)','(- pos 1)','pos')),eq('watched',ite(eq('idx','0'),'0','(+ probe 1)')))
    for n,g in [('head',eq('idx','0')),('older',A('(> idx 0)','(< idx pos)')),('younger','(> idx pos)')]:
        yield 'publication_scalar/decrease/'+n,A(scalar,update,g,f'(>= {nxt} {old})'),'unsat'
    # The actual store publication variants entail these source buffer and
    # ticket effects, independently of ROB/frontend changes.
    name='store_publish';base,guard,patch=W.CASES[name]
    effects=A(W.cpu_contract(base),W.local_cpu_guard(base),guard,W.patchrel(patch),I.effects(name))
    for label,(n,v) in G.NORMAL.items():
        if n==name:
            yield 'store_wiring/'+label,A(G.pre(),G.CAT[label],neg(effects)),'unsat'
    a=G.core();b=G.core(n=True)
    pub=f'(< {b["len"]} {a["len"]})';slot=W.f('slot','c');pos='pos'
    p=ite(A(pub,f'(< {slot} {pos})'),f'(- {pos} 1)',pos)
    done=A(pub,eq(slot,pos));tracked=I.tag(pos,'c')
    full=A(W.live(p,'c',True),eq(I.tag(p,'c',True),tracked),
           eq(W.at('addr',p,'c',True),W.at('addr',pos,'c')),eq(W.at('data',p,'c',True),W.at('data',pos,'c')))
    # Only scalar facts from the old buffer invariant are needed for
    # compaction; all are derived because a store-publish necessarily
    # completes a busy op=2, with W.cpuinv ensuring live slot.
    live_slot=W.live(W.f('slot'),'u')
    yield 'store_effect/live_slot',A(G.pre(),W.cpuinv(),effects,neg(live_slot)),'unsat'
    # Completion of the exact selected ticket publishes its authoritative
    # payload to coherent reference memory, not merely removing a slot.
    addr=W.at('addr',W.f('slot'),'u');data=W.at('data',W.f('slot'),'u')
    yield 'store_effect/coherent_publication',A(G.pre(),W.cpuinv(),effects,
       neg(A(eq('x',addr),eq(G.sel(W.w('ref',True),addr),data)))),'unsat'

    for tag,part in [('self',eq('u','c')),('remote',neg(eq('u','c')))]:
        ctx=A(G.pre(),effects,part,W.live(pos,'c'),neg(done),live_slot)
        # Split the compaction proof into live bound and individual fields,
        # then the exact scalar effects needed by the rank lemma.
        for n,post in [('position',W.live(p,'c',True)),('tag',eq(I.tag(p,'c',True),tracked)),
                       ('address',eq(W.at('addr',p,'c',True),W.at('addr',pos,'c'))),
                       ('data',eq(W.at('data',p,'c',True),W.at('data',pos,'c')))]:
            yield 'store_effect/'+tag+'/'+n,A(ctx,neg(post)),'unsat'
        post=A(eq(W.f('skip','c',True),ite(pub,ite(eq(slot,'0'),'0',f'(+ {W.f("skip","c")} 1)'),W.f('skip','c'))),
                imp(pub,W.live(slot,'c')))
        yield 'store_effect/'+tag+'/skip_update',A(ctx,neg(post)),'unsat'


def tally_bridge_goals():
    # Extract the exact propositions checked per actual case, rather than
    # hand-copying their conclusions into the ghost-count bridge.
    label='backend_start_rqR'
    def props(generator,prefix):
        return [G.T.fmt(G.T.parse(g)[-1][1]) for n,g,e in generator if n.startswith(prefix+'/'+label+'/')]
    hprops=props(G.episode_goals(),'episode')
    pprops=props(G.publication_goals(),'publication')[:5]
    assert len(hprops)==18 and len(pprops)==5,(len(hprops),len(pprops))
    a=G.core();b=G.core(n=True);adv=O(neg(eq(a['retired'],b['retired'])),neg(eq(a['traps'],b['traps'])))
    def category(z):
        return ite(z['busy'],ite(eq(z['op'],'2'),'2',ite(z['active'],'4','3')),ite(z['wait'],'1','0'))
    old=category(a);new=category(b);cat=lambda k:eq(old,str(k));catn=lambda k:eq(new,str(k))
    ent=lambda k:A(neg(cat(k)),catn(k));leave=lambda k:A(cat(k),neg(catn(k)))
    tick=A(eq('kind','2'),eq('actor_core','c'))
    sr=G.stage_rank(a);srn=G.stage_rank(b)
    base=A(G.pre(),*(f('c') for f in V.CORE.values()),*(f('c',True) for f in V.CORE.values()))
    common=A(imp(A(a['busy'],b['busy']),eq(old,new)),imp(leave(1),b['busy']),
             imp(ent(1),cat(0)))
    h=A(common,f'(<= {b["len"]} {a["len"]})',f'(<= {srn} {sr})',imp(a['used'],b['used']),neg(leave(3)),
        imp(leave(2),eq(b['len'],f'(- {a["len"]} 1)')),imp(ent(4),A(neg(a['used']),b['used'])),
        imp(A(cat(0),catn(0),tick),f'(< {srn} {sr})'))
    yield 'tally_bridge/head',A(base,*hprops,neg(adv),neg(eq(a['stage'],'4')),neg(h)),'unsat'
    cred=W.f('allow','c');credn=W.f('allow','c',True);spend=A(cred,neg(credn))
    q=A(common,neg(leave(2)),imp(neg(cred),neg(credn)),imp(O(ent(3),ent(4)),spend),imp(A(cat(0),catn(0),tick),spend))
    yield 'tally_bridge/publication',A(base,*hprops,*pprops,f'(> {a["len"]} 0)',f'(>= {b["len"]} {a["len"]})',neg(q)),'unsat'

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--output-dir',type=Path,required=True);ap.add_argument('--jobs',type=int,default=4);ap.add_argument('--timeout-ms',type=int,default=10000);a=ap.parse_args()
    d=a.output_dir;d.mkdir(parents=True,exist_ok=True)
    jobs=[(n,g,e,G.DECL,str(d),a.timeout_ms) for n,g,e in list(goals())+list(tally_bridge_goals())];results=[]
    with concurrent.futures.ProcessPoolExecutor(max_workers=a.jobs) as pool:
        for r in pool.map(V.run_one,jobs):results.append(r);print(r,flush=True)
    (d/'summary.json').write_text(json.dumps(dict(passed=all(r['passed'] for r in results),queries=len(results),results=results),indent=2)+'\n')
    return 0 if all(r['passed'] for r in results) else 1
if __name__=='__main__':raise SystemExit(main())
