"""Symbolic-N control abstraction; not full backend/data refinement."""
import argparse, ctypes, json
from pathlib import Path

def A(*x): return '(and '+' '.join(x)+')' if x else 'true'
def O(*x): return '(or '+' '.join(x)+')' if x else 'false'
def neg(x): return f'(not {x})'
def eq(x,y): return f'(= {x} {y})'
def imp(x,y): return f'(=> {x} {y})'
def ite(x,y,z): return f'(ite {x} {y} {z})'
def sel(x,i): return f'(select {x} {i})'
def store(x,i,v): return f'(store {x} {i} {v})'
def valid(i): return A(f'(<= 0 {i})',f'(< {i} N)')
def all_i(x): return f'(forall ((i Int)) {imp(valid("i"),x)})'
def any_on(x): return f'(exists ((i Int)) {A(valid("i"),sel(x,"i"))})'
def empty(x): return neg(any_on(x))
def dist(t,c): return ite(f'(>= {c} {t})',f'(- {c} {t})',f'(+ (- {c} {t}) N)')
NONE='(- 1)'; ZERO='((as const (Array Int Bool)) false)'
FIELDS={'busy':'(Array Int Bool)','q':'(Array Int Bool)','iv':'(Array Int Bool)','ak':'(Array Int Bool)','rec':'Int','wb':'Int','tx':'Int','rr':'Int','ph':'Int'}
S={k:k for k in FIELDS}; SN={k:k+'_n' for k in FIELDS}
def pending(s,c): return O(sel(s['q'],c),A(eq(s['tx'],c),O(eq(s['ph'],'1'),eq(s['ph'],'2'))))
def inv(s):
    q,iv,ak,rec,wb,tx,rr,ph=(s[k] for k in ('q','iv','ak','rec','wb','tx','rr','ph'))
    return A(valid(rr),f'(<= 0 {ph})',f'(<= {ph} 4)',imp(eq(ph,'0'),eq(tx,NONE)),imp(neg(eq(ph,'0')),valid(tx)),O(eq(rec,NONE),valid(rec)),O(eq(wb,NONE),valid(wb)),O(eq(rec,NONE),eq(wb,NONE)),imp(neg(eq(ph,'1')),A(empty(iv),empty(ak),eq(rec,NONE),eq(wb,NONE))),all_i(A(imp(O(pending(s,'i'),A(eq(ph,'3'),eq(tx,'i'))),sel(s['busy'],'i')),neg(A(sel(iv,'i'),sel(ak,'i'))),imp(O(eq(rec,'i'),eq(wb,'i')),A(neg(sel(iv,'i')),neg(sel(ak,'i')))),imp(A(eq(tx,'i'),O(eq(ph,'1'),eq(ph,'2'),eq(ph,'3'))),neg(sel(q,'i'))))))
def stage(s):
    ph=s['ph']; inflight=O(any_on(s['iv']),neg(eq(s['rec'],NONE))); ack=any_on(s['ak']); wb=neg(eq(s['wb'],NONE))
    return ite(eq(ph,'0'),'0',ite(eq(ph,'1'),ite(inflight,'7',ite(A(ack,wb),'6',ite(O(ack,wb),'5','4'))),ite(eq(ph,'2'),'3',ite(eq(ph,'3'),'2','1'))))
def rank(s,c):
    credit=f'(* 8 (+ {dist(s["rr"],c)} 1))'
    return f'(+ {ite(sel(s["q"],c),credit,"0")} {stage(s)})'
def need(s,kind,i):
    st=stage(s)
    return O(A(eq(kind,'0'),O(*(eq(st,str(j)) for j in (0,1,4,5,6)))),A(eq(kind,'1'),O(A(eq(st,'7'),O(sel(s['iv'],i),eq(s['rec'],i))),A(eq(st,'3'),eq(s['tx'],i)))),A(eq(kind,'2'),eq(st,'2'),eq(s['tx'],i)))
def rules(s):
    q,iv,ak,rec,wb,tx,rr,ph=(s[k] for k in ('q','iv','ak','rec','wb','tx','rr','ph')); rev=eq(ph,'1'); ready=any_on(ak)
    selected=A(sel(q,'u'),all_i(imp(sel(q,'i'),f'(<= {dist(rr,"u")} {dist(rr,"i")})')))
    yield 'start','0',A(eq(ph,'0'),selected),{'ph':'1','tx':'u','rr':ite(eq('u','(- N 1)'),'0','(+ u 1)'),'q':store(q,'u','false'),'iv':'victims','rec':'victim_owner'}
    yield 'bulk_ack','0',A(rev,ready),{'ak':ZERO}
    yield 'response','0',A(rev,neg(ready),neg(eq(wb,NONE))),{'wb':NONE}
    yield 'grant','0',A(rev,empty(iv),empty(ak),eq(rec,NONE),eq(wb,NONE)),{'ph':'2'}
    yield 'release','0',eq(ph,'4'),{'ph':'0','tx':NONE}
    yield 'dir_idle','0',O(A(eq(ph,'0'),empty(q)),eq(ph,'2'),eq(ph,'3'),A(rev,neg(ready),eq(wb,NONE),O(any_on(iv),neg(eq(rec,NONE))))),{}
    yield 'deliver_inv','1',A(rev,sel(iv,'u')),{'iv':store(iv,'u','false'),'ak':store(ak,'u','true')}
    yield 'deliver_recall','1',A(rev,eq(rec,'u')),{'rec':NONE,'wb':'u'}
    yield 'deliver_grant','1',A(eq(ph,'2'),eq(tx,'u')),{'ph':'3'}
    yield 'net_idle','1',neg(O(A(rev,O(sel(iv,'u'),eq(rec,'u'))),A(eq(ph,'2'),eq(tx,'u')))),{}
    yield 'held_complete','2',A(eq(ph,'3'),eq(tx,'u')),{'ph':'4','busy':store(s['busy'],'u','false')}
    yield 'ask','2',A(sel(s['busy'],'u'),neg(pending(s,'u')),neg(A(eq(ph,'3'),eq(tx,'u')))),{'q':store(q,'u','true')}
    yield 'hit_complete','2',A(sel(s['busy'],'u'),neg(pending(s,'u')),neg(A(eq(ph,'3'),eq(tx,'u')))),{'busy':store(s['busy'],'u','false')}
    yield 'issue','2',neg(sel(s['busy'],'u')),{'busy':store(s['busy'],'u','true')}
    yield 'cpu_other_or_idle','2',A(neg(A(eq(ph,'3'),eq(tx,'u'))),O(neg(sel(s['busy'],'u')),pending(s,'u'))),{}
    yield 'other_line','3','true',{}
def declarations():
    out=['(declare-const N Int)','(declare-const c Int)','(declare-const u Int)','(declare-const j Int)','(declare-const actor Int)','(declare-const victims (Array Int Bool))','(declare-const victim_owner Int)']
    out += [f'(declare-const {s[k]} {typ})' for s in (S,SN) for k,typ in FIELDS.items()]
    return '\n'.join(out)
def goals():
    pre=A('(>= N 1)',valid('c'),valid('u'),valid('j'),'(<= 0 actor)','(<= actor 2)')
    victim=A(O(eq('victim_owner',NONE),valid('victim_owner')),imp(valid('victim_owner'),neg(sel('victims','victim_owner'))))
    I=inv(S); IN=inv(SN); p=pending(S,'c'); pn=pending(SN,'c'); r=rank(S,'c'); rn=rank(SN,'c'); needed=need(S,'actor','j'); nn=need(SN,'actor','j')
    init=A(eq('busy',ZERO),eq('q',ZERO),eq('iv',ZERO),eq('ak',ZERO),eq('rec',NONE),eq('wb',NONE),eq('tx',NONE),eq('ph','0'),eq('rr','0'))
    out={'initial':(A(pre,init,neg(I)),'unsat'),'rank_range':(A(pre,I,p,neg(A(f'(<= 0 {r})',f'(<= {r} (+ (* 8 N) 7))'))),'unsat'),'some_actor_needed':(A(pre,I,p,neg(O(need(S,'0','0'),f'(exists ((k Int)) {A(valid("k"),O(need(S,"1","k"),need(S,"2","k")))})'))),'unsat'),'initial_satisfiable':(A(pre,init,I),'sat')}
    for name,kind,guard,patch in rules(S):
        T=A(guard,*(eq(SN[k],patch.get(k,k)) for k in FIELDS)); ctx=A(pre,victim,I,T); both=A(ctx,p,pn); same=A(both,eq(r,rn)); selected=A(eq('actor',kind),O(eq(kind,'0'),eq('j','u')))
        grant=A(eq('c','u'),'true' if name=='deliver_grant' else 'false'); held=A(eq('ph','3'),eq('tx','c')); hn=A(eq('ph_n','3'),eq('tx_n','c'))
        busy=sel(S['busy'],'c'); bn=sel(SN['busy'],'c'); completed=A(eq('c','u'),'true' if name in ('held_complete','hit_complete') else 'false'); ask=A(eq('c','u'),'true' if name=='ask' else 'false'); tick=A(eq(kind,'2'),eq('u','c'))
        for k,v in {'busy_persists':A(ctx,busy,neg(completed),neg(bn)),'completion_clears_busy':A(ctx,completed,bn),'held_cpu_completes':A(ctx,held,tick,neg(completed)),'busy_nonpending_cpu_progress':A(ctx,busy,neg(p),tick,neg(O(completed,ask))),'ask_creates_pending':A(ctx,ask,neg(pn)),'induction':A(ctx,neg(IN)),'rank_nonincrease':A(both,f'(> {rn} {r})'),'no_new_need':A(same,neg(needed),nn),'selected_discharge':A(same,selected,needed,nn),'pending_departure':A(ctx,p,neg(pn),neg(grant)),'hold_persists':A(ctx,held,neg(hn),neg(A(eq('c','u'),'true' if name=='held_complete' else 'false'))),'grant_protects':A(ctx,p,grant,neg(hn))}.items(): out[name+'/'+k]=(v,'unsat')
    return out

def z3_eval(script):
    lib=ctypes.CDLL('libz3.so.4');lib.Z3_get_full_version.restype=ctypes.c_char_p;lib.Z3_mk_config.restype=ctypes.c_void_p;lib.Z3_mk_context.argtypes=[ctypes.c_void_p];lib.Z3_mk_context.restype=ctypes.c_void_p;lib.Z3_eval_smtlib2_string.argtypes=[ctypes.c_void_p,ctypes.c_char_p];lib.Z3_eval_smtlib2_string.restype=ctypes.c_char_p;lib.Z3_del_context.argtypes=[ctypes.c_void_p];lib.Z3_del_config.argtypes=[ctypes.c_void_p]
    cfg=lib.Z3_mk_config();ctx=lib.Z3_mk_context(cfg)
    try: return lib.Z3_eval_smtlib2_string(ctx,script.encode()).decode().strip(),lib.Z3_get_full_version().decode()
    finally: lib.Z3_del_context(ctx);lib.Z3_del_config(cfg)
def run(output,timeout=10000):
    output=Path(output);output.mkdir(parents=True,exist_ok=True);results=[]
    for name,(goal,expected) in goals().items():
        script=f'(set-option :timeout {timeout})\n'+declarations()+f'\n(assert {goal})\n(check-sat)\n'; path=output/(name+'.smt2');path.parent.mkdir(parents=True,exist_ok=True);path.write_text(script);status,version=z3_eval(script);path.with_suffix('.stdout').write_text(status+'\n');results.append(dict(name=name,status=status,expected=expected,passed=status==expected))
        if status!=expected: print(name,status,expected,flush=True)
    report=dict(passed=all(r['passed'] for r in results),solver=version,scope='Symbolic N control abstraction, not full backend refinement',checks=results);(output/'summary.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(dict(passed=report['passed'],checks=len(results),solver=version)));return report
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--output-dir',type=Path,required=True);p.add_argument('--timeout-ms',type=int,default=10000);args=p.parse_args();raise SystemExit(0 if run(args.output_dir,args.timeout_ms)['passed'] else 1)
