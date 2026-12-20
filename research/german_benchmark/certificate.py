"""SMT checks of handwritten local certificate template on parsed German rules."""
import argparse,json,time,sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'tools'))
from parameterized_progress import z3_eval,A,O,neg,eq,imp,ite,sel,store,valid
from benchmark import *

TYPES=['(Array Int Int)']*4+['(Array Int Bool)']*2+['Bool','Int','Int']
S=[f's{k}' for k in range(9)]
def allv(v,f):return f'(forall (({v} Int)) {imp(valid(v),f)})'
def anyv(v,f):return f'(exists (({v} Int)) {A(valid(v),f)})'
def num(v):return str(v).lower() if isinstance(v,bool) else str(v) if v>=0 else f'(- {-v})'
def sym(a,s,i='u',j='j'):
    op=a[0]
    if op=='const':return num(a[1])
    if op=='idx':return i if a[1]=='i' else j
    if op=='var':return sel(s[a[1]],i if a[2]=='i' else j) if a[2] else s[a[1]]
    if op=='all':return allv('j',sym(a[1],s,i,'j'))
    l,r=sym(a[1],s,i,j),sym(a[2],s,i,j)
    return {'=':eq,'!=':lambda x,y:neg(eq(x,y)),'and':A,'or':O}[op](l,r)
def update(rule,s):
    z=list(s)
    for op,l,r in rule.patch:
        if op=='copy':z[l]=z[r]
        else:z[l[1]]=store(z[l[1]],'u',sym(r,z)) if l[2] else sym(r,z)
    return z
def act(s):return neg(eq(s[7],'0'))
def req(s):return O(eq(s[7],'2'),A(eq(s[7],'1'),s[6]))
def vals(x,*v):return O(*(eq(x,str(i)) for i in v))
def at(s,k,i):return sel(s[k],i)
def isv(s,k,i,v):return eq(at(s,k,i),str(v))
def inflight(s,i):return O(isv(s,2,i,INV),isv(s,3,i,ACK))
def grant(s,i):return vals(at(s,2,i),GS,GE)
def inv(s):
    i='a';j='b';sh=at(s,5,i);iv=at(s,4,i);inf=inflight(s,i)
    return A(vals(s[7],0,1,2),imp(act(s),valid(s[8])),
        imp(s[6],anyv(i,sh)),imp(s[6],allv(i,allv(j,imp(A(sh,at(s,5,j)),eq(i,j))))),
        allv(i,A(vals(at(s,0,i),0,1,2),vals(at(s,1,i),0,1,2),vals(at(s,2,i),0,3,5,6),vals(at(s,3,i),0,4),
            imp(inf,A(req(s),sh,neg(iv))),
            imp(isv(s,3,i,ACK),isv(s,2,i,EMPTY)),
            imp(grant(s,i),sh),
            imp(req(s),A(imp(iv,sh),imp(sh,O(iv,inf)))))))
def weights(s,i):
    iv=at(s,4,i)
    return (f'(+ {ite(iv,"1","0")} {ite(O(iv,inflight(s,i)),"1","0")})',
            f'(+ {ite(grant(s,i),"1","0")} {ite(O(iv,isv(s,2,i,INV)),"1","0")})')
def enabled(rules,names,s):return anyv('a',O(*(sym(rules[n].guard,s,'a') for n in names)))
def step(rules):
    pre=A('(>= N 1)',valid('u'),valid('k'))
    base=A(pre,inv(S));d=enabled(rules,DIRECT,S);r=enabled(rules,RECEIVE,S)
    z0=[f'((as const {ty}) '+('false' if 'Bool' in ty else '0')+')' if k<6 else ('false' if k==6 else '0' if k==7 else '(- 1)') for k,ty in enumerate(TYPES)]
    yield 'initial',A(pre,neg(inv(z0)))
    yield 'active_enabled',A(base,act(S),neg(O(d,r)))
    for idx,w in enumerate(weights(S,'k')):
        yield 'weight_range_'+str(idx),A(base,O(f'(< {w} 0)',f'(> {w} 2)'))
    for name,ru in rules.items():
        Z=update(ru,S);ctx=A(base,sym(ru.guard,S))
        yield name+'/induction', A(ctx,neg(inv(Z)))
        # Check monitor and life-cycle framing for every parsed source rule.
        cleared = A(eq('u','k'),'true' if name in ADMIT else 'false')
        yield name+'/queued_persists',A(ctx,neg(isv(S,1,'k',EMPTY)),neg(cleared),neg(eq(at(S,1,'k'),at(Z,1,'k'))))
        if name in ADMIT:
            yield name+'/admit_identity',A(ctx,neg(A(neg(act(S)),act(Z),eq(Z[8],'u'),eq(at(Z,1,'u'),'0'))))
            continue
        if name in GRANT:
            yield name+'/grant_identity',A(ctx,neg(A(act(S),eq(S[8],'u'),neg(act(Z)))))
            continue
        yield name+'/active_frame',A(ctx,O(neg(eq(S[7],Z[7])),neg(eq(S[8],Z[8]))))
        both=A(ctx,act(S),act(Z))
        d0,r0=weights(S,'k');d1,r1=weights(Z,'k')
        yield name+'/nonincrease',A(both,O(f'(> {d1} {d0})',f'(> {r1} {r0})'))
        if name in DIRECT+RECEIVE:
            old,new=weights(S,'u'),weights(Z,'u');idx=0 if name in DIRECT else 1
            yield name+'/local_descent',A(both,f'(>= {new[idx]} {old[idx]})')
        if name in RECEIVE+ARRIVE:
            yield name+'/directory_persists',A(both,d,neg(enabled(rules,DIRECT,Z)))
        if name in ARRIVE:
            yield name+'/directory_no_new',A(both,neg(d),enabled(rules,DIRECT,Z))
            # No CPU action can disable any receiver at a specific index.
            yield name+'/receiver_persists',A(both,O(*(sym(rules[a].guard,S,'k') for a in RECEIVE)),neg(O(*(sym(rules[a].guard,Z,'k') for a in RECEIVE))))
    # A still-queued request at c forces a competing RR admission strictly
    # closer to c. The selected u must precede c in cyclic order.
    def dist(rr,c):return ite(f'(>= {c} {rr})',f'(- {c} {rr})',f'(+ (- {c} {rr}) N)')
    next_rr=ite(eq('u','(- N 1)'),'0','(+ u 1)')
    yield 'rr_credit_descent',A(pre,valid('rr'),valid('c'),neg(eq('u','c')),f'(<= {dist("rr","u")} {dist("rr","c")})',f'(>= {dist(next_rr,"c")} {dist("rr","c")})')

def main():
    p=argparse.ArgumentParser();p.add_argument('source');p.add_argument('--output',type=Path,required=True);p.add_argument('--timeout-ms',type=int,default=3000);a=p.parse_args()
    rules=read_model(a.source);out=[];t=time.perf_counter()
    decl='\n'.join([f'(declare-const {s} {ty})' for s,ty in zip(S,TYPES)]+[f'(declare-const {s} Int)' for s in ['N','u','k','c','rr']])
    for name,g in step(rules):
        script=f'(set-option :timeout {a.timeout_ms})\n{decl}\n(assert {g})\n(check-sat)\n'
        t0=time.perf_counter();status,ver=z3_eval(script);out.append(dict(name=name,status=status,seconds=time.perf_counter()-t0));print(name,status,flush=True)
    a.output.write_text(json.dumps(dict(source_blob=BLOB,solver=ver,seconds=time.perf_counter()-t,checks=out),indent=2)+'\n')
if __name__=='__main__':main()
