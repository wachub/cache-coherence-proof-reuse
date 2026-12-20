"""Independent German control-model benchmark; original restricted source adapter."""
import argparse, hashlib, json, re, time, sys
from collections import deque
from pathlib import Path

BLOB = 'ef760c46592324d5d31e7095159c24fcf4c4ac9a'
FIELDS = ['Cache','Chan1','Chan2','Chan3','InvSet','ShrSet','ExGntd','CurCmd','CurPtr']
C = dict(I=0,S=1,E=2,Empty=0,ReqS=1,ReqE=2,Inv=3,InvAck=4,GntS=5,GntE=6,true=True,false=False)
I,S,E,EMPTY,RS,RE,INV,ACK,GS,GE = 0,1,2,0,1,2,3,4,5,6
def tokens(s): return re.findall(r'[A-Za-z_]\w*|!=|:=|[=|&().\[\]:;]',s)
class Parser:
    def __init__(self,s): self.t=tokens(s);self.p=0
    def peek(self): return self.t[self.p] if self.p<len(self.t) else None
    def pop(self,x=None):
        y=self.peek()
        if y is None or x is not None and y!=x: raise ValueError((x,y,self.t))
        self.p+=1;return y
    def val(self):
        a=self.pop()
        if a in C:return ('const',C[a])
        if a in ('i','j'):return ('idx',a)
        f=FIELDS.index(a)
        if f<6:
            self.pop('[');i=self.pop();assert i in ('i','j');self.pop(']')
            if f<4:self.pop('.');self.pop('State' if f==0 else 'Cmd')
            return ('var',f,i)
        return ('var',f,None)
    def atom(self):
        if self.peek()=='(':
            self.pop();a=self.expr();self.pop(')');return a
        if self.peek()=='forall':
            self.pop();self.pop('j');self.pop(':');self.pop('NODE');self.pop('do')
            a=self.expr();self.pop('end');return ('all',a)
        a=self.val();op=self.pop();assert op in ('=','!=');return (op,a,self.val())
    def conj(self):
        a=self.atom()
        while self.peek()=='&':self.pop();a=('and',a,self.atom())
        return a
    def expr(self):
        a=self.conj()
        while self.peek()=='|':self.pop();a=('or',a,self.conj())
        return a
    def patches(self):
        out=[]
        while self.peek():
            if self.peek()=='for':
                self.pop();self.pop('j');self.pop(':');self.pop('NODE');self.pop('do')
                lhs=self.val();self.pop(':=');rhs=self.val();self.pop(';');self.pop('end');self.pop(';')
                assert lhs==('var',4,'j') and rhs==('var',5,'j')
                out.append(('copy',4,5))
            elif self.peek()=='undefine':
                self.pop();self.pop('CurPtr');self.pop(';');out.append(('set',('var',8,None),('const',-1)))
            else:
                lhs=self.val();self.pop(':=');rhs=self.val();self.pop(';')
                assert lhs[0]=='var';out.append(('set',lhs,rhs))
        return out

def py(a):
    op=a[0]
    if op=='const':return repr(a[1])
    if op=='idx':return a[1]
    if op=='var':return f's[{a[1]}]'+(f'[{a[2]}]' if a[2] else '')
    if op=='all':return f'all({py(a[1])} for j in range(n))'
    return f'({py(a[1])} {"==" if op=="=" else op} {py(a[2])})'
def replace(t,i,v): return t[:i]+(v,)+t[i+1:]
class Rule:
    def __init__(self,name,g,p):
        self.name,self.guard,self.patch=name,g,p
        self.enabled=eval('lambda s,i,n: '+py(g))
        code=['def effect(s,i,n):',' s=list(s)']
        for op,l,r in p:
            if op=='copy':code.append(f' s[{l}]=s[{r}]')
            elif l[2]:code.append(f' s[{l[1]}]=replace(s[{l[1]}],{l[2]},{py(r)})')
            else:code.append(f' s[{l[1]}]={py(r)}')
        code.append(' return tuple(s)')
        env={'replace':replace};exec('\n'.join(code),env);self.effect=env['effect']
def read_model(path):
    raw=Path(path).read_bytes()
    actual=hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
    if actual!=BLOB:raise ValueError('unexpected git blob '+actual)
    src=re.sub(r'--[^\n]*','',raw.decode())
    rules={}
    for name,g,p in re.findall(r'\brule\s+"([^"]+)"\s*(.*?)==>\s*begin\s*(.*?)endrule\s*;',src,re.S):
        parser=Parser(g);a=parser.expr();assert parser.peek() is None
        rules[name]=Rule(name,a,Parser(p).patches())
    assert set(rules)==set(DIRECT+RECEIVE+ARRIVE+ADMIT)
    return rules
DIRECT=['SendInv','RecvInvAck1','RecvInvAck2','SendGntE','SendGntS']
RECEIVE=['RecvGntE','RecvGntS','SendInvAck']
ARRIVE=['SendReqE','SendReqS'];ADMIT=['RecvReqE','RecvReqS'];GRANT={'SendGntE','SendGntS'}
def initial(n):return (( (0,)*n, (0,)*n,(0,)*n,(0,)*n,(False,)*n,(False,)*n,False,0,-1),0,0,0,0)
def successors(x,n,rules,freeze=False):
    s,rr,phase,rp,cp=x
    if phase==0:
        if s[7]==EMPTY:
            choices=[]
            for k in range(n):
                i=(rr+k)%n
                if s[1][i]!=EMPTY:
                    choices=[(ADMIT[0 if s[1][i]==RE else 1],i)];break
        else:
            choices=[(name,i) for i in range(n) for name in DIRECT if rules[name].enabled(s,i,n)]
        if not choices:yield (s,rr,1,rp,cp),'idle',-1
        else:
            for name,i in choices:
                assert rules[name].enabled(s,i,n)
                yield (rules[name].effect(s,i,n),(i+1)%n if name in ADMIT else rr,1,rp,cp),name,i
    elif phase==1:
        nxt=rp if freeze else (rp+1)%n
        for name in RECEIVE:
            if rules[name].enabled(s,rp,n):
                yield (rules[name].effect(s,rp,n),rr,2,nxt,cp),name,rp;break
        else:yield (s,rr,2,nxt,cp),'idle',-1
    else:
        nxt=(cp+1)%n
        yield (s,rr,0,rp,nxt),'idle',-1
        for name in ARRIVE:
            if rules[name].enabled(s,cp,n):yield (rules[name].effect(s,cp,n),rr,0,rp,nxt),name,cp

class Limit(Exception):pass
def oracle(n,rules,cap,seconds,freeze=False):
    t=time.perf_counter();x0=initial(n);seen={x0};todo=deque([x0]);starts=set();edges=0;phase='reachable'
    pending_count=0;pending_edges=0
    def check(size):
        if size>cap:raise Limit('state cap')
        if time.perf_counter()-t>seconds:raise Limit('wall cap')
    try:
        while todo:
            x=todo.popleft()
            for y,name,i in successors(x,n,rules,freeze):
                edges+=1
                if i==0 and name in ARRIVE:starts.add((y,1))
                if y not in seen:seen.add(y);todo.append(y)
            if len(seen)%256<10:check(len(seen))
        reach_time=time.perf_counter()-t;reachable=len(seen);del seen
        phase='pending';ids={x:k for k,x in enumerate(starts)};states=list(ids);adj=[];ends=[];indeg=[0]*len(ids)
        pos=0
        while pos<len(states):
            x,m=states[pos];dest=[];end=False
            for y,name,i in successors(x,n,rules,freeze):
                pending_edges+=1
                if i==0 and name in GRANT and m==2:end=True;continue
                mm=2 if i==0 and name in ADMIT and m==1 else m
                if (y,mm) not in ids:
                    ids[y,mm]=len(states);states.append((y,mm));indeg.append(0)
                k=ids[y,mm];dest.append(k);indeg[k]+=1
            adj.append(dest);ends.append(end);pos+=1;pending_count=len(states)
            if pos%256==0:check(len(states))
        queue=deque(i for i,d in enumerate(indeg) if d==0);longest=[-1]*len(states)
        for x in starts:longest[ids[x]]=0
        count=0;maximum=0;successful=False
        while queue:
            i=queue.popleft();count+=1
            if ends[i]:maximum=max(maximum,longest[i]+1);successful=True
            for j in adj[i]:
                longest[j]=max(longest[j],longest[i]+1);indeg[j]-=1
                if indeg[j]==0:queue.append(j)
        return dict(n=n,freeze=freeze,status='exact' if count==len(states) else 'pending cycle',reachable=reachable,reachable_edges=edges,request_starts=len(starts),pending=len(states),pending_edges=pending_edges,maximum=maximum if count==len(states) else None,successful_response=successful,reach_seconds=reach_time,seconds=time.perf_counter()-t)
    except Limit as exc:
        return dict(n=n,freeze=freeze,status='inconclusive',phase=phase,reason=str(exc),reachable=len(seen) if phase=='reachable' else reachable,pending=pending_count,seconds=time.perf_counter()-t)

def bounds(n):
    return dict(compositional=(n+1)*((2*n+1)*3+2*n*3*n)+3*n,uniform=(n+1)*(4*n+1)*3*n+3*n*n)
def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('source');p.add_argument('--cores',type=int,nargs='+',default=[2,3,4,5]);p.add_argument('--cap',type=int,default=150000);p.add_argument('--seconds',type=float,default=15);p.add_argument('--output',type=Path,required=True);p.add_argument('--mutant',action='store_true');a=p.parse_args()
    rules=read_model(a.source);out=[]
    for n in a.cores:
        r=oracle(n,rules,a.cap,a.seconds);r.update(bounds(n));out.append(r);print(json.dumps(r),flush=True)
    if a.mutant:
        r=oracle(2,rules,a.cap,a.seconds,True);out.append(r);print(json.dumps(r),flush=True)
    a.output.write_text(json.dumps(dict(source_blob=BLOB,cap=a.cap,wall_cap_seconds=a.seconds,results=out),indent=2)+'\n')
if __name__=='__main__':main()
