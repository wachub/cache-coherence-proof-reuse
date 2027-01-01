"""Construct a small initialized execution of the actual combined controller.

A bounded concrete evaluator chooses the C27 successor witnesses (not a
proof engine). Every chosen actual transition is then checked with Z3 over
the full SMT arrays/quantifiers, with exact carried state and input values.
Only those UNSAT witness checks justify the recorded execution.
"""
import argparse,concurrent.futures,json,hashlib
from pathlib import Path
from dataclasses import dataclass
import finite_shared_cache as F
import verify_integrated_totality as T
import verify_integrated_induction as V
from verify_integrated_induction import C,M,W,R,S,X
from parameterized_progress import A,eq,neg

# Concrete finite control, not a cutoff used in the symbolic proof.
N,L,D,P=1,5,2,8
CAPS=[2,4]
PROGRAM=[0,1,0,2,0,4,0]
U=range(-2, max(N,L,D,P,8)+2)
OUTSIDE=1001

@dataclass
class Arr:
    typ:object
    default:object
    entries:dict
    def at(self,i):return self.entries.get(i,self.default)
    def put(self,i,v):
        d=dict(self.entries)
        if v==self.default:d.pop(i,None)
        else:d[i]=v
        return Arr(self.typ,self.default,d)
    def __eq__(self,other):
        return isinstance(other,Arr) and self.default==other.default and all(self.at(k)==other.at(k) for k in set(self.entries)|set(other.entries))
    def smt(self):
        r=M.const(T.fmt(self.typ),smt(self.default))
        for i,v in sorted(self.entries.items()):r=f'(store {r} {smt(i)} {smt(v)})'
        return r
def smt(v):
    if isinstance(v,Arr):return v.smt()
    if isinstance(v,bool):return str(v).lower()
    if isinstance(v,int):return str(v) if v>=0 else f'(- {-v})'
    raise TypeError(v)
def arrtype(v):return v.typ if isinstance(v,Arr) else 'Bool' if isinstance(v,bool) else 'Int'
def ev(t,env):
    if not isinstance(t,list):
        if t in env:return env[t]
        if t=='true':return True
        if t=='false':return False
        try:return int(t)
        except ValueError:raise KeyError(t)
    op=t[0]
    if isinstance(op,list):return Arr(op[2],ev(t[1],env),{})
    if op=='and':return all(ev(a,env) for a in t[1:])
    if op=='or':return any(ev(a,env) for a in t[1:])
    if op=='not':return not ev(t[1],env)
    if op=='=>':return not ev(t[1],env) or ev(t[2],env)
    if op=='ite':return ev(t[2] if ev(t[1],env) else t[3],env)
    if op in ('forall','exists','lambda'):
        assert len(t[1])==1 and t[1][0][1]=='Int'
        k=t[1][0][0];body=t[2]
        def f(i):return ev(body,{**env,k:i})
        if op=='forall':return all(f(i) for i in U)
        if op=='exists':return any(f(i) for i in U)
        default=f(OUTSIDE);a=Arr(['Array','Int',arrtype(default)],default,{})
        for i in U:a=a.put(i,f(i))
        return a
    args=[ev(a,env) for a in t[1:]]
    if op=='select':return args[0].at(args[1])
    if op=='store':return args[0].put(args[1],args[2])
    if op=='+':return sum(args)
    if op=='-':return -args[0] if len(args)==1 else args[0]-args[1]
    if op=='mod':return args[0]%args[1]
    if op=='=':return args[0]==args[1]
    if op=='<':return args[0]<args[1]
    if op=='<=':return args[0]<=args[1]
    if op=='>':return args[0]>args[1]
    if op=='>=':return args[0]>=args[1]
    raise ValueError(op)
def value(s,env):return ev(T.parse(s),env)
def init_env():
    cfg={'N':N,'L':L,'D':D,'C':1,'Q':1,'R':1,'G':2,'P':P,'K':0,
        'moesi':True,'pso':False,'l1_wt':False,'ev_valid':False,'ev_core':0,
        'predict_taken':False,'rob_predict_taken':False}
    AI=F.AI; AA=F.AA
    cfg['wt']=value(M.const('(Array Int Bool)','true'),{})
    cfg[F.CAP]=value('(store '+M.const(AI,'4')+' 0 2)',{})
    cfg['trap_vector']=value(M.const(AI,'0'),{})
    for k,vs in [('opcode',[1]*len(PROGRAM)+[8]),('ra',[0]*P),('rb',[0]*P),('rc',[0]*P),('rd',[1]*P),('imm',PROGRAM+[0])]:
        a=value(M.const(AI,'0'),{})
        for i,v in enumerate(vs):a=a.put(i,v)
        cfg['prog_'+k]=Arr(T.parse(AA),a,{})
    for formula in (C.full_initial(),F.initial_cache()):
        for atom in T.flat(T.parse(formula)):
            assert atom[0]=='=' and isinstance(atom[1],str)
            cfg[atom[1]]=ev(atom[2],cfg)
    return cfg
def actor_kind(label):
    if label=='flush':return '3'
    if label in T.NORMAL:return W.actor_for(W.CASES[T.NORMAL[label][0]][0])[0]
    return '2'
def prep_inputs(label,state,actor):
    k,x,u,h=actor
    e={**state,'kind':int(k),'actor_line':x,'actor_core':u,'actor_h':h,'u':0,'h':h,'x':x}
    m=T.mapping(label)
    if k!='2':m.update(x=str(x))
    else:
        if label=='load_issue':
            m.update(x=C.I.v('addr'),newop='1')
            if value(C.c('wait'),e):m.update(x=C.c('want'),idx=C.c('idx'))
        elif label=='start_wait_load_issue':m.update(want_line=C.I.v('addr'),newop='1')
    for name,term in m.items():e[name]=value(term,e)
    e['probe']=0
    return e
def assignment_order(ass,deps,which):
    todo=set(which);order=[]
    while todo:
        add={k for k in todo if deps[k]<=set(order)}
        assert add,(todo,which)
        order.extend(sorted(add));todo-=add
    return order
CERT_ORDERS={}
for label,(ass,deps,guard,residual) in T.CERT.items():
    def need(k,seen):
        if k in seen:return
        seen.add(k)
        for d in deps[k]:need(d,seen)
    mid=set()
    for k in T.MID&ass.keys():need(k,mid)
    CERT_ORDERS[label]=(assignment_order(ass,deps,mid),assignment_order(ass,deps,ass.keys()),T.parse(guard),[T.parse(r) for r in residual])
def choose(state,actor):
    for label in T.CAT:
        if actor_kind(label)!=actor[0] or label.startswith('spec_') or 'cas' in label or 'drain' in label or 'enqueue' in label or 'forward_load' in label or label=='fence':continue
        e=prep_inputs(label,state,actor)
        ass=T.CERT[label][0];mid,order,guard,residual=CERT_ORDERS[label]
        for k in mid:e[k]=ev(ass[k],e)
        if not ev(guard,e):continue
        for k in order:e[k]=ev(ass[k],e)
        if not all(ev(r,e) for r in residual):continue
        return label,e
    raise RuntimeError(('no selected case',actor,state['s_pc'].at(0),state['s_stage'].at(0),state['g_busy'].at(0)))

def smt_witness(e,formula):
    # Split positive conjunctions and select a concrete true disjunct
    # for each positive disjunction. A selected disjunct implies the
    # original formula. Every array equality is checked pointwise at
    # arbitrary integer indices, so extensionality proves full equality;
    # no finite domain cutoff is used by SMT.
    def select_branch(t):
        if isinstance(t,list) and t[0]=='and':
            return [b for a in t[1:] for b in select_branch(a)]
        if isinstance(t,list) and t[0]=='or':
            branch=next(a for a in t[1:] if ev(a,e))
            return select_branch(branch)
        if isinstance(t,list) and t[0]=='=':
            typ=arrtype(ev(t[1],e));left,right=t[1],t[2];i=0
            while isinstance(typ,list) and typ[0]=='Array':
                h='trace_obs_'+str(i);i+=1
                left=['select',left,h];right=['select',right,h];typ=typ[2]
            return [['=',left,right]]
        return [t]
    atoms=select_branch(T.parse(formula))
    checked=A(*(T.fmt(t) for t in atoms))
    free=T.free(T.parse(checked))
    decl=T.TYPES.keys()|F.STATE.keys()|{k+'_n' for k in F.STATE}|F.EVENT.keys()|{F.CAP}
    keys=sorted(free&decl)
    assert all(k in e for k in keys),[k for k in keys if k not in e]
    return A(*(eq(k,smt(e[k])) for k in keys),neg(checked))

def generate():
    state=init_env();pre=F.initial()
    yield 'initialized',smt_witness(state,pre),'unsat',None
    seq=[('2',0,0,0)]+[(k,x,0,0) for x in range(L) for k in ('0','1')]+[('3',x,0,h) for x in range(L) for h in range(D)]
    actual=dict(F.catalogue())
    physical={k[:-2] for k in T.STATE_NEXT}-{'g_mem','hv'}
    for tick in range(65*len(seq)):
        label,e=choose(state,seq[tick%len(seq)])
        read=value(F.read_case(label),e);e['sc_raw_ram_v']=e['g_mem_n']
        if label in F.GRANTS:e['sc_raw_grv']=e['g_grv_n']
        a=e['x'];wr=e['g_mem_n'].at(a)!=e['sc_ram_v'].at(a)
        e['sc_hit']=next((h for h in range(D) if value(F.hit(str(h),str(a)),e)),D) if read else D
        terms=F.macro_terms(str(read).lower(),str(wr).lower(),'x','(select sc_raw_ram_v x)','(select w_ref_n x)')
        for k in ('sc_reply_v','sc_reply_d'):e[k]=value(terms[k],e)
        for k in F.STATE:e[k+'_n']=value(terms[k+'_n'],e)
        if read:e['g_grv_n']=e['sc_raw_grv'].put(a,e['sc_raw_grv'].at(a).put(e['u'],e['sc_reply_v']))
        r={'tick':tick,'case':label,'line':a,'backing_read':read,'hit_level':e['sc_hit'],
           'reply_value':e['sc_reply_d'],'pc':e['s_pc_n'].at(0),'halted':e['s_stage_n'].at(0)==4}
        yield f'trace/{tick:04}',smt_witness(e,actual[label]),'unsat',r
        state={**state,**{k:e[k+'_n'] for k in physical|F.STATE.keys()},'g_mem':e['g_mem_n'],'hv':e['hv_n']}
        if r['halted']:return
    raise RuntimeError('trace did not halt')
TRACE_DECL=F.declarations()+'\n'+'\n'.join(f'(declare-const trace_obs_{i} Int)' for i in range(3))
def trace_goals():
    # The direct pointwise query for six directory-start steps returned
    # UNKNOWN. Substitute the exact concrete witnesses and split the
    # checked conjunction into disjoint groups; every original atom is
    # covered. This is a syntactic conjunction proof, not a weaker witness.
    for n,g,ex,r in generate():
        if r and r['case']=='backend_start_rqR':
            atoms=list(T.flat(T.parse(g)));negative=atoms[-1]
            assert negative[0]=='not' and all(a[0]=='=' for a in atoms[:-1])
            assignments={a[1]:T.fmt(a[2]) for a in atoms[:-1]}
            assert len(assignments)==len(atoms)-1
            clauses=list(T.flat(negative[1]))
            assert clauses
            for i in range(0,len(clauses),16):
                formula=T.inst(T.fmt(['not',['and',*clauses[i:i+16]]]),assignments)
                yield n+f'/part{i//16}',TRACE_DECL,formula,ex,r if i==0 else None
        else:yield n,TRACE_DECL,g,ex,r

def main():
    p=argparse.ArgumentParser();p.add_argument('--output-dir',type=Path,required=True);p.add_argument('--timeout-ms',type=int,default=10000);p.add_argument('--jobs',type=int,default=5);a=p.parse_args()
    a.output_dir.mkdir(parents=True,exist_ok=True);records=[];tasks=[]
    for n,d,g,ex,r in trace_goals():
        tasks.append((n,g,ex,d,str(a.output_dir),a.timeout_ms))
        if r:
            records.append(r)
            if r['backing_read']:print('BACKING READ',r,flush=True)
    print('Generated initialized trace',len(records),'ticks',flush=True)
    with concurrent.futures.ProcessPoolExecutor(max_workers=a.jobs) as pool:
        rs=list(pool.map(V.run_one,tasks,chunksize=1))
    passed=all(r['passed'] for r in rs);events=[r for r in records if r['backing_read']]
    passed=passed and records[-1]['halted'] and {0,1,D}<=set(r['hit_level'] for r in events)
    result={'passed':passed,'ticks':len(records),'checks':len(rs),'status_counts':{s:sum(r['status']==s for r in rs) for s in set(r['status'] for r in rs)},
      'dimensions':{'N':N,'L':L,'D':D,'P':P,'shared_capacities':CAPS,'private_capacity':1,'ROB':1},
      'program':PROGRAM,'grant_events':events,'records':records,'results':rs}
    (a.output_dir/'trace.json').write_text(json.dumps(result,indent=2)+'\n')
    print({k:result[k] for k in ('passed','ticks','checks','status_counts','grant_events')},flush=True)
    return 0 if passed else 1
if __name__=='__main__':raise SystemExit(main())
