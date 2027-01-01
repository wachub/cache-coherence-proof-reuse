"""Concrete transport-epoch witnesses, checked against the actual SMT rules.

A four-core, one-line broadcast with three destinations. This is a
component initialized epoch, not a full program reaching the broadcast.
The source/write guard implication is checked by the symbolic suite.
"""
import argparse,copy,concurrent.futures,json
from pathlib import Path
import configurable_transport as U
from verify_integrated_induction import A,eq,neg,run_one
from parameterized_progress import store

def arr(typ,default,entries):
    a=U.M.const(typ,default)
    for i,v in sorted(entries.items()):a=store(a,str(i),str(v))
    return a
def matrix(typ,inner,default,entries):
    return arr(typ,U.M.const(inner,default),{t:arr(inner,default,es) for t,es in entries.items()})
def cube(entries):
    return arr(U.AAAB,U.M.const(U.AAB,U.M.const(U.AB,'false')),
        {t:matrix(U.AAB,U.AB,'false',rows) for t,rows in entries.items()})
def state(q,rec,phase,t,a,c):
    s={'nt_phase':str(phase),'nt_kind':str(t),'nt_line':str(a),'nt_core':str(c),
       'nt_due':cube({2:{0:{i:'true' for i in range(3)}}}),
       'nt_received':cube({2:{0:{i:'true' for i in rec}}}) if rec else U.bits_empty(),
       'nt_len':arr(U.AI,'0',{k:len(v) for k,v in q.items() if v})}
    for index,f in enumerate(('line','core','version','data')):
        s['nt_q'+f]=matrix(U.AA,U.AI,'0',{k:{i:p[index] for i,p in enumerate(v) if p[index]} for k,v in q.items() if v})
    return s
def constrain(m,n=False):return A(*(eq(k+('_n' if n else ''),v) for k,v in m.items()))
def goals():
    decl=U.declarations(False)
    flags={'g_'+k:matrix(U.AAB,U.AB,'false',{0:{i:'true' for i in range(3)}} if k=='inv' else {}) for k in U.KINDS}
    flags.update({k:U.empty_queue() for k in ('g_grv','g_wbv','w_payload')})
    frame=constrain(flags);frame_next=constrain(flags,True)
    specs={k:(g,p,d) for k,g,p,d in U.specs()}
    allstats=[]
    for capacity in (1,2,0):
        common=A(eq('N','4'),eq('L','1'),eq('nt_mode','1'),eq('nt_cap',U.M.const(U.AI,str(capacity))),U.small_static())
        q={};rec=[];t=a=c=0;phase=1;steps=full=peak=0
        pre=state(q,rec,phase,t,a,c)
        # Derive the epoch exactly from a change in the source-visible lane map.
        before=copy.deepcopy(flags);before['g_inv']=matrix(U.AAB,U.AB,'false',{})
        reset=A(common,constrain(before),frame_next,U.assignments(U.fresh(True)))
        yield f'trace/{capacity}/reset',decl,A(reset,neg(constrain(pre,True))),'unsat'
        while phase:
            pre=state(q,rec,phase,t,a,c)
            old=(phase,t,a,c);packet=None
            if phase==1:
                wants=t==2 and c<3
                if not wants:k='skip'
                elif capacity and len(q.get(t,[]))==capacity:k='full_backpressure'
                else:k='enqueue'
                if k=='enqueue':q.setdefault(t,[]).append((a,c,0,0));peak=max(peak,len(q[t]))
                if k in ('skip','enqueue'):
                    c+=1
                    if c==4:c=0;a+=1
                    if a==1:a=0;phase=2
                if k=='full_backpressure':
                    full+=1;packet=q[t].pop(0);rec.append(packet[1])
            else:
                if q.get(t):k='drain';packet=q[t].pop(0);rec.append(packet[1])
                else:
                    k='next_kind';t+=1;a=c=0;phase=1
                    if t==U.J:t=0;phase=0
            g,patch,d=specs[k]
            post=state(q,rec,phase,t,a,c)
            ev={'nt_source_tick':'false','nt_delivery':'true' if packet else 'false','nt_rx_kind':str(old[1]) if packet else '0'}
            ev.update({'nt_rx_'+f:str(v) for f,v in zip(('line','core','version','data'),packet or (0,0,0,0))})
            relation=A(common,frame,frame_next,constrain(pre),g,U.assignments(patch),U.events(d))
            # Verified successor and real enabledness: check SAT as well as
            # exclusion of any different predicted output on the same inputs.
            goal=A(constrain(post,True),constrain(ev))
            yield f'trace/{capacity}/{steps:03d}_witness',decl,A(relation,goal),'sat'
            yield f'trace/{capacity}/{steps:03d}_exact',decl,A(relation,neg(goal)),'unsat'
            steps+=1
        assert rec==[0,1,2] and all(not x for x in q.values())
        assert full=={1:2,2:1,0:0}[capacity] and peak=={1:1,2:2,0:3}[capacity]
        allstats.append(dict(capacity=capacity,steps=steps,full_backpressure=full,peak_occupancy=peak,delivered=rec))
    goals.stats=allstats

def main():
    p=argparse.ArgumentParser();p.add_argument('--output-dir',type=Path,required=True);p.add_argument('--jobs',type=int,default=8);a=p.parse_args()
    a.output_dir.mkdir(parents=True,exist_ok=True)
    jobs=[(n,g,e,d,str(a.output_dir),5000) for n,d,g,e in goals()]
    with concurrent.futures.ProcessPoolExecutor(max_workers=a.jobs) as pool:rs=list(pool.map(run_one,jobs))
    failed=[r['name'] for r in rs if not r['passed']]
    summary={'passed':not failed,'checks':len(rs),'controls':goals.stats,
             'status_counts':{s:sum(r['status']==s for r in rs) for s in {r['status'] for r in rs}},
             'failed':failed,'results':rs}
    (a.output_dir/'transport-traces.json').write_text(json.dumps(summary,indent=2)+'\n')
    print({k:v for k,v in summary.items() if k!='results'},flush=True)
    return bool(failed)
if __name__=='__main__':raise SystemExit(main())
