"""Exact-source C35 replay gate and compact manifest. Temporal bounds in
docs/ONLINE_ALLOCATING_REQUESTS.md are mathematical compositions of these
checked local premises and the pinned prior rank/clock/refinement proofs.
"""
import argparse, hashlib, json, subprocess, sys
from collections import Counter
from pathlib import Path
import online_allocating_requests as O
import verify_online_allocating_requests as V
import trace_online_allocating_requests as TR
import p2_local_composition as LC
import finite_shared_cache_gate as CHECK
HERE=Path(__file__).resolve().parent
PIN='d8ca4b2a56df1fa8346ee4cf5cc8b7a04ae9bfca5121f41f8dfa0db2ef92f4ad'
MODES=('read','fallback','rfo','rolling')
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def binding(e):
    LC.binding(e)
    p=e/'p2-local-composition/p2-local-composition-coverage.json'
    assert sha(p)==PIN
    s=json.loads(p.read_text());assert s['passed'] and s['checks']==91
    for k,h in s['source_sha256'].items():assert sha(HERE/k.removeprefix('tools/'))==h,k
    return s['source_sha256']
def digest(rs):return hashlib.sha256(''.join(f'{r["name"]}\t{r["status"]}\t{r["expected"]}\t{r["sha256"]}\n' for r in rs).encode()).hexdigest()
def gate(root,e):
    sources=binding(e)
    s=json.loads((root/'symbolic/summary.json').read_text())
    rs=CHECK.check_records(root/'symbolic',s,V.goals())
    assert s['catalogue']==V.structural() and len(rs)==s['checks']==770 and Counter(r['status'] for r in rs)=={'unsat':767,'sat':3}
    traces={}
    for mode in MODES:
        p=root/mode;t=json.loads((p/'trace.json').read_text());records=[]
        def goals():
            for n,d,g,e,r in TR.generate(mode):
                if r:records.append(r)
                yield n,d,g,e
        rows=CHECK.check_records(p,t,goals())
        assert t['records']==json.loads(json.dumps(records)) and t['stats']==json.loads(json.dumps(TR.generate.stats))
        assert all(r['status']=='unsat' for r in rows)
        traces[mode]={'checks':len(rows),'stats':t['stats'],'query_index_sha256':digest(rows)}
        print('trace gate',mode,len(rows),flush=True)
    assert traces['read']['stats']['receipt_retirement'] and not traces['fallback']['stats']['receipt_retirement']
    assert traces['rolling']['stats']['peak_allocating']>=2
    assert any(n>0 for _,n in traces['rolling']['stats']['local_returns'])
    assert any(n>0 for _,n in traces['rolling']['stats']['publications'])
    assert traces['rfo']['stats']['peak_allocating']>=2
    files=['online_allocating_requests.py','verify_online_allocating_requests.py','trace_online_allocating_requests.py',Path(__file__).name]
    out={'passed':True,'scope':'C35 online allocating requests with resource-local return, optional checked read retirement, serialized ordered store publication and finite per-source-tick admission charge; not P3',
         'previous_p2_sha256':PIN,'catalogue':V.structural(),'symbolic_queries':len(rs),
         'symbolic_status_counts':dict(Counter(r['status'] for r in rs)),'symbolic_index_sha256':digest(rs),
         'traces':traces,'trace_queries':sum(t['checks'] for t in traces.values()),
         'total_queries':len(rs)+sum(t['checks'] for t in traces.values()),
         'derived_bounds':{'actor_sweep':'A=L*(2*N+1)','admitted_TBE':'4*A*(8*N+15)+4 (T>0)','zero_admission_gap_cycles':'(8*N+20)*A+2',
             'source_step_stretch':'1 if T=0, otherwise E=4*((N*L+1)*((8*N+20)*A+2)+1)',
             'architectural':'E * prior C32 architectural bounds; mathematical composition, not kernel-checked temporal proof'},
         'source_sha256':{**sources,**{'tools/'+n:sha(HERE/n) for n in files}},'solver':rs[0]['solver']}
    (root/'online-allocating-requests-coverage.json').write_text(json.dumps(out,indent=2)+'\n')
    ref=e/'online-allocating-requests/online-allocating-requests-coverage.json'
    if ref.exists():assert json.loads(ref.read_text())==out,'changed recorded evidence'
    print('gate',out['symbolic_status_counts'],out['trace_queries'],out['total_queries'],flush=True)
    return out
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--work-dir',type=Path,required=True)
    ap.add_argument('--evidence-dir',type=Path,default=HERE.parent/'proofs/evidence');ap.add_argument('--jobs',type=int,default=6)
    ap.add_argument('--timeout-ms',type=int,default=10000);ap.add_argument('--check-existing',action='store_true');a=ap.parse_args()
    root=a.work_dir.resolve();root.mkdir(parents=True,exist_ok=True);binding(a.evidence_dir)
    if not a.check_existing:
        subprocess.run([sys.executable,str(HERE/'verify_online_allocating_requests.py'),'--output-dir',str(root/'symbolic'),'--jobs',str(a.jobs),'--timeout-ms',str(a.timeout_ms)],check=True)
        for mode in MODES:
            subprocess.run([sys.executable,str(HERE/'trace_online_allocating_requests.py'),'--mode',mode,'--output-dir',str(root/mode),'--jobs',str(a.jobs),'--timeout-ms',str(a.timeout_ms)],check=True)
    gate(root,a.evidence_dir)
