"""C33 candidate replay, prior-source pin, exact SMT record coverage."""
import argparse,sys,subprocess,json,hashlib
from collections import Counter
from pathlib import Path
import allocating_request_batch as P
import verify_allocating_request_batch as V
import verify_multi_request_window as C32
import finite_shared_cache_gate as CHECK
import trace_allocating_request_batch as TR
import verify_allocating_batch_interface as IFACE
HERE=Path(__file__).resolve().parent
PREVIOUS='69dbaca717a4e8df988845f49e9b73236fe84729c8be136f1f270b49ed4b9774'
def binding(evidence):
    C32.binding(evidence)
    p=evidence/'multi-request-window/multi-request-window-coverage.json'
    assert V.sha(p)==PREVIOUS
    m=json.loads(p.read_text());assert m['passed'] and not m['uncovered'] and m['total_queries']==4872
    for k,h in m['source_sha256'].items():assert V.sha(HERE/k.removeprefix('tools/'))==h,k
    return V.sha(p)
def structural():
    base=dict(P.P.catalogue());cat=dict(P.catalogue())
    assert len(base)==97 and len(cat)==125
    assert all(cat['base/'+n]==P.base_case(n,t) for n,t in base.items())
    assert all(cat['batch/'+n]==P.step(n) for n in ['skip','finish',*P.NAMES])
    assert 'complete_write' not in P.NAMES and P.transition()==P.O(*cat.values())
    assert set(P.STATE).isdisjoint(P.BASE)
    return list(cat)
def digest(rows):
    return hashlib.sha256(''.join(f'{r["name"]}\t{r["status"]}\t{r["expected"]}\t{r.get("sha256","")}\n' for r in rows).encode()).hexdigest()
def gate(root,evidence):
    prior=binding(evidence);cat=structural()
    symbolic=json.loads((root/'symbolic/summary.json').read_text())
    sr=CHECK.check_records(root/'symbolic',symbolic,V.goals())
    interface=json.loads((root/'interface/summary.json').read_text())
    ir=CHECK.check_records(root/'interface',interface,IFACE.goals())
    traces=[];trace_stats=[]
    for folder,two in [('mixed',False),('two-rfo',True)]:
        t=json.loads((root/folder/'trace.json').read_text())
        records=[]
        def goals():
            for n,d,g,e,r in TR.generate(two):
                if r:records.append(r)
                yield n,d,g,e
        rr=CHECK.check_records(root/folder,t,goals())
        assert t['stats']==json.loads(json.dumps(TR.generate.stats)) and t['records']==json.loads(json.dumps(records))
        traces+=rr;trace_stats.append(t['stats'])
    # Fresh local rank proofs are re-run in their original vocabulary. The
    # SMT gate for the mapped TBE relation supplies the substitution bridge;
    # the deterministic complete actor rounds supply the time interpretation.
    ranks=[]
    for folder,count in [('rank',196),('rank-bridge',35)]:
        s=json.loads((root/folder/'summary.json').read_text())
        assert s['passed'] and len(s['checks'])==count
        for row in s['checks']:
            name=row['name'];raw=(root/folder/(name+'.stdout')).read_text().strip() if (root/folder/(name+'.stdout')).exists() else row['status']
            assert raw==row['status'] and row['passed'] and raw==row.get('expected','unsat'),row
        ranks.append(len(s['checks']))
    files=[*sorted(HERE.glob('parameterized_*.py')),*[HERE/n for n in
        ['allocating_request_batch.py','verify_allocating_request_batch.py','trace_allocating_request_batch.py','allocating_request_batch_gate.py','verify_allocating_batch_interface.py',
         'multi_request_window.py','verify_multi_request_window.py','trace_multi_request_window.py','multi_request_window_gate.py',
         'verify_integrated_memory.py','verify_integrated_progress.py','verify_integrated_induction.py','verify_integrated_totality.py','finite_shared_cache.py','configurable_transport.py','trace_finite_shared_cache.py']]]
    out={'passed':True,'scope':'quiescent allocating permission-batch candidate; not general allocating demand/publication concurrency',
         'preceding_c32_sha256':prior,'catalogue':cat,'symbolic_queries':len(sr),'initialized_trace_queries':len(traces),
         'interface_queries':len(ir),'rank_queries':sum(ranks),'total_queries':len(sr)+len(ir)+len(traces)+sum(ranks),
         'symbolic_status_counts':dict(Counter(r['status'] for r in sr+ir)),
         'trace_status_counts':dict(Counter(r['status'] for r in traces)),
         'uncovered_local_queries':[],'symbolic_index_sha256':digest(sr+ir),'trace_index_sha256':digest(traces),
         'source_sha256':{'tools/'+p.name:V.sha(p) for p in files},'trace_controls':trace_stats,
         'derived_batch_bound':P.batch_bound(),'solver':sr[0]['solver']}
    (root/'allocating-request-batch-coverage.json').write_text(json.dumps(out,indent=2)+'\n')
    recorded=evidence/'allocating-request-batch/allocating-request-batch-coverage.json'
    if recorded.exists():assert json.loads(recorded.read_text())==out
    print({k:out[k] for k in ['passed','symbolic_queries','interface_queries','initialized_trace_queries','rank_queries','total_queries','symbolic_status_counts','trace_status_counts','trace_controls']},flush=True)
    return out
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--work-dir',type=Path,required=True);ap.add_argument('--evidence-dir',type=Path,default=HERE.parent/'proofs/evidence')
    ap.add_argument('--jobs',type=int,default=6);ap.add_argument('--timeout-ms',type=int,default=10000);ap.add_argument('--check-existing',action='store_true');a=ap.parse_args()
    root=a.work_dir.resolve();root.mkdir(parents=True,exist_ok=True);binding(a.evidence_dir)
    if not a.check_existing:
        for script,folder,flags in [('verify_allocating_request_batch.py','symbolic',['--jobs',str(a.jobs)]),
                ('verify_allocating_batch_interface.py','interface',['--jobs',str(a.jobs)]),
                ('trace_allocating_request_batch.py','mixed',['--jobs',str(a.jobs)]),
                ('trace_allocating_request_batch.py','two-rfo',['--jobs',str(a.jobs),'--two-rfo']),
                ('parameterized_progress.py','rank',[]),('parameterized_refinement.py','rank-bridge',[])]:
            subprocess.run([sys.executable,str(HERE/script),'--output-dir',str(root/folder),'--timeout-ms',str(a.timeout_ms),*flags],check=True)
    gate(root,a.evidence_dir)
    return 0
if __name__=='__main__':raise SystemExit(main())
