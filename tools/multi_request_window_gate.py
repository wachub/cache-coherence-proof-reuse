"""C32 replay: exact C31 binding, actual catalogue, symbolic and trace gates."""
import argparse,subprocess,sys,json,hashlib
from pathlib import Path
from collections import Counter
import verify_multi_request_window as V
import trace_multi_request_window as TR
import finite_shared_cache_gate as CHECK
HERE=Path(__file__).resolve().parent

def hashtext(s):return hashlib.sha256(s.encode()).hexdigest()
def jsonform(x):return json.loads(json.dumps(x))
def counts(rs):return dict(Counter(r['status'] for r in rs))
def gate(root,evidence):
    previous=V.binding(evidence);cat=V.structural()
    s=json.loads((root/'symbolic/window-symbolic.json').read_text())
    t=json.loads((root/'trace/window-trace.json').read_text())
    symbolic=CHECK.check_records(root/'symbolic',s,V.goals())
    assert s['catalogue']==cat and not s['uncovered'] and s['queries']==len(symbolic)
    assert s['history_groups']==jsonform([{'assignments':k,'cases':v} for k,v in V.history_groups().items()])
    records=[]
    def goals():
        for n,d,g,e,r in TR.generate():
            if r:records.append(r)
            yield n,d,g,e
    trace=CHECK.check_records(root/'trace',t,goals())
    assert t['trace']==jsonform(TR.generate.stats) and t['records']==jsonform(records)
    assert t['checks']==len(trace) and not t['failed']
    r=symbolic+trace
    rows=[f'{v["name"]}\t{v["status"]}\t{v["expected"]}\t{v["solver"]}\t{v["sha256"]}\n' for v in r]
    index='query\tstatus\texpected\tsolver\tsha256\n'+''.join(rows)
    (root/'multi-request-window-index.tsv').write_text(index)
    # Full raw index is generated on replay and saved with CI artifacts.
    # Compact grouped digests preserve all exact ordered records on main
    # without checking in thousands of almost identical long query paths.
    groups=[{'first':r[i]['name'],'last':r[min(i+127,len(r)-1)]['name'],
             'count':len(rows[i:i+128]),'sha256':hashtext(''.join(rows[i:i+128]))}
            for i in range(0,len(rows),128)]
    out={'passed':True,'scope':'C31 + reserved authoritative command plus symbolic nonallocating coherent read-around TBE slots',
         'base_cases':92,'window_cases':5,'symbolic_queries':len(symbolic),'symbolic_status_counts':counts(symbolic),
         'trace_queries':len(trace),'trace_status_counts':counts(trace),'total_queries':len(r),'status_counts':counts(r),
         'uncovered':[],'preceding_c31_sha256':previous,'historical_assignment_classes':s['history_groups'],
         'proof_sha256':{k:V.sha(HERE/k) for k in ('multi_request_window.py','verify_multi_request_window.py','trace_multi_request_window.py','multi_request_window_gate.py')},
         'source_sha256':{'tools/'+k:V.sha(HERE/k) for k in (
             'multi_request_window.py','verify_multi_request_window.py','trace_multi_request_window.py','multi_request_window_gate.py',
             'configurable_transport.py','verify_configurable_transport.py','trace_configurable_transport.py','configurable_transport_gate.py',
             'finite_shared_cache.py','verify_finite_shared_cache.py','trace_finite_shared_cache.py','finite_shared_cache_gate.py',
             *[p.name for p in sorted(HERE.glob('parameterized_*.py'))])},
         'trace_controls':t['trace'],'ordered_query_index_sha256':hashtext(index),'query_digest_groups':groups,
         'source_tick_multiplier':'1+N*(J-1)+H, H=0 abstract or 18*N*L+18 explicit C31',
         'admitted_probe_completion_bound':'3*(1+N*(J-1)+H)','solver':'4.13.3.0'}
    (root/'multi-request-window-coverage.json').write_text(json.dumps(out,indent=2)+'\n')
    recorded=evidence/'multi-request-window/multi-request-window-coverage.json'
    if recorded.exists():assert json.loads(recorded.read_text())==out
    print({k:out[k] for k in ('passed','base_cases','window_cases','symbolic_queries','trace_queries','total_queries','status_counts','uncovered','trace_controls')},flush=True)
    return out
def main():
    p=argparse.ArgumentParser();p.add_argument('--work-dir',type=Path,required=True);p.add_argument('--evidence-dir',type=Path,default=HERE.parent/'proofs/evidence')
    p.add_argument('--jobs',type=int,default=6);p.add_argument('--timeout-ms',type=int,default=10000);p.add_argument('--check-existing',action='store_true');a=p.parse_args()
    root=a.work_dir.resolve();root.mkdir(parents=True,exist_ok=True)
    if not a.check_existing:
        subprocess.run([sys.executable,str(HERE/'verify_multi_request_window.py'),'--output-dir',str(root/'symbolic'),'--evidence-dir',str(a.evidence_dir),
                        '--jobs',str(a.jobs),'--timeout-ms',str(a.timeout_ms)],check=True)
        subprocess.run([sys.executable,str(HERE/'trace_multi_request_window.py'),'--output-dir',str(root/'trace'),'--jobs',str(a.jobs),
                        '--timeout-ms',str(a.timeout_ms)],check=True)
    gate(root,a.evidence_dir);return 0
if __name__=='__main__':raise SystemExit(main())
