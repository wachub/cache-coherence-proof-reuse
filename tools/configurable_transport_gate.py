"""Reproduce and validate C31's exact source-bound symbolic and trace evidence."""
import argparse,json,subprocess,sys
from pathlib import Path
from collections import Counter
import verify_configurable_transport as V
import trace_configurable_transport as TR
import finite_shared_cache_gate as BASE
HERE=Path(__file__).resolve().parent
def gate(out,evidence):
    V.binding(evidence);cat=V.structural()
    s=json.loads((out/'transport-coverage.json').read_text())
    t=json.loads((out/'trace/transport-traces.json').read_text())
    symbolic=BASE.check_records(out,s,V.goals())
    trace=BASE.check_records(out/'trace',t,TR.goals())
    assert t['controls']==TR.goals.stats
    assert s['catalogue']==cat and not s['uncovered'] and not t['failed']
    assert s['queries']==len(symbolic) and t['checks']==len(trace)
    r=symbolic+trace;count=lambda x:dict(Counter(x['status'] for x in x))
    summary={'passed':True,'scope':s['scope'],'source_cases':87,'transport_cases':5,
        'symbolic_queries':len(symbolic),'symbolic_status_counts':count(symbolic),
        'trace_queries':len(trace),'trace_status_counts':count(trace),
        'total_queries':len(r),'status_counts':count(r),'uncovered':[],
        'trace_controls':TR.goals.stats,'bound_multiplier':s['bound_multiplier'],
        'preceding_evidence_sha256':V.C30,
        'proof_sha256':{k:V.sha(HERE/k) for k in ('configurable_transport.py','verify_configurable_transport.py','trace_configurable_transport.py','configurable_transport_gate.py')},
        'solver':'4.13.3.0'}
    (out/'configurable-transport-coverage.json').write_text(json.dumps(summary,indent=2)+'\n')
    with (out/'configurable-transport-index.tsv').open('w') as f:
        f.write('query\tstatus\texpected\tsolver\tsha256\n')
        for x in r:f.write(f'{x["name"]}\t{x["status"]}\t{x["expected"]}\t{x["solver"]}\t{x["sha256"]}\n')
    print(json.dumps(summary,indent=2),flush=True)
    return summary
def main():
    p=argparse.ArgumentParser();p.add_argument('--work-dir',type=Path,required=True)
    p.add_argument('--evidence-dir',type=Path,default=HERE.parent/'proofs/evidence')
    p.add_argument('--jobs',type=int,default=6);p.add_argument('--timeout-ms',type=int,default=10000)
    p.add_argument('--check-existing',action='store_true');a=p.parse_args()
    out=a.work_dir.resolve();out.mkdir(parents=True,exist_ok=True)
    if not a.check_existing:
        subprocess.run([sys.executable,str(HERE/'verify_configurable_transport.py'),'--output-dir',str(out),
            '--evidence-dir',str(a.evidence_dir),'--jobs',str(a.jobs),'--timeout-ms',str(a.timeout_ms)],check=True)
        subprocess.run([sys.executable,str(HERE/'trace_configurable_transport.py'),'--output-dir',str(out/'trace'),'--jobs',str(a.jobs)],check=True)
    result=gate(out,a.evidence_dir)
    # Verify the exact checked-in source/coverage/index if present; the recorded
    # evidence contains no timings and is deterministic at the pinned version.
    baseline=a.evidence_dir/'configurable-transport'
    if baseline.exists():
        assert json.loads((baseline/'configurable-transport-coverage.json').read_text())==result
        assert (baseline/'configurable-transport-index.tsv').read_bytes()==(out/'configurable-transport-index.tsv').read_bytes()
    return 0
if __name__=='__main__':raise SystemExit(main())
