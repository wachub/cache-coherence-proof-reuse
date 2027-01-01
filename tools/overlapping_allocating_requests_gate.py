"""Replay C34 local obligations and initialized witnesses on exact source.
The temporal composition is mathematical; Z3 results are not kernel proofs.
"""
import argparse,sys,subprocess,json,hashlib
from collections import Counter
from pathlib import Path
import overlapping_allocating_requests as P
import verify_overlapping_allocating_requests as V
import verify_multi_request_window as C32
import finite_shared_cache_gate as CHECK
import trace_overlapping_allocating_requests as TR

HERE=Path(__file__).resolve().parent
C32_SHA='69dbaca717a4e8df988845f49e9b73236fe84729c8be136f1f270b49ed4b9774'
C33_SHA='76edc209043f7dd7b5a66484372c16545ac992a982de88bcf3819320a9857cff'
def binding(evidence):
    C32.binding(evidence)
    prev=evidence/'multi-request-window/multi-request-window-coverage.json'
    assert V.sha(prev)==C32_SHA
    m=json.loads(prev.read_text())
    assert m['passed'] and not m['uncovered'] and m['total_queries']==4872
    for k,h in m['source_sha256'].items():assert V.sha(HERE/k.removeprefix('tools/'))==h,k
    prev=evidence/'allocating-request-batch/allocating-request-batch-coverage.json'
    assert V.sha(prev)==C33_SHA
    m=json.loads(prev.read_text())
    assert m['passed'] and not m['uncovered_local_queries'] and m['total_queries']==3395
    for k,h in m['source_sha256'].items():assert V.sha(HERE/k.removeprefix('tools/'))==h,k
    return m['source_sha256']
def structural():
    base=list(P.P.catalogue());cases=list(P.catalogue());cat=dict(cases)
    assert len(base)==97 and len(cases)==len(cat)==127
    for n,t in base:
        assert cat['base/'+n]==P.O(P.base_ready(t),P.base_overlap(n,t))
    for n in ['skip_admit','skip_foreground','skip_unleased','join',*P.NAMES]:
        assert cat['lease/'+n]==P.step(n)
    assert 'complete_write' not in P.NAMES and P.transition()==P.O(*cat.values())
    assert set(P.STATE).isdisjoint(P.BASE)
    return list(cat)
def digest(rows):
    return hashlib.sha256(''.join(f'{r["name"]}\t{r["status"]}\t{r["expected"]}\t{r["sha256"]}\n' for r in rows).encode()).hexdigest()
def gate(root,evidence):
    sources=binding(evidence);cat=structural()
    symbolic=json.loads((root/'symbolic/summary.json').read_text())
    sr=CHECK.check_records(root/'symbolic',symbolic,V.goals())
    assert symbolic['checks']==len(sr)
    t=json.loads((root/'trace/trace.json').read_text());records=[]
    def goals():
        for n,d,g,e,r in TR.generate():
            if r:records.append(r)
            yield n,d,g,e
    tr=CHECK.check_records(root/'trace',t,goals())
    assert t['stats']==json.loads(json.dumps(TR.generate.stats)) and t['records']==json.loads(json.dumps(records))
    stats=t['stats']
    assert t['checks']==len(tr) and stats['ticks']==len(records)
    assert stats['three_overlap'] and stats['peak_total_outstanding_one_core']==3
    assert stats['publication_line_and_extra_active'][0]==[0,2]
    assert [x[0] for x in stats['publication_line_and_extra_active']]==[0,1,2]
    assert stats['source_transitions_while_extra_active']>0
    assert any(r[1]==2 for r in stats['retirements_pc_and_extra_active'])
    assert any(stats['stale_at_completions'])
    assert records[-1]['pc']==4 and records[-1]['latest']==[1,1,1]
    sources.update({'tools/'+n:V.sha(HERE/n) for n in (
        'overlapping_allocating_requests.py','verify_overlapping_allocating_requests.py',
        'trace_overlapping_allocating_requests.py','overlapping_allocating_requests_gate.py')})
    out={'passed':True,'scope':'bounded leased permission-engine overlap with actual C32 foreground; not unrestricted allocating demand/physical network concurrency',
         'preceding_c32_sha256':C32_SHA,'preceding_c33_sha256':C33_SHA,
         'catalogue':cat,'symbolic_queries':len(sr),'initialized_trace_queries':len(tr),
         'total_queries':len(sr)+len(tr),'symbolic_status_counts':dict(Counter(r['status'] for r in sr)),
         'trace_status_counts':dict(Counter(r['status'] for r in tr)),
         'uncovered_local_queries':[],'symbolic_index_sha256':digest(sr),'trace_index_sha256':digest(tr),
         'source_sha256':sources,'trace_controls':stats,'derived_epoch_bound':P.bound(),
         'disabled_epoch_bound':0,'solver':sr[0]['solver']}
    (root/'overlapping-allocating-requests-coverage.json').write_text(json.dumps(out,indent=2)+'\n')
    recorded=evidence/'overlapping-allocating-requests/overlapping-allocating-requests-coverage.json'
    if recorded.exists():assert json.loads(recorded.read_text())==out
    print({k:out[k] for k in ('passed','symbolic_queries','initialized_trace_queries','total_queries','trace_controls')},flush=True)
    return out
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--work-dir',type=Path,required=True)
    ap.add_argument('--evidence-dir',type=Path,default=HERE.parent/'proofs/evidence')
    ap.add_argument('--jobs',type=int,default=6);ap.add_argument('--timeout-ms',type=int,default=10000)
    ap.add_argument('--check-existing',action='store_true');a=ap.parse_args()
    root=a.work_dir.resolve();root.mkdir(parents=True,exist_ok=True);binding(a.evidence_dir)
    if not a.check_existing:
        for script,folder in [('verify_overlapping_allocating_requests.py','symbolic'),('trace_overlapping_allocating_requests.py','trace')]:
            subprocess.run([sys.executable,str(HERE/script),'--output-dir',str(root/folder),
                '--timeout-ms',str(a.timeout_ms),'--jobs',str(a.jobs)],check=True)
    gate(root,a.evidence_dir);return 0
if __name__=='__main__':raise SystemExit(main())
