"""Replay gate for C30. No old parameterized source is changed.
Validates the exact preceding evidence, source/proof hashes and regenerated
SMT query coverage. Z3 proof objects are not independently kernel-checked.
"""
import argparse,hashlib,json,re,subprocess,sys
from pathlib import Path
from collections import Counter
import finite_shared_cache as F
import verify_finite_shared_cache as V
import trace_finite_shared_cache as TR

HERE=Path(__file__).resolve().parent
BINDINGS={
 'frozen-integrated-induction/integrated-coverage.json':'dd29762701e57537c098911c06a1a6673b3a178af3c4686712cccde7fb905847',
 'frozen-integrated-induction/constructive-totality.json':'6f1c76be45ada40be9455ad3b19102a80894606a24072668fd9df8a25f04429c',
 'frozen-integrated-induction/bounded-progress-coverage.json':'fb8eb70af333eda8141fe850bf587fd97e4e98794977dbee3fc5f8cc99282d9f',
 'frozen-memory-refinement/memory-refinement-coverage.json':'8f85efece77585882c4f5f153a6a0ab3843a05cc8b59a4bd8844b6ca2190bbce'}
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def binding(evidence):
    sources={p.name:sha(p) for p in sorted(HERE.glob('parameterized_*.py'))}
    for p,digest in BINDINGS.items():
        path=evidence/p
        assert sha(path)==digest,('incorrect preceding evidence',p)
        data=json.loads(path.read_text())
        expected=sources if not p.endswith('/integrated-coverage.json') else {k:v for k,v in sources.items() if k not in ('parameterized_virtual_memory.py','parameterized_tbe.py','parameterized_tbe_clock.py')}
        assert data['passed'] and data['source_sha256']==expected,('sources',p)
        hashes=data.get('proof_sha256')
        if isinstance(hashes,dict):
            for f,h in hashes.items():assert sha(HERE/f)==h,('old proof source',f,p)
        elif isinstance(hashes,str):
            assert sha(HERE/'verify_integrated_totality.py')==hashes,('C27 proof source',p)
    return sources
def check_records(root,summary,goals):
    got={r['name']:r for r in summary['results']}
    assert summary['passed'] and len(got)==len(summary['results'])
    records=[]
    seen=set()
    for n,d,g,e in goals:
        assert n not in seen,n;seen.add(n)
        r=got[n];path=root/(n+'.smt2');q=path.read_text()
        assert re.sub(r'^\(set-option :timeout \d+\)\n','',q,count=1)==d+'\n(assert '+g+')\n(check-sat)\n',(n,'formula')
        assert r['sha256']==sha(path) and r['status']==r['expected']==e==path.with_suffix('.stdout').read_text().strip() and r['passed'] and r['solver']=='4.13.3.0',(n,r)
        records.append(r)
    assert seen==set(got),('coverage',seen^set(got))
    return records
def trace_goals_and_records():
    records=[]
    for n,d,g,e,r in TR.trace_goals():
        if r:records.append(r)
        yield n,d,g,e
    # Structural path continuity comes from generation: each next step
    # takes the *same* concrete poststate as its prestate, verified against
    # actual formulas. Verify the summary's recorded events too.
    trace_goals_and_records.records=records

def gate(root,evidence):
    sources=binding(evidence)
    s=json.loads((root/'symbolic/summary.json').read_text())
    assert s['complete'] and s['cases']==list(F.T.CAT) and len(s['cases'])==87
    rs=check_records(root/'symbolic',s,V.goals());assert s['queries']==len(rs)
    # All 87 original cases have every required source-interface obligation
    # plus an exact generated outer-case projection (four via congruence).
    got={r['name'] for r in rs}
    for label in F.T.CAT:
        for stem in ('frame_domain','hierarchy_pointwise','write_authority','unchanged_payload'):
            assert 'source/'+label+'/'+stem in got
        assert any('actual/'+label+'/'+k in got for k in ('projection','projection_congruence'))
        if label in F.GRANTS:assert 'source/'+label+'/backing_grant' in got
    t=json.loads((root/'trace/trace.json').read_text())
    ts=check_records(root/'trace',t,trace_goals_and_records())
    records=trace_goals_and_records.records
    assert t['records']==records and t['ticks']==len(records) and t['checks']==len(ts)
    events=[r for r in records if r['backing_read']]
    assert t['grant_events']==events and records[-1]['halted'] and {0,1,TR.D}<=set(r['hit_level'] for r in events)
    def counts(rs):return dict(Counter(r['status'] for r in rs))
    out={'passed':True,'source_cases':len(F.T.CAT),'symbolic_and_control_queries':len(rs),
        'symbolic_and_control_status_counts':counts(rs),'trace_ticks':len(records),
        'trace_queries':len(ts),'trace_status_counts':counts(ts),
        'total_queries':len(rs)+len(ts),'status_counts':counts(rs+ts),
        'scope':'finite shared direct-mapped non-inclusive all-WT hierarchy, exact C26-C29 tick-preserving refinement',
        'grant_projection_congruence_cases':[r['name'] for r in rs if r['name'].endswith('/projection_congruence')],
        'uncovered':[],'preceding_evidence_sha256':BINDINGS,'source_sha256':sources,
        'proof_sha256':{k:sha(HERE/k) for k in ('finite_shared_cache.py','verify_finite_shared_cache.py','trace_finite_shared_cache.py','finite_shared_cache_gate.py')},
        'solver':'4.13.3.0'}
    (root/'finite-shared-coverage.json').write_text(json.dumps(out,indent=2)+'\n')
    compact={k:v for k,v in t.items() if k not in ('results','records')}
    (root/'finite-shared-trace.json').write_text(json.dumps(compact,indent=2)+'\n')
    for prefix,rows in [('symbolic',rs),('trace',ts)]:
        # Split compact trace index for connector/storage ergonomics.
        for i in range(0,len(rows),500):
            p=root/f'finite-shared-{prefix}-index-{1+i//500}.tsv'
            with p.open('w') as f:
                f.write('query\tstatus\texpected\tsolver\tsha256\n')
                for r in rows[i:i+500]:f.write(f'{r["name"]}\t{r["status"]}\t{r["expected"]}\t{r["solver"]}\t{r["sha256"]}\n')
    print(json.dumps(out,indent=2),flush=True)

def main():
    p=argparse.ArgumentParser();p.add_argument('--work-dir',type=Path,required=True)
    p.add_argument('--evidence-dir',type=Path,default=HERE.parent/'proofs/evidence')
    p.add_argument('--jobs',type=int,default=6);p.add_argument('--timeout-ms',type=int,default=10000);p.add_argument('--check-existing',action='store_true');a=p.parse_args()
    root=a.work_dir.resolve();root.mkdir(parents=True,exist_ok=True)
    binding(a.evidence_dir)
    if not a.check_existing:
        for script,sub in [('verify_finite_shared_cache.py','symbolic'),('trace_finite_shared_cache.py','trace')]:
            subprocess.run([sys.executable,str(HERE/script),'--output-dir',str(root/sub),'--jobs',str(a.jobs),'--timeout-ms',str(a.timeout_ms)],check=True)
    gate(root,a.evidence_dir);return 0
if __name__=='__main__':raise SystemExit(main())
