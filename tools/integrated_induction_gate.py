"""Replay/check complete integrated induction, rejecting every uncovered case.

Proof composition is explicit: for a reduced plan obligation, all premises
follow from the global invariant (capacity validity supplies the guarded want
instances). For a directory step, a checked wiring implication supplies the
two actual preludes and backend step. Their affected-line induction and
unaffected-line projection equalities compose, with the CPU state unchanged
by the preludes. Neither a timeout nor an unproved case is accepted.
"""
import argparse, hashlib,json,re,subprocess,sys
from collections import Counter
from pathlib import Path
import verify_integrated_induction as V
import resolve_integrated_induction as R
import decompose_integrated_coherence as D

def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def load_stage(root,suffix,goals,decl):
    d=root/('integrated-'+suffix); data=json.loads((d/'summary.json').read_text())
    results={r['name']:r for r in data['results']}
    assert len(results)==len(data['results'])==data['queries'],suffix
    count=0
    for name,formula,expected in goals:
        r=results[name];p=d/(name+'.smt2');script=p.read_text()
        assert r['expected']==expected,suffix+'/'+name
        assert sha(p)==r['sha256'],suffix+'/'+name
        # Hash and regenerate the exact formula, not just the query label.
        assert re.sub(r'^\(set-option :timeout \d+\)\n','',script,count=1)==decl+'\n(assert '+formula+')\n(check-sat)\n',suffix+'/'+name
        assert p.with_suffix('.stdout').read_text().strip()==r['status'],suffix+'/'+name
        assert r['status'] in (expected,'unknown'),(suffix,name,r['status'],expected)
        assert r['passed']==(r['status']==expected),suffix+'/'+name
        count+=1
    assert count==len(results),suffix
    return results,data

def gate(root):
    decl=V.C.declarations(True)
    direct,original=load_stage(root,'induction',V.goals(),decl)
    source=Path(__file__).parent
    # A connector export introduced one extra final LF on the recorded
    # local snapshot. Accept only that exact, semantics-free difference;
    # formula regeneration above and below independently checks identity.
    normalized=[]
    for name,digest in original['source_sha256'].items():
        data=(source/name).read_bytes()
        if sha(source/name)!=digest:
            assert hashlib.sha256(data+b'\n').hexdigest()==digest,name
            normalized.append(name)
    pending=[k for k,r in direct.items() if r['status']=='unknown']
    retry,_=load_stage(root,'retry',((n,g,e) for n,g,e in V.goals() if n in pending),decl)
    reduced,_=load_stage(root,'reduced',R.tasks(pending),decl)
    decomposed,_=load_stage(root,'decomposed',D.goals(),decl)
    def passed(stage,name):return stage.get(name,{}).get('passed',False)
    # Check all three clauses composing the directory case, including the
    # line-frame proofs for both actual preludes and the final backend step.
    def decomposition(case):
        return all(passed(decomposed,n) for n in [
            'prelude/capacity/affected','prelude/eviction/affected',
            'prelude/capacity/unaffected_projection_frame',
            'prelude/eviction/unaffected_projection_frame',
            case+'/wiring',case+'/affected',case+'/unaffected_projection_frame'])
    coverage={}
    for name,r in direct.items():
        if r['passed']:coverage[name]='direct'
        elif passed(retry,name):coverage[name]='retry'
        elif name.endswith('/replacement_plan') and passed(reduced,name+'/reduced'):
            coverage[name]='reduced_plan'
        elif name.endswith('/coherence') and all(passed(reduced,name+'/'+s) for s in ('affected','unaffected')):
            coverage[name]='reduced_split'
        elif name.endswith('/coherence') and decomposition(name.rsplit('/',1)[0]):
            coverage[name]='directory_decomposition'
        else:coverage[name]='UNCLOSED'
    counts=Counter(coverage.values())
    report=dict(passed=not counts['UNCLOSED'],primary_obligations=len(coverage),
        initialization=sum(n.startswith('init/') and n!='init/nonvacuity' for n in coverage),
        preservation=sum(not n.startswith('init/') for n in coverage),nonvacuity=1,
        actual_scheduled_transition_cases=len(list(V.catalogue())),
        invariant_families=list(V.CORE)+list(V.LINE)+['clock'],
        coverage_counts=dict(counts),resolved_unknowns={n:coverage[n] for n in pending},
        stages={s:dict(queries=len(r),status_counts=dict(Counter(v['status'] for v in r.values()))) for s,r in
            [('induction',direct),('retry',retry),('reduced',reduced),('decomposed',decomposed)]},
        source_sha256={name:sha(source/name) for name in original['source_sha256']},
        tested_copy_source_sha256=original['source_sha256'],export_extra_final_lf=normalized,
        proof_sha256={name:sha(source/name) for name in ('verify_integrated_induction.py','replay_integrated_unknown.py','resolve_integrated_induction.py','decompose_integrated_coherence.py','integrated_induction_gate.py')},
        solver_versions=sorted({v['solver'] for r in (direct,retry,reduced,decomposed) for v in r.values()}))
    (root/'integrated-coverage.json').write_text(json.dumps(report,indent=2)+'\n')
    # Compact per-query certificate replay index; UNKNOWN attempts retained.
    with (root/'integrated-evidence.tsv').open('w') as f:
        f.write('stage\tquery\tstatus\texpected\tsha256\n')
        for s,r in [('induction',direct),('retry',retry),('reduced',reduced),('decomposed',decomposed)]:
            for n,v in sorted(r.items()):f.write(f'{s}\t{n}\t{v["status"]}\t{v["expected"]}\t{v["sha256"]}\n')
    print(json.dumps(report,indent=2))
    return report['passed']

def main():
    p=argparse.ArgumentParser();p.add_argument('--work-dir',type=Path,required=True);p.add_argument('--check-existing',action='store_true')
    p.add_argument('--jobs',type=int,default=4);p.add_argument('--direct-timeout-ms',type=int,default=2500);p.add_argument('--retry-timeout-ms',type=int,default=30000);p.add_argument('--reduced-timeout-ms',type=int,default=18000);p.add_argument('--decomposed-timeout-ms',type=int,default=12000)
    a=p.parse_args(); root=a.work_dir.resolve();root.mkdir(parents=True,exist_ok=True)
    if not a.check_existing:
        src=Path(__file__).parent
        stages=[('verify_integrated_induction.py','induction',a.direct_timeout_ms,[]),
                ('replay_integrated_unknown.py','retry',a.retry_timeout_ms,['--input-dir',str(root/'integrated-induction')]),
                ('resolve_integrated_induction.py','reduced',a.reduced_timeout_ms,['--input-dir',str(root/'integrated-induction')]),
                ('decompose_integrated_coherence.py','decomposed',a.decomposed_timeout_ms,[])]
        for script,suffix,timeout,extra in stages:
            cp=subprocess.run([sys.executable,str(src/script),'--output-dir',str(root/('integrated-'+suffix)),'--timeout-ms',str(timeout),'--jobs',str(a.jobs),*extra],check=False)
            # The first stage returns 1 for an UNKNOWN; gate() evaluates
            # coverage and rejects all unexpected SAT or missing results.
            if cp.returncode not in (0,1) or not (root/('integrated-'+suffix)/'summary.json').exists():
                raise SystemExit(f'failed stage: {suffix}')
    return 0 if gate(root) else 1
if __name__=='__main__':raise SystemExit(main())
