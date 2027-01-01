"""Fail-closed replay/coverage gate for frozen architectural memory refinement.

Checks exact regenerated SMT formulas and solver result records, not
independently checked UNSAT proof objects. The independent operational
reference and mathematical trace lifting are documented in
docs/FROZEN_MEMORY_REFINEMENT.md.
"""
import argparse,hashlib,json,re,subprocess,sys
from pathlib import Path
from collections import Counter
import verify_integrated_memory as V
import check_memory_reference as R

def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def check_stage(d,goals):
    s=json.loads((d/'summary.json').read_text())
    rows=s['results']; records={r['name']:r for r in rows}
    assert s['passed'] and len(records)==len(rows)==s['queries'],d
    observed={}
    for name,decl,formula,expected in goals:
        assert name not in observed,(d,name)
        r=records[name]; path=d/(name+'.smt2'); q=path.read_text()
        assert re.sub(r'^\(set-option :timeout \d+\)\n','',q,count=1)==decl+'\n(assert '+formula+')\n(check-sat)\n',(d,name,'formula')
        assert sha(path)==r['sha256'],(d,name,'digest')
        assert r['expected']==r['status']==path.with_suffix('.stdout').read_text().strip()==expected,(d,name,'status')
        assert r['passed'] and r['solver'],(d,name)
        observed[name]=r
    assert set(observed)==set(records),(d,'coverage')
    return s,observed
def gate(root,ind):
    binding=V.bindings(ind)
    # The preceding C26 committed evidence is frozen: never substitute a
    # same-sized proof report for the exact invariant induction result.
    assert binding=='dd29762701e57537c098911c06a1a6673b3a178af3c4686712cccde7fb905847',('unexpected C26 evidence',binding)
    c,checks=check_stage(root/'source',((n,V.DECL,g,e) for n,g,e in V.all_goals()))
    assert c['complete'] and c['induction_sha256']==binding
    assert c['source_sha256']==V.source_manifest() and c['proof_sha256']==V.proof_manifest()
    assert c['cases']==list(V.CAT) and len(V.CAT)==87
    _,controls=check_stage(root/'reference',R.goals())
    allrecords=[('source',k,r) for k,r in checks.items()]+[('reference',k,r) for k,r in controls.items()]
    # Every actual disjunct has its own domain, inductive CAS binding and
    # all six pointwise reference obligations. Event identity checked
    # whenever the abstract step has a memory operation or publication.
    coverage={}
    for label in V.CAT:
        k=['domain/'+label,'aux/'+label]+['ref/'+label+'/'+f for f in
            ('guard','architectural_state','size','address_sequence','value_sequence','memory')]
        ins,pub=V.classify(label)
        if pub or ins in ('store','load_buffer','load_memory','cas'):k.append('event/'+label)
        assert all(checks[n]['status']=='unsat' for n in k),label
        coverage[label]=len(k)
    cat=Counter(r['status'] for r in checks.values())
    ct=Counter(r['status'] for r in controls.values())
    summary=dict(passed=True,source_cases=len(coverage),source_obligations=len(checks),source_status_counts=dict(cat),
        source_symbolic_unsat=cat['unsat'],negative_controller_controls=sum(n.startswith('mutant/') for n in checks),
        reference_obligations=len(controls),reference_status_counts=dict(ct),
        macro_symbolic_checks=sum(n.startswith('macro/') for n in controls),
        finite_litmus_controls=sum(n.startswith('litmus/') for n in controls),
        case_coverage=coverage,uncovered_obligations=[],induction_sha256=binding,
        source_sha256=V.source_manifest(),
        proof_sha256={**V.proof_manifest(),**{k:sha(Path(__file__).parent/k) for k in
            ('check_memory_reference.py','integrated_memory_gate.py')}},
        solvers=sorted({r['solver'] for _,_,r in allrecords}),scope=c['scope'])
    (root/'memory-refinement-coverage.json').write_text(json.dumps(summary,indent=2)+'\n')
    with (root/'memory-refinement-index.tsv').open('w') as f:
        f.write('stage\tquery\tstatus\texpected\tsolver\tsha256\n')
        for stage,k,r in allrecords:f.write(f'{stage}\t{k}\t{r["status"]}\t{r["expected"]}\t{r["solver"]}\t{r["sha256"]}\n')
    print(json.dumps(summary,indent=2),flush=True)
def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--work-dir',type=Path,required=True)
    p.add_argument('--induction-evidence',type=Path,default=Path(__file__).resolve().parents[1]/'proofs/evidence/frozen-integrated-induction/integrated-coverage.json')
    p.add_argument('--jobs',type=int,default=5);p.add_argument('--timeout-ms',type=int,default=10000)
    p.add_argument('--check-existing',action='store_true');a=p.parse_args();root=a.work_dir.resolve();root.mkdir(parents=True,exist_ok=True)
    if not a.check_existing:
        here=Path(__file__).parent
        subprocess.run([sys.executable,str(here/'verify_integrated_memory.py'),'--output-dir',str(root/'source'),
            '--jobs',str(a.jobs),'--timeout-ms',str(a.timeout_ms),'--induction-evidence',str(a.induction_evidence.resolve())],check=True)
        subprocess.run([sys.executable,str(here/'check_memory_reference.py'),'--output-dir',str(root/'reference'),
            '--timeout-ms',str(max(15000,a.timeout_ms))],check=True)
    gate(root,a.induction_evidence.resolve());return 0
if __name__=='__main__':raise SystemExit(main())
