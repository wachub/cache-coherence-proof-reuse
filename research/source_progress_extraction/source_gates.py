"""Reproduce the untouched line/bridge/multiline/clock proof gates.
Recheck UNKNOWN using the exact emitted query with only timeout changed.
The certificate checker does not trust these reports as proof objects."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import time

ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'tools'))
from parameterized_progress import z3_eval

MODULES={'line':'parameterized_line.py','refinement':'parameterized_refinement.py',
         'multiline':'parameterized_multiline.py'}
SOURCES=['parameterized_progress.py','parameterized_bridge.py',*MODULES.values()]

def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--output-dir',required=True);p.add_argument('--timeout-ms',type=int,default=8000)
    p.add_argument('--retry-ms',type=int,default=60000)
    p.add_argument('--collect-existing',action='store_true',help='collect already executed source suite in this output directory (provenance must be known), retry inconclusive queries')
    a=p.parse_args();out=Path(a.output_dir);out.mkdir(parents=True,exist_ok=True)
    records=[]
    for label,script in MODULES.items():
        dest=out/label
        if not a.collect_existing:
            with (out/(label+'.log')).open('w') as log:
                subprocess.run([sys.executable,str(ROOT/'tools'/script),'--output-dir',str(dest),
                                '--timeout-ms',str(a.timeout_ms)],cwd=ROOT,stdout=log,stderr=subprocess.STDOUT,check=False)
        report=json.loads((dest/'summary.json').read_text())
        for row in report['checks']:
            q=dest/(row['name']+'.smt2')
            script=q.read_text()
            initial=q.with_suffix('.stdout').read_text().strip()
            if initial!=row['status']:raise ValueError(f'output mismatch {q}')
            expected=row.get('expected','unsat')
            r=dict(module=label,name=row['name'],initial=initial,expected=expected,
                   initial_query_sha256=sha(q),initial_timeout_ms=a.timeout_ms,final=initial)
            if initial=='unknown':
                marker=f':timeout {a.timeout_ms}'
                if marker not in script:raise ValueError(f'timeout mismatch {q}')
                retry=script.replace(marker,f':timeout {a.retry_ms}',1)
                rq=out/'retry'/label/(row['name']+'.smt2');rq.parent.mkdir(parents=True,exist_ok=True);rq.write_text(retry)
                t=time.perf_counter();final,version=z3_eval(retry)
                rq.with_suffix('.stdout').write_text(final+'\n')
                r.update(final=final,retry_query_sha256=sha(rq),retry_timeout_ms=a.retry_ms,
                         retry_seconds=round(time.perf_counter()-t,6))
            r['passed']=r['final']==expected
            if not r['passed']:print('FAILED',label,row['name'],r['final'],flush=True)
            records.append(r)
    groups={}
    for r in records:
        v=groups.setdefault(r['module'],dict(checks=0,initial_unknown=0,final_unsat=0,final_sat=0,final_unknown=0,passed=True))
        v['checks']+=1;v['initial_unknown']+=r['initial']=='unknown';v['final_'+r['final']]+=1;v['passed'] &= r['passed']
    report=dict(passed=all(r['passed'] for r in records),solver=report['solver'],
       original_source_sha256={f'tools/{n}':sha(ROOT/'tools'/n) for n in SOURCES},
       collected_existing=a.collect_existing,groups=groups,checks=records)
    (out/'source_gates.json').write_text(json.dumps(report,separators=(',',':'))+'\n')
    print(json.dumps({k:v for k,v in report.items() if k!='checks'},indent=2),flush=True)
    return 0 if report['passed'] else 1
if __name__=='__main__':raise SystemExit(main())
