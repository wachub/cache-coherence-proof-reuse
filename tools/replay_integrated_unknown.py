"""Retry exactly the prior UNKNOWN SMT obligations with larger timeout."""
import argparse, concurrent.futures,json,re,time,hashlib
from pathlib import Path
from parameterized_progress import z3_eval
def check(task):
    src,dst,name,timeout=task
    p=Path(src)/(name+'.smt2')
    script=re.sub(r'\(set-option :timeout \d+\)',f'(set-option :timeout {timeout})',p.read_text(),count=1)
    t=Path(dst)/(name+'.smt2');t.parent.mkdir(parents=True,exist_ok=True);t.write_text(script)
    start=time.monotonic();s,v=z3_eval(script);t.with_suffix('.stdout').write_text(s+'\n')
    return dict(name=name,status=s,expected='unsat',passed=s=='unsat',seconds=round(time.monotonic()-start,5),sha256=hashlib.sha256(script.encode()).hexdigest(),solver=v)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--input-dir',required=True);p.add_argument('--output-dir',required=True);p.add_argument('--timeout-ms',type=int,default=30000);p.add_argument('--jobs',type=int,default=4);a=p.parse_args()
    pending=[r['name'] for r in json.loads((Path(a.input_dir)/'summary.json').read_text())['results'] if r['status']=='unknown']
    Path(a.output_dir).mkdir(parents=True,exist_ok=True)
    with concurrent.futures.ProcessPoolExecutor(max_workers=a.jobs) as pool:
        fs=[pool.submit(check,(a.input_dir,a.output_dir,n,a.timeout_ms)) for n in pending]
        results=[]
        for f in concurrent.futures.as_completed(fs):
            r=f.result();results.append(r);print(r,flush=True)
    (Path(a.output_dir)/'summary.json').write_text(json.dumps(dict(queries=len(results),passed=all(r['passed'] for r in results),results=results),indent=2)+'\n')
