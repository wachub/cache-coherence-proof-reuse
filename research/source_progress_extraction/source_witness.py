"""Initialized actual version-token source witnesses (not just abstract ranks).
Uses raw line rules plus the multiline directory's bulk-ack priority.
These are transition traces, not bounded scheduler traces or RTL tests."""
import argparse
import json
from pathlib import Path
import extract as E
import parameterized_line as B
import parameterized_multiline as M
from extract import A,eq,neg

def witness(run,moesi):
    actions=[
      ('issue',0,1),('ask_rqR',0,0),('start_rqR',0,0),('grant_E',0,0),
      ('deliver_grS',0,0),('complete_read',0,0),('accept_gack',0,0),
      ('issue',1,1),('ask_rqR',1,0),('start_rqR',1,0),('recall_E_read',0,0),
      ('accept_wb_E',0,0),('grant_S',1,0),('deliver_grS',1,0),
      ('complete_read',1,0),('accept_gack',1,0),
      ('issue',0,2),('ask_rqW',0,0),('start_rqW',0,0),
      ('invalidate',1,0),('bulk_ack',0,0),('grant_M',0,0),
      ('deliver_grM',0,0),('complete_write',0,0),('accept_gack',0,0)]
    decl=['(declare-const N Int)','(declare-const moesi Bool)']
    for i in range(len(actions)+1):
        decl.extend(f'(declare-const {k}_{i} {typ})' for k,typ in B.F.items())
    initial=M.line_init()
    parts=['(= N 2)',eq('moesi','true' if moesi else 'false'),*(eq(k+'_0',v) for k,v in initial.items())]
    for i,(name,u,newop) in enumerate(actions):
        guard,patch=M.RULES[name]
        if name in M.DIR and name!='bulk_ack':guard=A(neg(M.RULES['bulk_ack'][0]),guard)
        step=A(guard,*(eq(k+'_n',patch.get(k,k)) for k in B.F))
        mapping={**{k:f'{k}_{i}' for k in B.F},**{k+'_n':f'{k}_{i+1}' for k in B.F},'u':str(u),'newop':str(newop)}
        parts.append(B.repl(step,mapping))
        parts.append(B.repl(B.invariant(),{k:f'{k}_{i}' for k in B.F}))
    k=len(actions)
    parts.append(B.repl(B.invariant(),{f:f'{f}_{k}' for f in B.F}))
    parts.extend([eq(f'latest_{k}','1'),eq(f'tx_{k}','(- 1)'),
                  eq(f'(select mode_{k} 0)','2'),eq(f'(select mode_{k} 1)','0'),
                  neg(f'(select busy_{k} 0)'),neg(f'(select busy_{k} 1)')])
    run.check(('moesi' if moesi else 'mesi')+'/read_share_invalidate_write',A(*parts),'sat',decl='\n'.join(decl),
              values=f'latest_{k} tx_{k} mode_{k} busy_{k} owner_{k}')

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--output-dir',required=True);p.add_argument('--timeout-ms',type=int,default=30000)
    a=p.parse_args();run=E.Runner(a.output_dir,a.timeout_ms)
    for moesi in (False,True):witness(run,moesi)
    report=dict(passed=all(r['passed'] for r in run.records),solver=run.version,checks=run.records)
    (run.path/'results.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2),flush=True)
    return 0 if report['passed'] else 1
if __name__=='__main__':raise SystemExit(main())
