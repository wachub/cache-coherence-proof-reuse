"""Counterexample-guided resource-mask extension for the isolated single-ack
policy variant of the actual control schema. No changes to main source.

Enumerate a declared finite vocabulary of Boolean token masks. A candidate
must (1) not create any token at equal queue credit, (2) make every zero-charge
step preserve the no-new-Need/selected-discharge obligations. Symbolic solver
checks, not training instances, select the refinement. Cardinality lifting
over the N valid indices supplies the extra resource budget.
"""
import argparse
from pathlib import Path
import json
import hashlib
import time
import extract as E
from extract import P,A,O,neg,eq,sel

MASKS=(('iv',),('ak',),('iv','ak'))

def mask(fields,state,i):
    return O(*(sel(state[f],i) for f in fields))

def queries(cert, fields, mutant=True):
    h,H=E.validate_shape(cert)
    X,XN=E.height_expr(E.ST,h), E.height_expr(E.STN,h)
    loss=f'(exists ((k Int)) {A(P.valid("k"),mask(fields,E.S,"k"),neg(mask(fields,E.SN,"k")))})'
    for name,kind,T in E.source_rules(mutant):
        both=A(E.PRE,E.VICTIM,E.I,T,E.PEND,E.PENDN,eq(E.Q,E.QN))
        flat=A(both,eq(X,XN),neg(loss))
        selected=A(eq('actor',kind),O(eq(kind,'0'),eq('j','u')))
        yield name+'/mask_noncreation',A(both,neg(mask(fields,E.S,'j')),mask(fields,E.SN,'j'))
        yield name+'/no_new_need_without_charge',A(flat,neg(E.NEED),E.NEEDN)
        yield name+'/selected_discharge_without_charge',A(flat,selected,E.NEED,E.NEEDN)

def test(run, cert, fields, prefix, mutant=True, expect=None):
    records=[]
    for name,g in queries(cert,fields,mutant):
        records.append(run.check(prefix+'/'+name,g,expect))
    return dict(mask=list(fields),policy='single_ack' if mutant else 'bulk_ack',
                proved=all(r['status']=='unsat' for r in records),
                checks=len(records),sat_failures=[r['name'] for r in records if r['status']=='sat'],
                unknown=[r['name'] for r in records if r['status']=='unknown'],
                seconds=sum(r['seconds'] for r in records))

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--certificate',required=True)
    p.add_argument('--output-dir',required=True);p.add_argument('--timeout-ms',type=int,default=12000)
    p.add_argument('--check-mask',choices=('iv','ak','iv+ak'))
    args=p.parse_args();cert=json.loads(Path(args.certificate).read_text())
    h,H=E.validate_shape(cert);run=E.Runner(args.output_dir,args.timeout_ms)
    # Revalidate the base certificate (including the common-clock arithmetic)
    # and every changed-rule premise other than the known original failure.
    E.checker(run,cert)
    E.checker(run,cert,mutant=True)
    base_pass=all(r['passed'] for r in run.records)
    if not base_pass: raise RuntimeError('base or changed-rule proof premise failed')
    masks=[tuple(args.check_mask.split('+'))] if args.check_mask else MASKS
    attempts=[];chosen=None
    for fields in masks:
        r=test(run,cert,fields,'search/'+'+'.join(fields))
        attempts.append(r);print(json.dumps(r),flush=True)
        if r['proved']:
            chosen=fields;break
    if chosen:
        # Reconstruct all obligations independently from selected fields;
        # not from previous successful search-query hashes.
        replay=test(run,cert,chosen,'recheck',expect='unsat')
        # Same resource mask can also be checked under original bulk policy.
        bulk=test(run,cert,chosen,'original_policy',mutant=False,expect='unsat')
        # Generic ghost arithmetic: z_T >= token cardinality t, delta loss
        # charged only when queue and height unchanged. Pointwise no-new and
        # existence of a disappearing token imply t' <= t-1 when charged.
        # When queue drops, at most N tokens are created.
        decl='\n'.join(f'(declare-const {v} Int)' for v in 'N H q q1 h h1 t t1 zq zh zt eQ eH eT'.split())
        premise=A('(>= N 1)','(>= H 0)','(<= 0 q1)','(<= q1 q)','(<= 0 h)','(<= h H)','(<= 0 h1)','(<= h1 H)',
                  '(<= 0 t)','(<= t N)','(<= 0 t1)','(<= t1 N)',
                  '(=> (= q1 q) (and (<= h1 h) (<= t1 t)))',
                  '(<= q zq)','(<= h zh)','(<= t zt)',
                  '(= eQ (ite (< q1 q) 1 0))','(= eH (ite (and (= q1 q) (< h1 h)) 1 0))',
                  '(= eT (ite (and (= q1 q) (= h1 h) (< t1 t)) 1 0))')
        a=run.check('arithmetic/ledger',A(premise,neg(A('(<= q1 (- zq eQ))',
           '(<= h1 (- (+ zh (* H eQ)) eH))','(<= t1 (- (+ zt (* N eQ)) eT))'))),'unsat',decl=decl)
        b=run.check('arithmetic/dual',A(premise,neg('(= (+ (* (+ H N 1) (- zq eQ)) (- (+ zh (* H eQ)) eH) (- (+ zt (* N eQ)) eT)) (- (+ (* (+ H N 1) zq) zh zt) (+ eQ eH eT)))')),'unsat',decl=decl)
        passed=replay['proved'] and bulk['proved'] and a['passed'] and b['passed']
    else:replay=bulk=None;passed=False
    report=dict(passed=passed,solver=run.version,source_sha256=E.source_hashes(),
                source_policy='isolated mutant of bulk_ack in extract.source_rules; not a source-code or clock change',
                phase_height=h,maximum_height=H,base_and_changed_rule_gates=base_pass,attempts=attempts,selected_mask=chosen,
                independent_recheck=replay,original_policy=bulk,
                normalized_dual=['H+N+1',1,1] if chosen else None,
                script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),checks=run.records)
    (run.path/'results.json').write_text(json.dumps(report,indent=2)+'\n')
    print('RESULT',json.dumps({k:v for k,v in report.items() if k!='checks'}),flush=True)
    return 0 if passed else 1
if __name__=='__main__':raise SystemExit(main())
