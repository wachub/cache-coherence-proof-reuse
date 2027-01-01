"""Fail-closed coverage gate for the frozen architectural progress proof.

Mathematical lifting is documented in FROZEN_BOUNDED_PROGRESS.md. This checks
the solver premises, exact query identity, source bindings and every required
direct or alternative proof route. It is not an independent Z3 proof checker.
"""
import argparse,hashlib,json,re,subprocess,sys
from pathlib import Path
from collections import Counter
import verify_integrated_progress as G
import progress_resolution as S
import progress_budget as B
import verify_integrated_totality as T
import parameterized_progress as P
import parameterized_eviction_service as E

def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def body(s):return re.sub(r'^\(set-option :timeout \d+\)\n','',s,count=1)
def expected_query(decl,g):return decl+'\n(assert '+g+')\n(check-sat)\n'
def read_summary(d):
    s=json.loads((d/'summary.json').read_text());rs=s.get('results',s.get('checks'))
    assert isinstance(rs,list) and len({r['name'] for r in rs})==len(rs),d
    return s,{r['name']:r for r in rs}
def match(d,r,name,decl,g,expected):
    p=d/(name+'.smt2')
    if not p.exists() or not r:return False
    if body(p.read_text())!=expected_query(decl,g):return False
    assert r['expected']==expected and sha(p)==r['sha256'],(d,name)
    assert p.with_suffix('.stdout').read_text().strip()==r['status'],(d,name)
    return True
def stage(root,n,goals,decl):
    d=root/n;s,rs=read_summary(d);records=[]
    for name,g,e in goals:
        assert match(d,rs.get(name),name,decl,g,e),(n,name)
        assert rs[name]['status']==e,(n,name,rs[name]['status'])
        records.append(rs[name])
    assert len(records)==len(rs),n
    return records
def source_binding(ind,total):
    prev=T.induction_binding(ind)
    t=json.loads(total.read_text())
    assert t['passed'] and t['complete'] and t['acyclic_witnesses']==87
    assert t['induction_evidence_sha256']==prev and t['queries']==108
    for name,digest in t['source_sha256'].items():assert sha(Path(__file__).parent/name)==digest,name
    assert sha(Path(T.__file__))==t['proof_sha256']
    return {'induction_sha256':prev,'totality_sha256':sha(total)}
def gate(root,ind,total,dirs):
    bindings=source_binding(ind,total)
    resolution=stage(root,'progress-resolution-final',list(S.goals())+list(S.tally_bridge_goals()),G.DECL)
    budget=stage(root,'progress-budget',B.goals(),B.DECL)
    resolved={r['name'] for r in resolution}
    cover={};rows=[]
    inputs=[(root/n,read_summary(root/n)[1]) for n in dirs]
    source=Path(__file__).parent
    for n in dirs:
        src=json.loads((root/n/'summary.json').read_text())['source_sha256']
        assert all(sha(source/k)==v for k,v in src.items()),n
    for name,g,e in G.goals():
        attempts=[(d,r[name]) for d,r in inputs if name in r and match(d,r[name],name,G.DECL,g,e)]
        assert attempts,('no exact query record',name)
        assert all(r['status'] in ('unsat','unknown') for d,r in attempts),(name,attempts)
        direct=next(((d,r) for d,r in attempts if r['status']==e),None)
        if direct:
            cover[name]='direct';d,r=direct;rows.append((name,'direct',d.name,r['sha256']))
            continue
        if name=='publication/rank_range':
            route={'publication_scalar/source_bounds','publication_scalar/range'}
        elif name.startswith('publication/store_publish') and name.rsplit('/',1)[1] in ('tracked_identity','rank_preservation'):
            label=name[len('publication/'):].rsplit('/',1)[0]
            route={'store_wiring/'+label,'store_effect/live_slot'}
            if name.endswith('/tracked_identity'):
                route|={f'store_effect/{side}/{part}' for side in ('self','remote') for part in ('position','tag','address','data')}
            else:
                route|={'store_effect/self/skip_update','store_effect/remote/skip_update','publication_scalar/source_bounds',
                        'publication_scalar/decrease/head','publication_scalar/decrease/older','publication_scalar/decrease/younger'}
        else:route=set()
        assert route and route<=resolved,('unclosed primary obligation',name,route-resolved)
        cover[name]='decomposed';rows.append((name,'decomposed','progress-resolution-final',','.join(sorted(route))))
    # Fresh abstract pending-rank proof and residual active-transaction
    # proof, generated from the unchanged source. Validate exact queries.
    pdir=root/'progress-abstract';ps,pr=read_summary(pdir)
    for n,(g,e) in P.goals().items():
        f=pdir/(n+'.smt2'); assert body(f.read_text())==expected_query(P.declarations(),g)
        assert pr[n]['status']==e and f.with_suffix('.stdout').read_text().strip()==e
    assert len(pr)==len(P.goals())
    edir=root/'progress-active';es,er=read_summary(edir)
    for n,(g,e) in E.active_goals().items():
        f=edir/(n+'.smt2');assert body(f.read_text())==expected_query(P.declarations(),g)
        assert er[n]['status']==e and f.with_suffix('.stdout').read_text().strip()==e
    assert es['passed']
    # The local dir_idle bridge is checked from the frozen generator.
    # Its only fresh UNKNOWN was replayed with just a timeout change.
    fdir=root/'progress-refinement';fs,fr=read_summary(fdir);replays=[]
    for n,r in fr.items():
        f=fdir/(n+'.smt2')
        assert f.with_suffix('.stdout').read_text().strip()==r['status']
        if not r['passed']:
            assert n=='dir_idle' and r['status']=='unknown'
            replay=fdir/(n+'-retry.smt2')
            assert body(f.read_text())==body(replay.read_text())
            assert replay.with_suffix('.stdout').read_text().strip()=='unsat'
            replays.append({'name':n,'query_sha256':sha(replay),'status':'unsat'})
        else:assert r['status']=='unsat'
    assert len(fr)==35
    counts=Counter(cover.values())
    report=dict(passed=True,scope='source-bound solver premises and checked arithmetic for mathematically assembled architectural head retirement/trap and tagged coherent store publication bounds',primary_obligations=len(cover),
      coverage_counts=dict(counts),direct_unknown_resolved={n:cover[n] for n in cover if cover[n]!='direct'},case_count=len(G.CAT),resolution_queries=len(resolution),arithmetic_queries=len(budget),
      abstract_rank_queries=len(pr),active_eviction_module_queries=len(er),active_rank_queries=len(E.active_goals()),refinement_queries=len(fr),refinement_replays=replays,
      preceding_proofs=bindings,source_sha256={p.name:sha(p) for p in sorted(source.glob('parameterized_*.py'))},
      proof_sha256={n:sha(source/n) for n in ('verify_integrated_progress.py','progress_resolution.py','progress_budget.py','integrated_progress_gate.py')},
      bound_rounds={'backend_busy':'8N+13','replacement_wait':'13','architectural_head':'(Q+3)(8N+13)+17Q+75','next_publication_nonempty':'24N+110','live_store_ticket':'Q(K+1)(24N+110)'},round_ticks='N+L+NL+LD')
    (root/'bounded-progress-coverage.json').write_text(json.dumps(report,indent=2)+'\n')
    with (root/'bounded-progress-index.tsv').open('w') as f:
        f.write('primary_goal\tproof_route\trun\tquery_sha256_or_lemma_names\n')
        for row in rows:f.write('\t'.join(row)+'\n')
    print(json.dumps(report,indent=2));return 0

def main():
    p=argparse.ArgumentParser();p.add_argument('--work-dir',type=Path,required=True)
    p.add_argument('--induction-evidence',type=Path,default=Path(__file__).resolve().parents[1]/'proofs/evidence/frozen-integrated-induction/integrated-coverage.json')
    p.add_argument('--totality-evidence',type=Path,default=Path(__file__).resolve().parents[1]/'proofs/evidence/frozen-integrated-induction/constructive-totality.json')
    p.add_argument('--check-existing',action='store_true');p.add_argument('--jobs',type=int,default=5);p.add_argument('--timeout-ms',type=int,default=10000)
    a=p.parse_args();root=a.work_dir.resolve();root.mkdir(parents=True,exist_ok=True)
    if a.check_existing:
        dirs=['progress-all'] if (root/'progress-all'/'summary.json').exists() else ['progress-bridge-final','progress-episode','progress-episode2','progress-head-id','progress-enqueue-final','progress-publication','progress-clock']
    else:
        dirs=['progress-all'];src=Path(__file__).parent
        def run(script,d,extra=(),timeout=None):
            cp=subprocess.run([sys.executable,str(src/script),'--output-dir',str(root/d),'--timeout-ms',str(timeout or a.timeout_ms),*extra])
            assert cp.returncode in (0,1) and (root/d/'summary.json').exists(),d
        run('verify_integrated_progress.py','progress-all',('--jobs',str(a.jobs)))
        run('progress_resolution.py','progress-resolution-final',('--jobs',str(a.jobs)))
        run('progress_budget.py','progress-budget')
        run('parameterized_progress.py','progress-abstract')
        run('parameterized_eviction_service.py','progress-active')
        run('parameterized_refinement.py','progress-refinement')
        f=root/'progress-refinement'/'dir_idle.smt2'
        if f.with_suffix('.stdout').read_text().strip()=='unknown':
            q=re.sub(r'^\(set-option :timeout \d+\)','(set-option :timeout 60000)',f.read_text(),count=1)
            replay=f.with_name('dir_idle-retry.smt2');replay.write_text(q)
            status,_=P.z3_eval(q);replay.with_suffix('.stdout').write_text(status+'\n')
    return gate(root,a.induction_evidence,a.totality_evidence,dirs)
if __name__=='__main__':raise SystemExit(main())
