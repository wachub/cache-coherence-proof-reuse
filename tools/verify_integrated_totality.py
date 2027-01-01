"""Constructive actor-totality gate on the exact scheduled capacity relation.

Acyclic assignments are existential successor witnesses, extracted from actual
transition disjuncts. The remaining pre-guards are checked for coverage and
the post-dependent constraints are discharged under the chosen assignments.
"""
import argparse, concurrent.futures, hashlib, json, re
from pathlib import Path
import verify_integrated_induction as V
from verify_integrated_induction import C,X,R,E,S,W,H,M,B,A,O,neg,eq,imp,valid

def parse(s):
    root=[]; stack=[root]
    for a in re.findall(r'\(|\)|[^\s()]+',s):
        if a=='(':
            q=[];stack[-1].append(q);stack.append(q)
        elif a==')': stack.pop()
        else:stack[-1].append(a)
    assert len(root)==1 and len(stack)==1
    return root[0]
def fmt(t): return '('+' '.join(map(fmt,t))+')' if isinstance(t,list) else t
def flat(t):
    if isinstance(t,list) and t and t[0]=='and':
        for a in t[1:]:yield from flat(a)
    else:yield t
def free(t):
    if not isinstance(t,list):return {t}
    if t and t[0] in ('forall','exists','lambda'):
        return free(t[2])-{n for n,_ in t[1]}
    return set().union(*(free(a) for a in t)) if t else set()
def subst(t,m):
    # Capture-safe for our witness expressions. Alpha-rename on collision.
    if not isinstance(t,list):return m.get(t,t)
    if t and t[0] in ('forall','exists','lambda'):
        bind=t[1];keys={n for n,_ in bind};body=t[2]
        mm={k:v for k,v in m.items() if k not in keys and k in free(body)}
        avoid=set().union(*(free(v) for v in mm.values())) if mm else set()
        renamed=[]
        for n,typ in bind:
            if n in avoid:
                nn='proof_bound_'+n
                while nn in free(body)|avoid|keys:nn+='x'
                body=subst(body,{n:nn});renamed.append([nn,typ])
            else:renamed.append([n,typ])
        return [t[0],renamed,subst(body,mm)]
    return [subst(a,m) for a in t]
def inst(s,m):return fmt(subst(parse(s),{k:parse(v) for k,v in m.items()}))

DECL=C.declarations(True)
TYPES=dict(re.findall(r'^\(declare-const (\S+) (.+)\)$',DECL,re.M))
MID=set(C.MID.values())|set(E.MID.values())
OUTPUT={k for k in TYPES if k.endswith(('_n','_mark','_raw'))}|MID
STATE_NEXT={k for k in TYPES if k.endswith('_n')}
assert STATE_NEXT=={k+"_n" for fields in (M.F,W.WF,W.CT,C.CF,R.RF,X.XF,E.EF,S.SF,V.C.I.IF,{"hv":H.HT}) for k in fields}
CAT=dict(V.catalogue())
assert C.transition()==O(*CAT.values())
NORMAL={label:(name,v) for label,name,v in C.normal_cases()}

def certificate(label):
    t=CAT[label]
    extra='true'
    if label in NORMAL:
        name,v=NORMAL[label]
        if name in V.C.I.CPU_NAMES:
            extra=R.patchrel(R.advance() if v[3]!='stutter' else {})
    elif label in ('spec_ask_rqR','spec_cpu_idle'):
        extra=R.patchrel({})
    ass={}
    for atom in flat(parse(A(t,extra))):
        if isinstance(atom,list) and len(atom)==3 and atom[0]=='=' and isinstance(atom[1],str) and atom[1] in OUTPUT:
            k=atom[1]
            assert k not in ass or ass[k]==atom[2],(label,k)
            ass[k]=atom[2]
    used=free(parse(t))&OUTPUT
    assert used<=ass.keys(),(label,used-ass.keys())
    assert STATE_NEXT<=ass.keys(),(label,STATE_NEXT-ass.keys())
    deps={k:free(v)&OUTPUT for k,v in ass.items()}
    assert all(d<=ass.keys() for d in deps.values()),label
    seen=set()
    while len(seen)<len(ass):
        add={k for k in ass.keys()-seen if deps[k]<=seen}
        assert add,(label,'cyclic successor witness')
        seen|=add
    guards=[];residual=[]
    for atom in flat(parse(t)):
        if atom=='true':continue
        if isinstance(atom,list) and len(atom)==3 and atom[0]=='=' and isinstance(atom[1],str) and atom[1] in ass and ass[atom[1]]==atom[2]:continue
        if not free(atom)&(OUTPUT-MID):
            guards.append(fmt(atom))
        else:residual.append(fmt(atom))
    # Directory prelude equations are staged witness definitions, not guards.
    assert not (free(parse(A(*guards)))&(OUTPUT-MID)),label
    return ass,deps,A(*guards),residual

CERT={label:certificate(label) for label in CAT}

def witness(ass,deps,needs):
    needs=set(needs)&ass.keys()
    while True:
        nxt=needs|set().union(*(deps[k] for k in needs))
        if nxt==needs:break
        needs=nxt
    return A(*(eq(k,fmt(ass[k])) for k in sorted(needs)))

def static():
    return A(*(f'(>= {p} 1)' for p in ('N','L','D','Q','R','C','P','G')),'(>= K 0)',S.program_context())
def corectx():
    return A(static(),valid('u'),*(f('u') for f in V.CORE.values()),
        M.at(B.invariant(),W.target()),
        eq('kind','2'),eq('actor_line','0'),eq('actor_core','u'),eq('actor_h','0'),neg(W.seen('2','0','u','0')))
def remote_ctx(k):
    return A(static(),M.line('x'),eq('kind',str(k)),eq('actor_line','x'),
             eq('actor_core','u' if k==1 else '0'),eq('actor_h','h' if k==3 else '0'),
             valid('u') if k==1 else H.link('h') if k==3 else 'true',
             neg(W.seen(str(k),'x','u' if k==1 else '0','h' if k==3 else '0')))

def variants(name):
    return [label for label,(n,v) in NORMAL.items() if n==name]
# Input choices are terms of the old state. For ordinary CPU variants, the
# ext offer is precisely the one produced by the mini-ISA (or absent).
def mapping(label,**extra):
    v=NORMAL[label][1] if label in NORMAL else None
    m={'x':W.target(),'newop':'0','idx':'0','input_addr':V.C.I.v('addr'),
       'input_data':V.C.I.v('data'),'input_expected':V.C.I.v('expected'),
       'ext_valid':'true' if v and v[0]=='offer' else 'false',
       'ext_kind':S.op(),'ext_addr':S.addr(),'ext_data':S.data(),'ext_expected':S.expected(),
       'want_line':'0','exec_j':'0','prod_a':'(- 1)','prod_b':'(- 1)'}
    m.update(extra);return m

def guards(labels,**extra):
    return O(*(inst(CERT[label][2],mapping(label,**extra)) for label in labels))
def ordinary(name,**extra):return guards(variants(name),**extra)
def one(label,**extra):return guards([label],**extra)
def bguard(name):return inst(M.global_rule(name)[0],{'x':W.target()})
def cpu_groups():
    wait=C.c('wait'); active=X.sp('active'); busy=W.b(); ready=V.C.I.ready()
    idle=A(neg(wait),neg(active),neg(busy));running=A(neg(wait),neg(active),busy)
    # Cases where the architectural CPU has outstanding backend work.
    for backend,name in [('ask_rqR','backend_ask_rqR'),('ask_rqW','backend_ask_rqW'),
        ('complete_read','load_complete')]:
        yield 'busy/'+name,A(running,bguard(backend)),ordinary(name)
    yield 'busy/store_publish',A(running,bguard('complete_write'),eq(W.op(),'2')),ordinary('store_publish')
    compare=inst(W.comparison(),{'x':W.target()})
    yield 'busy/cas_success',A(running,bguard('complete_write'),eq(W.op(),'3'),compare),ordinary('cas_success')
    yield 'busy/cas_failure',A(running,bguard('complete_cas_fail'),neg(compare)),ordinary('cas_failure')
    yield 'busy/idle',A(running,bguard('cpu_idle')),ordinary('frontend_idle')
    # When a real speculative miss occupies the CPU, only its read/idle
    # choices are used. A new optional speculative issue need not be chosen.
    for n in ('ask_rqR','complete_read','cpu_idle'):
        yield 'spec_active/'+n,A(active,bguard(n)),one('spec_'+n)
    # Ready ordinary offers. Use the finite-prefix youngest-match lemma
    # below to choose an index when the load can forward.
    a=V.C.I.v('addr')
    for k,name in [(2,'enqueue'),(4,'fence')]:
        yield 'idle/'+name,A(idle,ready,eq(V.C.I.v('kind'),str(k))),ordinary(name)
    yield 'idle/forward_load',A(idle,ready,eq(V.C.I.v('kind'),'1'),W.youngest('probe',a)),ordinary('forward_load',idx='probe')
    for k,name,opcode,target,condition,idx in [
        ('load','load_issue','1',a,A(ready,eq(V.C.I.v('kind'),'1'),W.no_match(a)),'0'),
        ('cas','cas_issue','3',a,A(ready,eq(V.C.I.v('kind'),'3')),'0'),
        ('drain','drain_issue','2',W.at('addr','0'),A(neg(ready),f'(> {W.f("len")} 0)'),'0')]:
        yield 'idle/'+k+'/issue',A(idle,condition,neg(C.conflict(target))),ordinary(name,x=target,newop=opcode,idx=idx)
        yield 'idle/'+k+'/start_wait',A(idle,condition,C.conflict(target)),one('start_wait_'+name,want_line=target,newop=opcode,idx=idx)
    yield 'idle/frontend_idle',A(idle,neg(ready),eq(W.f('len'),'0')),ordinary('frontend_idle')
    yield 'replacement/wait',A(wait,C.conflict(C.c('want'))),one('wait')
    for name,k in C.KINDS.items():
        m=dict(x=C.c('want'),newop='2' if name=='drain_issue' else '3' if name=='cas_issue' else '1',
               idx=C.c('idx'),exec_j=C.c('idx'),prod_a=C.c('pa'),prod_b=C.c('pb'))
        g=one('spec_issue',**m) if name=='spec_issue' else ordinary(name,**m)
        yield 'replacement/'+name,A(wait,neg(C.conflict(C.c('want'))),eq(C.c('kind'),str(k))),g

def goals():
    # All actual case witnesses. The only guards mentioning successor fields
    # without defining them are the ROB choice/advance clauses.
    for label,(ass,deps,g,residual) in CERT.items():
        for j,r in enumerate(residual):
            w=witness(ass,deps,free(parse(r)))
            yield 'witness/'+label+'/'+str(j),A(g,w,neg(r)),'unsat'
    # For the directory case, both prelude definitions are shared independent
    # of the chosen recipient. Verify exact identity and acyclic construction.
    directories=[n for n in CAT if n in NORMAL and E.isdir(NORMAL[n][0])]
    pre= A(C.prelude(),C.atmid(E.prelude()))
    first=CERT[directories[0]][0]
    for label in directories:
        ass=CERT[label][0]
        assert all(first[k]==ass[k] for k in MID),(label,'directory prelude mismatch')
        assert all('u' not in free(ass[k]) for k in MID),(label,'recipient-dependent prelude')
    # Existential directory recipient selection under actual nested
    # intermediate guards. The two prelude arrays have constructive witnesses.
    # Avoid asking the solver to eliminate existential quantification over
    # nested array/lambda terms. The actual backend supplies this partition
    # by definition: any_dir is the existential disjunction of every active
    # directory guard; dir_idle is its exact negation. Check source equality
    # and each implication into the guard of the actual outer case.
    assert set(W.CASES[NORMAL[n][0]][0] for n in directories)==set(M.DIR)|{'dir_idle'}
    active_guards=[E.atmid(M.local_guard(n,'x')) for n in M.DIR]
    any_dir=E.atmid(M.any_dir('x'))
    assert parse(any_dir)==parse(M.exists('who',valid('who'),inst(O(*active_guards),{'u':'who'})))
    assert parse(E.atmid(M.local_idle('dir_idle','x')))==parse(neg(any_dir))
    # Precisely the same definitions were extracted as successor assignments.
    for atom in flat(parse(pre)):
        assert atom[0]=='=' and atom[1] in MID and first[atom[1]]==atom[2]
    assert {atom[1] for atom in flat(parse(pre))}==MID
    for label in directories:
        base=W.CASES[NORMAL[label][0]][0]
        local=E.atmid(M.global_rule(base)[0])
        yield 'coverage/directory/'+label,A(remote_ctx(0),valid('u'),local,neg(CERT[label][2])),'unsat'
    # Nonempty core domain provides an arbitrary valid recipient for idle.
    yield 'coverage/directory/idle_recipient_zero',A(static(),neg(valid('0'))),'unsat'
    # Network and flush witnesses have no hidden input choices.
    nets=[n for n in CAT if n in NORMAL and W.actor_for(W.CASES[NORMAL[n][0]][0])[0]=='1']
    yield 'coverage/network',A(remote_ctx(1),neg(O(*(CERT[n][2] for n in nets)))),'unsat'
    yield 'coverage/hierarchy',A(remote_ctx(3),neg(inst(CERT['flush'][2],{'u':'0'}))),'unsat'
    # Every invariant mask has a legal unseen actor.
    yield 'coverage/unseen_actor',A(static(),V.clock_inv(),neg('(exists ((kk Int) (ll Int) (cc Int) (hh Int)) '+A(W.actor_valid('kk','ll','cc','hh'),neg(W.seen('kk','ll','cc','hh')))+')')),'unsat'
    groups=list(cpu_groups())
    for name,p,g in groups:
        yield 'coverage/cpu/'+name,A(corectx(),p,neg(g)),'unsat'
    # The matching load index exists in the finite live store-buffer prefix.
    # SMT-check base and step; mathematical induction on the finite prefix
    # length justifies adding the existential alternative in the partition.
    # Generate the prefix predicates from the exact source no_match and
    # youngest formulas, replacing only the live-length term with k.
    addr=V.C.I.v('addr')
    len_term=parse(W.f('len'))
    def prefix(form,k):
        def visit(t):
            if t==len_term:return parse(k)
            if isinstance(t,list):return [visit(v) for v in t]
            return t
        return fmt(visit(parse(form)))
    none=lambda k:prefix(W.no_match(addr),k)
    last=lambda j,k:prefix(W.youngest(j,addr),k)
    assert none(W.f('len'))==fmt(parse(W.no_match(addr)))
    assert last('idx',W.f('len'))==fmt(parse(W.youngest('idx',addr)))
    k='probe';kp='(+ probe 1)';match=eq(W.at('addr',k),addr)
    yield 'finite_prefix/base',A(static(),valid('u'),neg(none('0'))),'unsat'
    yield 'finite_prefix/new_match',A(static(),valid('u'),f'(<= 0 {k})',match,neg(last(k,kp))),'unsat'
    yield 'finite_prefix/preserve_match',A(static(),valid('u'),f'(<= 0 {k})',last('idx',k),neg(match),neg(last('idx',kp))),'unsat'
    yield 'finite_prefix/preserve_no_match',A(static(),valid('u'),f'(<= 0 {k})',none(k),neg(match),neg(none(kp))),'unsat'
    forward='idle/forward_load'
    parts=[p for n,p,_ in groups if n!=forward]
    p=next(p for n,p,_ in groups if n==forward)
    parts.append(M.exists('candidate_slot','true',inst(p,{'probe':'candidate_slot'})))
    # Add the checked finite-prefix consequence: no match or a youngest match.
    total_match=O(W.no_match(V.C.I.v('addr')),M.exists('candidate_slot','true',W.youngest('candidate_slot',V.C.I.v('addr'))))
    # Validity of target is available from corectx(); for held-grant availability
    # check the partition against the actual local backend guards.
    yield 'coverage/cpu_partition',A(corectx(),total_match,neg(O(*parts))),'unsat'
    # Concrete reachable witness: initialize a one-core machine whose
    # first instruction is HALT and execute the actual CPU transition.
    # This witness is not a restriction on any universal proof above.
    init=A(static(),C.full_initial(),*(eq(k,'1') for k in ('N','L','D','Q','R','C','P','G')),eq('K','0'),
           eq('u','0'),eq('x','0'),eq('c','0'),eq('ell','0'),eq(S.op(),'8'),
           neg('ext_valid'),eq('kind','2'),eq('actor_line','0'),eq('actor_core','0'),eq('actor_h','0'))
    yield 'witness_control/actual_initial_halt',A(init,CAT['frontend_idle/halt']),'sat'
    yield 'witness_control/original_idle_guard',A(init,neg(ordinary('frontend_idle'))),'unsat'
    # A deliberate proof-only catalogue mutant removes the necessary HALT
    # variant of frontend_idle on the initial CPU path. The guard-coverage
    # counterexample must be SAT (no model source is changed).
    yield 'witness_control/omitted_halt_guard',A(init,neg(guards([n for n in variants('frontend_idle') if n!='frontend_idle/halt']))),'sat'

def induction_binding(path):
    d=json.loads(path.read_text())
    assert d['passed'] and d['primary_obligations']==969 and d['preservation']==957 and d['initialization']==11
    assert d['actual_scheduled_transition_cases']==len(CAT)
    assert d['invariant_families']==list(V.CORE)+list(V.LINE)+['clock']
    assert not d['coverage_counts'].get('UNCLOSED',0)
    for name,digest in d['source_sha256'].items():
        assert hashlib.sha256((Path(__file__).parent/name).read_bytes()).hexdigest()==digest,name
    return hashlib.sha256(path.read_bytes()).hexdigest()

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--output-dir',type=Path,required=True);ap.add_argument('--timeout-ms',type=int,default=6000);ap.add_argument('--jobs',type=int,default=4);ap.add_argument('--filter',default='');ap.add_argument('--induction-evidence',type=Path,default=Path(__file__).resolve().parents[1]/'proofs/evidence/frozen-integrated-induction/integrated-coverage.json');a=ap.parse_args()
    binding=induction_binding(a.induction_evidence);d=a.output_dir;d.mkdir(parents=True,exist_ok=True)
    j=[(n,g,e,DECL,str(d),a.timeout_ms) for n,g,e in goals() if re.search(a.filter,n)]
    print('cases',len(CAT),'queries',len(j),'witnesses',sum(bool(v[3]) for v in CERT.values()),flush=True)
    results=[]
    with concurrent.futures.ProcessPoolExecutor(max_workers=a.jobs) as pool:
        for r in pool.map(V.run_one,j,chunksize=1):
            results.append(r)
            if not r['passed'] or len(results)%20==0:print(r,flush=True)
    summary=dict(passed=not a.filter and all(r['passed'] for r in results),complete=not bool(a.filter),induction_evidence_sha256=binding,queries=len(results),status_counts={s:sum(r['status']==s for r in results) for s in set(r['status'] for r in results)},results=results,
     actual_cases=list(CAT),acyclic_witnesses=len(CERT),proof_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),scope='per-unseen-actor constructive totality of actual outer scheduled capacity model',source_sha256={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(Path(__file__).parent.glob('parameterized_*.py'))})
    (d/'summary.json').write_text(json.dumps(summary,indent=2)+'\n')
    print({k:summary[k] for k in ('passed','queries','status_counts')},flush=True)
    return 0 if summary['passed'] else 1
if __name__=='__main__':raise SystemExit(main())
