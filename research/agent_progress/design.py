"""Fail-closed, machine-readable design gate over existing C22-C24 proofs.

No production controller changes. Python 3.12 + libz3.so.4.
The German mode consumes an independently obtained, exact pinned source file.
"""
import argparse
from collections import Counter, deque
import ctypes
import hashlib
import json
from pathlib import Path
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "research/german_benchmark"))
sys.path.insert(0, str(ROOT / "research/source_progress_extraction"))
sys.path.insert(0, str(ROOT / "research/phase_service_composition"))
import benchmark as B
import certificate as C
import extract as E
import check as PH
from parameterized_progress import A, O, eq, neg, imp, valid, z3_eval

SCHEMA = "coherence-design-gate/v1"
SOURCE_GATE_DIGEST = "2d2c69b0a1e8d9f3ba22e0efc7edcffcfae3b655d0c72d39fadbdc9d8c86682a"
# The exact known-good historical source premise artifact is not a user input.
PROJECT = ROOT / "research/source_progress_extraction"
GERMAN = ROOT / "research/german_benchmark"
PHASE = ROOT / "research/phase_service_composition"
DECL = "\n".join([f"(declare-const {s} {ty})" for s,ty in zip(C.S,C.TYPES)]
                 + [f"(declare-const {s} Int)" for s in ("N","u","k","c","rr")])
def sha(data): return hashlib.sha256(data).hexdigest()
def canonical(x): return json.dumps(x,sort_keys=True,separators=(",",":")).encode()
def write(path,x): path.write_text(json.dumps(x,indent=2,sort_keys=True)+"\n")
def source_hash(path): return sha(Path(path).read_bytes())

class QueryCache:
    """Only actual, conclusive UNSAT in this process. No persistent verdict import."""
    def __init__(self,timeout,path):
        self.timeout=timeout;self.path=Path(path);self.path.mkdir(parents=True,exist_ok=True)
        self.unsat={};self.calls=0
        lib=ctypes.CDLL("libz3.so.4");lib.Z3_get_full_version.restype=ctypes.c_char_p
        self.version=lib.Z3_get_full_version().decode()
    def check(self,name,goal,expected="unsat",decl=DECL,force=False,values=None):
        script=f"(set-option :timeout {self.timeout})\n(set-option :smt.random_seed 0)\n{decl}\n(assert {goal})\n(check-sat)\n"
        key=sha(script.encode());p=self.path/(key+".smt2");p.write_text(script)
        t=time.perf_counter()
        reused=not force and expected=="unsat" and key in self.unsat and self.unsat[key]["version"]==self.version
        if reused:
            status="unsat";origin=self.unsat[key]["name"]
        else:
            status,version=z3_eval(script);self.calls+=1
            if version!=self.version or status not in ("unsat","sat","unknown"):raise RuntimeError((name,status,version))
            origin=None
            if status=="unsat":self.unsat[key]={"name":name,"version":version}
        out=dict(name=name,expected=expected,status=status,passed=status==expected,query_sha256=key,
                 origin=origin,reused=reused,seconds=time.perf_counter()-t)
        if status=="sat" and expected=="unsat":
            # A SAT premise counterexample is not necessarily reachable.
            diag,version=z3_eval(script+"(get-model)\n")
            self.calls+=1
            (self.path/(key+".model.txt")).write_text(diag+"\n")
            out["diagnostic_model_file"]=key+".model.txt"
        return out

class AdapterRunner:
    """Expose the C22/C23 Runner protocol without changing existing checkers."""
    def __init__(self,cache,prefix,force=True):
        self.cache=cache;self.prefix=prefix;self.force=force;self.records=[]
    def check(self,name,goal,expected=None,decl=E.DECL,values=None):
        if expected not in ("sat","unsat"):raise ValueError("fixed expected result required")
        r=self.cache.check(self.prefix+"/"+name,goal,expected,decl,self.force,values)
        self.records.append(r)
        return r

def status(records):
    # SAT is an obligation failure, not necessarily a reachable property breach.
    return "rejected" if any(r["status"]=="sat" and r["expected"]=="unsat" for r in records) else (
        "inconclusive" if any(not r["passed"] for r in records) else "certified")
def stats(records):
    return dict(obligations=len(records),reused=sum(r["reused"] for r in records),
                fresh=sum(not r["reused"] for r in records),
                outcomes=dict(Counter(r["status"] for r in records)),
                failures=[r["name"] for r in records if not r["passed"]])
def fingerprints(files):
    return {str(p.relative_to(ROOT)):source_hash(p) for p in files}

def project(cache,n,l):
    # Exact source binding and stored C22 source-gate artifact. No imported
    # arbitrary verdicts and no claim that these 265 checks ran again.
    gatefile=PROJECT/"source_gates.json";raw=gatefile.read_bytes();gate=json.loads(raw)
    if sha(raw)!=SOURCE_GATE_DIGEST:raise ValueError("source gate report differs; fresh source audit required")
    if (len(gate["checks"])!=265 or not gate["passed"] or
        any(r["final"]!=r["expected"] or not r["passed"] for r in gate["checks"]) or
        any(source_hash(ROOT/p)!=h for p,h in gate["original_source_sha256"].items())):
        raise ValueError("source dependency changed: re-establish the source bridge")
    t=time.perf_counter()
    cert=json.loads((PROJECT/"certificate.json").read_text())
    e=AdapterRunner(cache,"target_credit")
    E.checker(e,cert)
    q=AdapterRunner(cache,"phase_service")
    PH.phase_contract(q);PH.scheduler_contract(q);PH.arithmetic(q)
    rec=e.records+q.records
    verdict=status(rec);m=n+l+n*l
    # These are distinct scheduler semantics; never combine their certificates.
    spec={
      "model":"unchanged symbolic version-token MESI/MOESI multiline backend",
      "scope":"matching grant, abstract ticks, NOT integrated ROB/MMU/RTL or physical timing",
      "source_gate_reuse":{"count":265,"report_sha256":sha(raw),"fresh":False},
      "N":n,"L":l,"status":verdict,"checks":stats(rec),
      "certificates": {"common_round": {"status":status(e.records),
           "candidate":cert,"H":cert["maximum_height"],"bound_expression":"((H+1)*N+H+2)*(N+L+N*L)-1",
           "bound":((cert["maximum_height"]+1)*n+cert["maximum_height"]+2)*m-1 if status(e.records)=="certified" else None,
           "scheduler":"source common round, C22"},
           "shared_role": {"status":status(q.records),
           "bound_expression":"N*(5*WD+2*WN+WC)+(3*WD+2*WN)",
           "service_windows":{"D":3*l,"R":3*l*n,"C":3*n},
           "bound": n*PH.costs(n,l)[7]+3*PH.weight(0,n,l)+2*PH.weight(1,n,l) if status(q.records)=="certified" else None,
           "scheduler":"isolated C23 shared-role wrapper"}},
      "seconds":time.perf_counter()-t,"records":rec,
      "source_fingerprints":{**gate["original_source_sha256"],**fingerprints([PROJECT/"extract.py",PROJECT/"certificate.json",PHASE/"check.py",Path(__file__)])}}
    return spec

# A deliberately narrow patch vocabulary; these are proposals, not changes
# to the checked-in controller or redistribution of external Murphi code.
POLICIES={
 "parallel": None,
 "serial": "forall j : NODE do Chan2[j].Cmd != Inv & Chan3[j].Cmd != InvAck end",
 "disabled": False,
}
def edit(base,policy):
    rules=dict(base);r=rules["SendInv"]
    value=POLICIES[policy]
    if value is None:return rules
    if value is False:p=("const",False)
    else:
        parser=B.Parser(value);p=parser.expr()
        if parser.peek() is not None:raise ValueError("unparsed patch")
    rules[r.name]=B.Rule(r.name,("and",r.guard,p),r.patch)
    return rules
def rule_digest(rules):
    return sha(canonical({n:{"guard":r.guard,"patch":r.patch} for n,r in rules.items()}))
def backlog(s):
    # Count logical requests outstanding from invalidation SEND to ACK RECV.
    return C.allv("a",C.allv("b",imp(A(C.inflight(s,"a"),C.inflight(s,"b")),eq("a","b"))))
def resource_queries(rules):
    pre=A("(>= N 1)",valid("u"))
    # Initial all-empty channels, explicit constant-array representation.
    z0=[f"((as const {ty}) "+("false" if "Bool" in ty else "0")+")" if k<6 else
        ("false" if k==6 else "0" if k==7 else "(- 1)") for k,ty in enumerate(C.TYPES)]
    yield "inflight_cap/init", A(pre,neg(backlog(z0)))
    for name,r in rules.items():
        yield "inflight_cap/"+name,A(pre,C.inv(C.S),backlog(C.S),C.sym(r.guard,C.S),neg(backlog(C.update(r,C.S))))
def finite_peak(n,rules,cap,seconds):
    t=time.perf_counter();init=B.initial(n);seen={init};todo=deque([init]);peak=0
    while todo:
        if len(seen)>cap or time.perf_counter()-t>seconds:
            return dict(status="inconclusive",observed_peak=peak,discovered=len(seen))
        x=todo.popleft();s=x[0]
        peak=max(peak,sum(c2==B.INV or c3==B.ACK for c2,c3 in zip(s[2],s[3])))
        for y,_,_ in B.successors(x,n,rules):
            if y not in seen:seen.add(y);todo.append(y)
    return dict(status="exact",peak=peak,reachable=len(seen),seconds=time.perf_counter()-t)
def german_candidate(cache,base,policy,n,force=False,finite=True):
    rules=edit(base,policy);start=time.perf_counter()
    # Rebuild every goal from the full candidate transitions. No manually
    # assigned dependency graph, stored obligations or name-only cache.
    progress=[cache.check(policy+"/progress/"+name,g,force=force) for name,g in C.step(rules)]
    capacity=[cache.check(policy+"/resource/"+name,g,force=force) for name,g in resource_queries(rules)]
    elapsed=time.perf_counter()-start
    stat=status(progress);res=status(capacity)
    report=dict(policy=policy,guard_patch=POLICIES[policy],rule_digest=rule_digest(rules),
      scope="external German control only; emitted request to matching grant SEND; isolated D/R/C RR scheduling",
      source_blob=B.BLOB,model_edit_scope="SendInv guard only",
      parameter_domain="all integer N>=1 for certified premises",
      progress_status=stat,inflight_at_most_one_status=res,
      constraint_status="certified" if stat==res=="certified" else ("rejected" if "rejected" in (stat,res) else "inconclusive"),
      bound_expression="(N+1)*(3*(2*N+1)+6*N*N)+3*N",
      bound=B.bounds(n)["compositional"] if stat=="certified" else None,
      N=n,checks=stats(progress+capacity),progress_checks=stats(progress),resource_checks=stats(capacity),
      seconds=elapsed,records=progress+capacity)
    if finite:
        report["finite_oracle"]=B.oracle(n,rules,150000,20)
        report["finite_peak"]=finite_peak(n,rules,150000,20)
        f=report["finite_oracle"];peak=report["finite_peak"]
        if stat=="certified" and (f["status"]=="pending cycle" or f["status"]=="exact" and f["maximum"]>report["bound"]):
            raise RuntimeError("finite counterexample to proof claim")
        if res=="certified" and (peak.get("peak",peak.get("observed_peak",0))>1):
            raise RuntimeError("finite counterexample to resource claim")
    return report

def german(cache,source,n,deadline):
    base=B.read_model(source)
    # First prove baseline; alternative candidates may reuse only exact queries
    # checked in this process. Fresh replay of the selected candidate at end.
    reports=[german_candidate(cache,base,p,n) for p in ("parallel","serial","disabled")]
    feasible=[r for r in reports if r["constraint_status"]=="certified" and r["bound"]<=deadline]
    ordered=sorted(feasible,key=lambda r:(r["bound"],r["policy"]))
    selection=ordered[0]["policy"] if ordered else None
    recheck=german_candidate(cache,base,selection,n,force=True,finite=False) if selection else None
    if recheck and (recheck["constraint_status"]!="certified" or recheck["rule_digest"]!=ordered[0]["rule_digest"] or recheck["bound"]!=ordered[0]["bound"]):
        raise RuntimeError("fresh replay failed")
    return dict(model="German pinned external protocol",N=n,deadline=deadline,
      objective="at most one logically inflight invalidation AND parameterized bounded progress AND certified bound evaluated at N <= deadline",
      status="certified" if selection else "no_certified_candidate",
      selected_policy=selection,selected_rule_digest=recheck["rule_digest"] if recheck else None,
      candidates=reports,fresh_replay=recheck,source_fingerprints=fingerprints([GERMAN/"benchmark.py",GERMAN/"certificate.py",Path(__file__)]))

def replay(cache,source,claimfile):
    """Treat a prior report as a proposal only; rebuild and solve every goal."""
    old=json.loads(Path(claimfile).read_text())
    if old.get("schema")!=SCHEMA:raise ValueError("unknown report schema")
    d=old["design"]
    n,deadline,policy=d["N"],d["deadline"],d["selected_policy"]
    if type(n)!=int or type(deadline)!=int or min(n,deadline)<1 or policy not in POLICIES:
        raise ValueError("malformed selected design")
    rules=B.read_model(source)
    if rule_digest(edit(rules,policy))!=d["selected_rule_digest"]:
        raise ValueError("selected design digest mismatch")
    fresh=german_candidate(cache,rules,policy,n,force=True,finite=False)
    certified=fresh["constraint_status"]=="certified" and fresh["bound"]<=deadline
    verdict="certified" if certified else ("inconclusive" if fresh["constraint_status"]=="inconclusive" else "rejected")
    return dict(status=verdict,selected_policy=policy if certified else None,
                N=n,deadline=deadline,replay_of_sha256=source_hash(claimfile),
                fresh_replay=fresh,old_verdict_not_trusted=True)

def main():
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument("--output-dir",type=Path,required=True);a.add_argument("--timeout-ms",type=int,default=12000)
    a.add_argument("--mode",choices=("project","german","both","replay"),default="both")
    a.add_argument("--german-source",type=Path);a.add_argument("--claim",type=Path,help="previous report to replay as an untrusted proposal");a.add_argument("--cores",type=int,default=3);a.add_argument("--lines",type=int,default=2)
    a.add_argument("--deadline",type=int,default=400,help="required max for selected N, not physical cycles")
    args=a.parse_args()
    if min(args.cores,args.lines,args.deadline,args.timeout_ms)<1:a.error("positive parameters required")
    if args.mode in ("german","both","replay") and not args.german_source:a.error("--german-source required")
    if args.mode=="replay" and not args.claim:a.error("--claim required")
    out=args.output_dir
    if out.exists() and any(out.iterdir()):a.error("use a new output directory (never trust prior query cache)")
    out.mkdir(parents=True,exist_ok=True)
    cache=QueryCache(args.timeout_ms,out/"queries")
    t=time.perf_counter()
    report=dict(schema=SCHEMA,solver=cache.version,timeout_ms=args.timeout_ms)
    if args.mode in ("german","both"):report["design"]=german(cache,args.german_source,args.cores,args.deadline)
    if args.mode in ("project","both"):report["project"]=project(cache,args.cores,args.lines)
    if args.mode=="replay":report["design"]=replay(cache,args.german_source,args.claim)
    report["solver_invocations"]=cache.calls;report["seconds"]=time.perf_counter()-t
    report["passed"]=all(report[k]["status"]=="certified" for k in ("design","project") if k in report)
    write(out/"report.json",report)
    print(json.dumps({k:v for k,v in report.items() if k not in ("design","project")}))
    if "design" in report:
        print("design",report["design"]["selected_policy"],[(x["policy"],x["progress_status"],x["inflight_at_most_one_status"],x["checks"]["fresh"],x["checks"]["reused"]) for x in report["design"].get("candidates",[])])
    if "project" in report:print("project",report["project"]["status"],report["project"]["checks"])
    return 0 if report["passed"] else 2
if __name__=="__main__":raise SystemExit(main())
