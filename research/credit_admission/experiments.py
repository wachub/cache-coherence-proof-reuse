"""Independent bounded FIFO admission laboratory; no processor imports.

T slots, H ticks from allocation to release, A ticks for a continuously
enabled allocator. All clock ticks are abstract, with parallel countdowns.
A prefix that still has fewer than k admissions at the bound is a violation.
"""
import argparse, ctypes, hashlib, json
from pathlib import Path

def And(*xs): return "(and "+" ".join(xs)+")" if xs else "true"
def Or(*xs): return "(or "+" ".join(xs)+")" if xs else "false"
def eq(x,y): return f"(= {x} {y})"
def imp(x,y): return f"(=> {x} {y})"
def neg(x): return f"(not {x})"
def ite(x,y,z): return f"(ite {x} {y} {z})"
def decl(names): return "\n".join(f"(declare-const {x} Int)" for x in names)
def bound(k,T,H,A):
    return H+k*A+((k-1)//T)*max(0,H-(T-1)*A)

def solve(script):
    z=ctypes.CDLL("libz3.so.4")
    z.Z3_get_full_version.restype=ctypes.c_char_p
    z.Z3_mk_config.restype=ctypes.c_void_p
    z.Z3_mk_context.argtypes=[ctypes.c_void_p]
    z.Z3_mk_context.restype=ctypes.c_void_p
    z.Z3_eval_smtlib2_string.argtypes=[ctypes.c_void_p,ctypes.c_char_p]
    z.Z3_eval_smtlib2_string.restype=ctypes.c_char_p
    z.Z3_del_context.argtypes=[ctypes.c_void_p]
    z.Z3_del_config.argtypes=[ctypes.c_void_p]
    cfg=z.Z3_mk_config(); ctx=z.Z3_mk_context(cfg)
    try:
        return z.Z3_eval_smtlib2_string(ctx,script.encode()).decode().strip(),z.Z3_get_full_version().decode()
    finally:
        z.Z3_del_context(ctx);z.Z3_del_config(cfg)

def prefix(T,H,A,k,h,mutant=None):
    # x=0 means free. Positive x is a countdown to release. A new
    # allocation at tick t has x in [1,H] in state t+1. The allocator
    # may idle until its continuous-free deadline; any free slot may win.
    def x(t,j): return f"x_{t}_{j}"
    def a(t): return f"a_{t}"
    def c(t): return f"c_{t}"
    def u(t): return f"u_{t}"
    names=[f(t) for f in (a,c) for t in range(h+1)]
    names += [x(t,j) for t in range(h+1) for j in range(T)]
    names += [u(t) for t in range(h)]
    g=[eq(c(0),0),eq(a(0),A)]
    for t in range(h+1):
        g.extend([f"(<= 1 {a(t)})",f"(<= {a(t)} {A})",f"(<= 0 {c(t)})",f"(< {c(t)} {k})"])
        for j in range(T):
            g.extend([f"(<= 0 {x(t,j)})",f"(<= {x(t,j)} {H})"])
        if t==h: continue
        free=Or(*(eq(x(t,j),0) for j in range(T)))
        alloc=f"(>= {u(t)} 0)"
        g.extend([f"(<= (- 1) {u(t)})",f"(< {u(t)} {T})",
                  eq(c(t+1),f"(+ {c(t)} {ite(alloc,1,0)})")])
        if mutant!="no_allocator_deadline":
            g.append(imp(And(free,eq(a(t),1)),alloc))
        g.append(eq(a(t+1),ite(Or(alloc,neg(free),eq(a(t),1)),A,f"(- {a(t)} 1)")))
        for j in range(T):
            chosen=eq(u(t),j)
            g.append(imp(chosen,eq(x(t,j),0)))
            g.append(imp(chosen,f"(<= 1 {x(t+1,j)})"))
            countdown=ite(f"(> {x(t,j)} 0)",f"(- {x(t,j)} 1)",0)
            if mutant=="no_release_deadline":
                g.append(imp(neg(chosen),f"(<= {x(t+1,j)} {x(t,j)})"))
            else:
                # May release earlier than the deadline, never later.
                g.append(imp(neg(chosen),f"(<= {x(t+1,j)} {countdown})"))
    return decl(names),And(*g)," ".join([c(t) for t in range(h+1)]+[u(t) for t in range(h)])

def queries():
    # Check the closed-form recurrence for arbitrary positive parameters.
    d=decl(["T","H","A","k","j","m","delta","b","prev","older"])
    dom=And("(>= T 1)","(>= H 1)","(>= A 1)","(> k T)",
            eq("j","(div (- k 1) T)"),eq("m","(div (- k 2) T)"),
            eq("delta",ite("(> H (* (- T 1) A))","(- H (* (- T 1) A))",0)),
            eq("b","(+ H (* k A) (* j delta))"),
            eq("prev","(+ H (* (- k 1) A) (* m delta))"),
            eq("older","(+ H (* (- k T) A) (* (- j 1) delta))"))
    # Division identities checked separately; arithmetic recurrence uses
    # their explicit consequences, reducing nonlinear solver burden.
    yield "formula/division_identity",decl(["T","k"]),And("(>= T 1)","(> k T)",
        "(distinct (div (- (- k T) 1) T) (- (div (- k 1) T) 1))"),"unsat",""
    yield "formula/monotonic_floor",decl(["T","k"]),And("(>= T 1)","(> k T)",
        "(> (div (- k 2) T) (div (- k 1) T))"),"unsat",""
    yield "formula/allocator_branch",d,And(dom,"(<= m j)","(> (+ prev A) b)"),"unsat",""
    yield "formula/release_branch",d,And(dom,"(> (+ older H A) b)"),"unsat",""
    # Exact abstract tightness: all pre-state occupancies may be arbitrary,
    # releases may be early and allocation choices are nondeterministic.
    cases=[(1,2,1,1),(1,2,2,3),(2,3,1,3),(2,1,2,4),
           (2,4,2,5),(3,5,1,5),(3,2,2,6),(3,5,2,4),
           (4,2,1,5),(4,7,1,6)]
    for T,H,A,k in cases:
        b=bound(k,T,H,A)
        for h,e in [(b-1,"sat"),(b,"unsat")]:
            d,g,v=prefix(T,H,A,k,h)
            yield f"tight/T{T}_H{H}_A{A}_k{k}_h{h}",d,g,e,v if e=="sat" else ""
    for m in ("no_allocator_deadline","no_release_deadline"):
        d,g,v=prefix(2,3,2,3,18,m)
        yield "mutant/"+m,d,g,"sat",v
    # No FIFO: a persistent target can lose every grant to a replenished
    # competitor, even though the sole slot releases and allocator serves.
    # Each two-tick period: free -> competitor active -> free.
    d=decl(["s0","s1","s2","target0","target1","target2"])
    g=And(eq("s0",0),eq("s1",1),eq("s2","s0"),eq("target0",1),
          eq("target1","target0"),eq("target2","target0"))
    yield "mutant/fifo_removed_periodic_starvation",d,g,"sat","s0 s1 s2 target0 target1 target2"
    # Counting predecessors, bounded bypass charges every non-FIFO grant.
    d=decl(["q","q1","c","c1","K"])
    p=And("(>= q 0)","(>= q1 0)","(>= c 0)","(>= c1 0)","(>= K 0)")
    for n,g in [("older_admitted",And("(< q1 q)","(<= c1 (+ c (* K (- q q1))))")),
                ("younger_admitted",And(eq("q1","q"),"(< c1 c)"))]:
        yield "bypass/"+n,d,And(p,g,"(>= (+ (* (+ K 1) q1) c1) (+ (* (+ K 1) q) c))"),"unsat",""

def run(out,timeout):
    out=Path(out);out.mkdir(parents=True,exist_ok=True);rows=[]
    for name,d,g,expected,vals in queries():
        script=f"(set-option :timeout {timeout})\n(set-option :smt.random_seed 0)\n{d}\n(assert {g})\n(check-sat)\n"
        p=out/(name+".smt2");p.parent.mkdir(parents=True,exist_ok=True);p.write_text(script)
        status,version=solve(script)
        p.with_suffix(".stdout").write_text(status+"\n")
        if status=="sat" and vals:
            witness,_=solve(script+f"(get-value ({vals}))\n")
            p.with_suffix(".model.txt").write_text(witness+"\n")
        rows.append(dict(name=name,status=status,expected=expected,sha256=hashlib.sha256(script.encode()).hexdigest()))
        print(name,status,"expected",expected,flush=True)
    report=dict(passed=all(r["status"]==r["expected"] for r in rows),solver=version,
        checks=rows,sat=sum(r["status"]=="sat" for r in rows),unsat=sum(r["status"]=="unsat" for r in rows))
    (out/"summary.json").write_text(json.dumps(report,indent=2)+"\n")
    print(json.dumps({k:v for k,v in report.items() if k!="checks"}),flush=True)
    return report["passed"]
if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--output-dir",required=True);p.add_argument("--timeout-ms",type=int,default=5000)
    a=p.parse_args();raise SystemExit(0 if run(a.output_dir,a.timeout_ms) else 1)
