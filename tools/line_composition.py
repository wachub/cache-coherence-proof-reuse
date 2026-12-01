"""Symbolic-index safety composition of any finite number of client lines.

The core count is concrete. N, active and observer are unbounded integers.
These are abstract interface obligations, not an arbitrary-line theorem for
the concrete speculative MESI/MOESI backend.
"""
import argparse
import json
from pathlib import Path
import sys

from handoff_contracts import ClientContract, a, neg, eq
from handoff_evidence import sha, substitute


class SymbolicLineClient:
    def __init__(self, cores):
        self.client = ClientContract(cores)
        self.n = cores
        self.line_fields = {key for key in self.client.types
                            if key in ("latest", "payload") or key.startswith(("read_", "write_", "value_"))}
        self.types = {key: f"(Array Int {typ})" if key in self.line_fields else typ
                      for key, typ in self.client.types.items()}

    def declarations(self):
        return "\n".join([*(f"(declare-const {key}{suffix} {typ})"
                             for suffix in ("", "_next", "_mid") for key, typ in self.types.items()),
                          "(declare-const N Int)", "(declare-const active Int)",
                          "(declare-const observer Int)"])

    def at(self, formula, line):
        mapping = {key + ("_next" if nxt else ""):
                   f"(select {key}{'_next' if nxt else ''} {line})"
                   for nxt in (False, True) for key in self.line_fields}
        return substitute(formula, mapping)

    def invariant(self, line, nxt=False):
        return self.at(self.client.invariant(nxt), line)

    def bounds(self):
        return a("(> N 0)", "(<= 0 active)", "(< active N)",
                 "(<= 0 observer)", "(< observer N)")

    def initial(self):
        return a(*(eq(f"{field}_{c}", "((as const (Array Int Bool)) false)")
                   for c in range(self.n) for field in ("read", "write")))

    def environment(self):
        """A contract-conforming grant/revocation can prepare the next completion.

        Permission/value fields may change on the active line subject to K'.
        Other lines and memory data are framed; expected/desired are new inputs.
        This relation is an abstract contract assumption, not a cache implementation.
        """
        framed = []
        for key in self.types:
            if key.startswith(("read_", "write_", "value_")):
                framed.append(eq(key + "_next", f"(store {key} active (select {key}_next active))"))
            elif key not in ("expected", "desired"):
                framed.append(eq(key + "_next", key))
        return a(self.invariant("active", True), *framed)

    def other_line_frame(self):
        return a(*(eq(f"(select {key}_next observer)", f"(select {key} observer)")
                   for key in sorted(self.line_fields)))

    def transition(self, core, op, mutant=False):
        if core not in range(self.n) or op not in ("read", "store", "cas"):
            raise ValueError((core, op))
        local_version = f"(select value_{core} active)"
        local = f"(select (select payload active) {local_version})"
        latest = "(select latest active)"
        fresh = f"(+ {latest} 1)"
        written = f"(store (select payload active) {fresh} desired)"
        success = eq(local, "expected")
        patch = {}
        if op == "read":
            patch["observed"] = local
        else:
            version = fresh if op == "store" else f"(ite {success} {fresh} {latest})"
            data = written if op == "store" else f"(ite {success} {written} (select payload active))"
            patch.update(latest=f"(store latest active {version})",
                         payload=f"(store payload active {data})")
            cached_version = fresh if op == "store" else f"(ite {success} {fresh} {local_version})"
            patch[f"value_{core}"] = f"(store value_{core} active {cached_version})"
            if op == "cas":
                patch.update(observed=local, success=success)
            if mutant:
                patch["latest"] = f"((as const (Array Int Int)) {version})"
        permission = f"(select {'read' if op == 'read' else 'write'}_{core} active)"
        return a(permission, *(eq(key + "_next", patch.get(key, key)) for key in self.types))

    def goals(self):
        goals = {}
        # Permissions start false on every line, so initialization does not
        # depend on values, payload arrays, N or an enumerated set of lines.
        goals["initial_any_line"] = a(self.bounds(), self.initial(), neg(self.invariant("observer")))
        goals["environment_preserves_any_line"] = a(
            self.bounds(), self.invariant("observer"), self.environment(), neg(self.invariant("observer", True)))
        goals["environment_frames_other_lines"] = a(
            self.bounds(), neg(eq("active", "observer")), self.environment(), neg(self.other_line_frame()))
        for c in range(self.n):
            for op in ("read", "store", "cas"):
                step = self.transition(c, op)
                pre = a(self.bounds(), self.invariant("active"), self.invariant("observer"), step)
                goals[f"{op}_core{c}_preserves_any_line"] = a(pre, neg(self.invariant("observer", True)))
                goals[f"{op}_core{c}_matches_client_step"] = a(
                    self.bounds(), step, neg(self.at(self.client.operation(c, op), "active")))
                goals[f"{op}_core{c}_correct_result"] = a(
                    pre, neg(self.at(self.client.postcondition(c, op), "active")))
                goals[f"{op}_core{c}_frames_other_lines"] = a(
                    self.bounds(), neg(eq("active", "observer")), step, neg(self.other_line_frame()))
        return goals

    def witnesses(self):
        grant = substitute(self.environment(), {key + "_next": key + "_mid" for key in self.types})
        return {op: a(self.bounds(), self.initial(), grant,
                      substitute(self.transition(0, op), {key: key + "_mid" for key in self.types}))
                for op in ("read", "store", "cas")}

    def negative_control(self):
        return a(self.bounds(), neg(eq("active", "observer")),
                 self.invariant("active"), self.invariant("observer"),
                 self.transition(0, "store", mutant=True), neg(self.invariant("observer", True)))


def verify_symbolic_lines(evidence, cores):
    model = SymbolicLineClient(cores)
    checks = [evidence.check(f"symbolic_lines/{name}", model.declarations(), goal)
              for name, goal in model.goals().items()]
    witnesses = [evidence.check(f"symbolic_lines/witness_{name}", model.declarations(), goal, expected="sat")
                 for name, goal in model.witnesses().items()]
    mutant = evidence.check("symbolic_lines/unframed_store", model.declarations(), model.negative_control(), expected="sat")
    return {"passed": all(r["passed"] for r in checks + witnesses + [mutant]),
            "cores": cores, "line_count": "arbitrary finite N >= 1", "checks": checks,
            "witnesses": witnesses, "negative_control": mutant,
            "scope": "Abstract client interface with per-line frames; concrete backend remains fixed-configuration",
            "argument": "An arbitrary observer line is preserved whether it equals the active line or not. Universal generalization over observer and induction compose any finite set of lines."}


def main():
    from handoff_evidence import Evidence
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cores", type=int, default=4)
    parser.add_argument("--timeout-ms", type=int, default=30000)
    parser.add_argument("--output-dir", type=Path, required=True)
    args = parser.parse_args()
    from proof_run import tracked_report
    with tracked_report(args.output_dir) as finish:
        report = build_report(args.output_dir, args.timeout_ms, args.cores)
        finish(report)
    result = report["symbolic_lines"]
    print(json.dumps({"passed": result["passed"], "cores": args.cores,
                      "lines": "any finite positive N (abstract client interface)",
                      "checks": len(result["checks"]), "solver_version": report["solver_version"]}, indent=2))
    return 0 if result["passed"] else 1


def build_report(output_dir, timeout_ms, cores):
    from handoff_evidence import Evidence
    evidence = Evidence(output_dir, timeout_ms)
    result = verify_symbolic_lines(evidence, cores)
    root = Path(__file__).resolve().parents[1]
    sources = {Path(__file__).resolve()}
    for module in list(sys.modules.values()):
        filename = getattr(module, "__file__", None)
        if filename:
            path = Path(filename).resolve()
            if path.is_relative_to(root) and path.suffix == ".py":
                sources.add(path)
    return {"passed": result["passed"], "symbolic_lines": result,
              "solver_version": evidence.version, "timeout_ms": evidence.timeout_ms,
              "seed": evidence.seed, "source_sha256": {
                  str(p.relative_to(root)): sha(p.read_text()) for p in sorted(sources)}}


if __name__ == "__main__":
    sys.exit(main())
