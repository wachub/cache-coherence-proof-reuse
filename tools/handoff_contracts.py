"""Explicit contract vocabulary and implementation-independent client lemmas.

Contract templates are authored, not synthesized from nothing. Actual formulas
are checked against every transition. A failed producer guarantee is an
undischarged consumer assumption, not a silently weakened replacement contract.
"""
from __future__ import annotations

from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "experiments/14_handoff_contracts"))
from handoff_model import HandoffSpec
from cache_smt_verifier import a, o, neg, eq, imp


def valid(mode):
    return o(*(eq(mode, str(k)) for k in (1, 2, 3, 4)))


def writable(mode):
    return o(eq(mode, "2"), eq(mode, "3"))


def handoff_clauses(m):
    """Transition assertions; event recognition uses state changes, not labels.

All clauses are universally conjoined over every concrete line and core.
Never assert the old next-state invariant while checking a candidate step.
"""
    parts = {name: [] for name in (
        "ack_revokes_permission", "exclusive_reservation", "current_grant_data",
        "current_readable_data", "latest_data_preserved", "response_transaction",
        "release_drains_messages", "grant_waits_for_revocation",
        "ack_consumption_matches_obligation")}
    for line in range(m.k):
        p = lambda field, core=None, nxt=False: m.pl(line, field, core, nxt=nxt)
        grant = lambda c, nxt=False: o(p("grS", c, nxt), p("grM", c, nxt))
        active = lambda nxt=False: neg(eq(p("tx", nxt=nxt), "(- 1)"))
        carriers = [eq(p("mem", nxt=True), p("latest", nxt=True))]
        for c in range(m.n):
            mode = p("mode", c, True)
            gp = grant(c, True)
            parts["ack_revokes_permission"].append(
                imp(p("ack", c, True), a(eq(mode, "0"), neg(gp))))
            exclusive = o(writable(mode), p("grM", c, True),
                          a(p("grS", c, True), eq(p("kind", nxt=True), "3")))
            parts["exclusive_reservation"].append(imp(exclusive, a(*(
                a(neg(valid(p("mode", d, True))), neg(grant(d, True)))
                for d in range(m.n) if d != c))))
            parts["current_grant_data"].append(
                imp(gp, eq(p("grv", c, True), p("latest", nxt=True))))
            parts["current_readable_data"].append(
                imp(valid(mode), eq(p("val", c, True), p("latest", nxt=True))))
            carriers.extend((
                a(o(eq(mode, "2"), eq(mode, "4")), eq(p("val", c, True), p("latest", nxt=True))),
                a(p("wb", c, True), eq(p("wbv", c, True), p("latest", nxt=True))),
                a(gp, eq(p("grv", c, True), p("latest", nxt=True)))))
            parts["response_transaction"].extend((
                imp(o(gp, p("gack", c, True)),
                    a(eq(p("tx", nxt=True), str(c)), eq(p("phase", nxt=True), "1"))),
                imp(o(p("ack", c, True), p("wb", c, True)),
                    a(active(True), p("wait", c, True), eq(p("phase", nxt=True), "0")))))
            created = a(neg(p("grM", c)), p("grM", c, True))
            parts["grant_waits_for_revocation"].append(
                imp(created, a(*(neg(p("wait", d)) for d in range(m.n)))))
            consumed = a(p("ack", c), neg(p("ack", c, True)))
            parts["ack_consumption_matches_obligation"].append(
                imp(consumed, a(active(), p("wait", c), eq(p("mode", c), "0"))))
        parts["latest_data_preserved"].append(o(*carriers))
        released = a(active(), neg(active(True)))
        drained = a(*(neg(p(field, c, True)) for c in range(m.n)
                      for field in ("wait", "inv", "recall", "ack", "wb", "grS", "grM", "gack")))
        parts["release_drains_messages"].append(imp(released, drained))
    return {name: a(*xs) for name, xs in parts.items()}


class ClientContract:
    """Fixed-core permissions/value interface, with no directory/transient state.

The client theorem is checked on this interface alone. Backend initialization,
induction, projection and actual CPU-step correspondence are separate gates.
"""
    def __init__(self, cores):
        if cores < 1:
            raise ValueError("cores must be positive")
        self.n = cores
        self.types = {"latest": "Int", "payload": "(Array Int Int)",
                      "observed": "Int", "expected": "Int", "desired": "Int", "success": "Bool"}
        self.types.update({f"{field}_{c}": typ for c in range(cores)
                           for field, typ in (("read", "Bool"), ("write", "Bool"), ("value", "Int"))})

    def v(self, key, nxt=False):
        return key + ("_next" if nxt else "")

    def declarations(self):
        return "\n".join(f"(declare-const {self.v(key, nxt)} {typ})"
                         for nxt in (False, True) for key, typ in self.types.items())

    def invariant(self, nxt=False):
        v = lambda key: self.v(key, nxt)
        terms = []
        for c in range(self.n):
            terms.extend((imp(v(f"read_{c}"), eq(v(f"value_{c}"), v("latest"))),
                          imp(v(f"write_{c}"), a(v(f"read_{c}"), *(
                              neg(v(f"read_{d}")) for d in range(self.n) if c != d)))))
        return a(*terms)

    def operation(self, core, op):
        if core not in range(self.n) or op not in ("read", "store", "cas"):
            raise ValueError((core, op))
        local = f"(select payload value_{core})"
        succeeds = eq(local, "expected")
        fresh = "(+ latest 1)"
        written = "(store payload (+ latest 1) desired)"
        patch = {}
        if op == "read":
            patch["observed"] = local
        elif op == "store":
            patch.update(latest=fresh, payload=written)
            patch[f"value_{core}"] = fresh
        else:
            patch.update(observed=local, success=succeeds,
                         latest=f"(ite {succeeds} {fresh} latest)",
                         payload=f"(ite {succeeds} {written} payload)")
            patch[f"value_{core}"] = f"(ite {succeeds} {fresh} value_{core})"
        return a(f"{'read' if op == 'read' else 'write'}_{core}", *(
            eq(self.v(key, True), patch.get(key, key)) for key in self.types))

    def postcondition(self, core, op):
        current = "(select payload latest)"
        success = eq(current, "expected")
        if op == "read":
            effect = eq("observed_next", current)
        elif op == "store":
            effect = a(eq("latest_next", "(+ latest 1)"),
                       eq("payload_next", "(store payload (+ latest 1) desired)"))
        else:
            effect = a(eq("observed_next", current), eq("success_next", success),
                       eq("latest_next", f"(ite {success} (+ latest 1) latest)"),
                       eq("payload_next", f"(ite {success} (store payload (+ latest 1) desired) payload)"))
        return a(self.invariant(True), effect)

    def goals(self):
        return {f"{op}_core{c}": a(self.invariant(), self.operation(c, op),
                                  neg(self.postcondition(c, op)))
                for c in range(self.n) for op in ("read", "store", "cas")}

    def project(self, m, line, actor, formula):
        mapping = {}
        for nxt in (False, True):
            for key in self.types:
                if key in ("latest", "payload"):
                    expr = m.pl(line, key, nxt=nxt) if key == "latest" else m.v(f"payload_{line}", nxt)
                elif key in ("observed", "expected", "desired", "success"):
                    field = {"desired": "newval", "success": "cas_success"}.get(key, key)
                    expr = m.cpu(actor, field, nxt)
                else:
                    field, c = key.split("_")
                    mode = m.pl(line, "mode", int(c), nxt=nxt)
                    expr = (valid(mode) if field == "read" else writable(mode) if field == "write"
                            else m.pl(line, "val", int(c), nxt=nxt))
                mapping[self.v(key, nxt)] = expr
        tokens = re.compile(r"\b(?:" + "|".join(sorted(mapping, key=len, reverse=True)) + r")\b")
        return tokens.sub(lambda match: mapping[match[0]], formula)

    def bridge_goals(self, m):
        steps = dict(m.steps())
        goals = {"client_contract_projection": a(m.inv(), neg(a(*(
            self.project(m, line, 0, self.invariant()) for line in range(m.k)))))}
        for c in range(m.n):
            for op in ("read", "store", "cas"):
                violations = []
                for line in range(m.k):
                    label = f"core{c}:complete_{op}_line{line}"
                    if label not in steps:
                        raise ValueError(f"Missing architectural transition: {label}")
                    violations.append(a(steps[label], neg(self.project(m, line, c, self.operation(c, op)))))
                goals[f"client_step_bridge_{op}_core{c}"] = a(m.inv(), o(*violations))
        return goals


def transition_diff(before, after):
    """Exact formula inventory only; semantic compatibility requires SMT checks."""
    def inventory(model):
        pairs = model.steps()
        if len(dict(pairs)) != len(pairs):
            raise ValueError("Duplicate transition labels")
        return dict(pairs)
    old, new = inventory(before), inventory(after)
    return {"added": sorted(new.keys() - old.keys()), "removed": sorted(old.keys() - new.keys()),
            "changed": sorted(key for key in old.keys() & new.keys() if old[key] != new[key])}
