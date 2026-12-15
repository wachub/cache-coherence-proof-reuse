#!/usr/bin/env python3
"""Executable symbolic scheduler and SMT premises for bounded completion.

A frame has N+L+1 slots, each consisting of a normal tick and a follow-up tick.
The scheduler restricts the existing transitions; it does not invent a new
cache update. Follow-up ticks immediately complete pending commands granted
on the previous tick. Idle slots explicitly stutter on the cache state.
"""
import argparse
import hashlib
import json
import re
from pathlib import Path

from bounded_waiting import rank_bound_goals, arithmetic_goals
from handoff_contracts import a, o, neg, eq
from handoff_evidence import Evidence, substitute
from liveness_verify import capture_protocol_guards, is_service
from starvation_verify import StarvationSpec, premises, explicit_successor
from verify_handoff import full_goals, source_manifest
from proof_run import tracked_report

ROOT = Path(__file__).resolve().parents[1]
SLOT = "sched_slot"
PHASE = "sched_followup"
NORMAL = "(- 2)"
IDLE = "(- 1)"


def disj(items):
    items = list(items)
    return o(*items) if items else "false"


def completion_bound(cores, lines):
    if any(type(x) is not int or x < 1 for x in (cores, lines)):
        raise ValueError("Positive concrete core and line counts required")
    frame = 2 * (cores + lines + 1)
    services = (cores + 1) * (9 + 4 * cores)
    return {
        "frame_ticks": frame,
        "service_event_bound": services,
        "pending_to_grant_ticks": frame * services,
        "busy_to_completion_ticks": frame * (services + 1) + 1,
    }


class BoundedScheduler:
    def __init__(self, model):
        self.m = model
        self.slots = model.k + model.n + 1
        self.steps = dict(model.steps())
        if len(self.steps) != len(model.steps()):
            raise ValueError("Duplicate backend transitions")
        if any(name in model.keys for name in (SLOT, PHASE)):
            raise ValueError("Scheduler state collides with backend state")
        self.stutter = a(*(eq(model.v(key, True), model.v(key)) for key in model.keys))
        self.line_actions = [[] for _ in range(model.k)]
        self.ask = [[] for _ in range(model.n)]
        self.complete = [[] for _ in range(model.n)]
        self.guards = {}
        self.grants = {}
        guards, _ = capture_protocol_guards(model.p)
        for l in range(model.k):
            for label, guard in guards.items():
                if is_service(label) or label.startswith("dir:start_"):
                    name = f"l{l}::{label}"
                    guard = model.map_line(guard, l)
                    if label.startswith("dir:start_"):
                        c = int(label.rsplit("_c", 1)[1])
                        guard = a(guard, model._rr_selected(l, c))
                    self.guards[name] = guard
                    self.line_actions[l].append(name)
                    match = re.fullmatch(r"net:deliver_gr[SM]_c(\d+)", label)
                    if match:
                        self.grants[name] = (l, int(match[1]))
        for name, guard in model.effective_frontend_guards().items():
            match = re.match(r"core(\d+):(ask_|complete_)", name)
            if match:
                c = int(match[1])
                self.guards[name] = guard
                (self.ask if match[2] == "ask_" else self.complete)[c].append(name)
        expected = {name for name in self.steps if (
            ("::" in name and (is_service(name.split("::", 1)[1])
                              or name.split("::", 1)[1].startswith("dir:start_")))
            or re.match(r"core\d+:(ask_|complete_)", name))}
        if set(self.guards) != expected or not expected <= self.steps.keys():
            raise ValueError("Managed transition/guard inventory mismatch")
        if any(not group for group in self.line_actions + self.ask + self.complete):
            raise ValueError("Missing scheduler service class")
        if set(self.grants.values()) != {(l,c) for l in range(model.k) for c in range(model.n)}:
            raise ValueError("Missing grant action")
        self.environment = sorted(self.steps.keys() - expected)

    def enabled(self, group):
        return disj(self.guards[name] for name in group)

    def declarations(self):
        return self.m.declarations() + "\n" + "\n".join(
            f"(declare-const {v}{suffix} Int)"
            for v in (SLOT, PHASE) for suffix in ("", "_next"))

    def init(self):
        return a(self.m.init(), eq(SLOT, "0"), eq(PHASE, NORMAL))

    def next_slot(self):
        return f"(ite (= {SLOT} {self.slots-1}) 0 (+ {SLOT} 1))"

    def invariant(self, nxt=False):
        suffix = "_next" if nxt else ""
        slot, phase = SLOT + suffix, PHASE + suffix
        def at(formula):
            if not nxt:
                return formula
            return substitute(formula, {self.m.v(key): self.m.v(key, True) for key in self.m.keys})
        return a(self.m.inv(nxt), f"(<= 0 {slot})", f"(< {slot} {self.slots})",
                 f"(<= (- 2) {phase})", f"(< {phase} {self.m.n})",
                 *(f"(=> (= {phase} {c}) {at(a(self.m.cpu(c, 'busy'), self.enabled(self.complete[c])))})"
                   for c in range(self.m.n)))

    def normal_rules(self):
        for l, group in enumerate(self.line_actions):
            slot_guard = a(eq(SLOT, str(l)), eq(PHASE, NORMAL))
            for name in group:
                phase = IDLE
                if name in self.grants:
                    line, c = self.grants[name]
                    phase = f"(ite {self.m.pl(line, 'pending', c)} {c} {IDLE})"
                yield name, a(slot_guard, self.guards[name]), self.steps[name], phase
            yield f"idle_line_{l}", a(slot_guard, neg(self.enabled(group))), self.stutter, IDLE
        for c in range(self.m.n):
            slot_guard = a(eq(SLOT, str(self.m.k+c)), eq(PHASE, NORMAL))
            comp, ask = self.enabled(self.complete[c]), self.enabled(self.ask[c])
            for name in self.complete[c]:
                yield name, a(slot_guard, self.guards[name]), self.steps[name], IDLE
            for name in self.ask[c]:
                yield name, a(slot_guard, neg(comp), self.guards[name]), self.steps[name], IDLE
            yield f"idle_core_{c}", a(slot_guard, neg(comp), neg(ask)), self.stutter, IDLE
        env = a(eq(SLOT, str(self.slots-1)), eq(PHASE, NORMAL))
        for name in self.environment:
            yield name, env, self.steps[name], IDLE
        yield "idle_environment", env, self.stutter, IDLE

    def rules(self):
        for name, guard, step, phase in self.normal_rules():
            yield name, a(guard, step, eq(SLOT+"_next", SLOT), eq(PHASE+"_next", phase))
        for c in range(self.m.n):
            for name in self.complete[c]:
                yield "urgent_" + name, a(eq(PHASE, str(c)), self.guards[name], self.steps[name],
                    eq(SLOT+"_next", self.next_slot()), eq(PHASE+"_next", NORMAL))
        yield "idle_followup", a(eq(PHASE, IDLE), self.stutter,
            eq(SLOT+"_next", self.next_slot()), eq(PHASE+"_next", NORMAL))

    def transition(self):
        return disj(formula for _, formula in self.rules())

    def goals(self):
        m, inv, T = self.m, self.invariant(), self.transition()
        # Existing premises check actual event guards, explicit successors, and
        # rank descent for all backend transitions, not just scheduled ones.
        goals = {
            "scheduler_initial": a(self.init(), neg(inv)),
            "scheduler_inductive": a(inv, T, neg(self.invariant(True))),
            "scheduler_refines_backend_or_stutter": a(inv, T, neg(o(m.T(), self.stutter))),
            "normal_clock": a(inv, T, eq(PHASE, NORMAL),
                              neg(a(eq(SLOT+"_next", SLOT), neg(eq(PHASE+"_next", NORMAL))))),
            "followup_clock": a(inv, T, neg(eq(PHASE, NORMAL)),
                                neg(a(eq(SLOT+"_next", self.next_slot()), eq(PHASE+"_next", NORMAL)))),
        }
        # Symbolic totality: all slot choices have an enabled guard, and each
        # managed guard has a constructive successor checked by premises(m).
        # Environment and idle follow-ups always have a stuttering successor.
        available = []
        for name, guard, step, phase in self.normal_rules():
            if name in self.guards or name.startswith("idle_"):
                available.append(guard)
        available.append(eq(PHASE, IDLE))
        available.extend(a(eq(PHASE, str(c)), self.guards[name])
                         for c in range(m.n) for name in self.complete[c])
        goals["some_scheduler_choice_available"] = a(inv, neg(disj(available)))
        # Fresh constructive successor checks for managed actions, independent
        # of event labels and of the full scheduled transition formula.
        for name, guard in self.guards.items():
            witness = explicit_successor(m, self.steps[name])
            goals["successor_" + name] = a(m.inv(), guard, neg(substitute(self.steps[name], witness)))
        for l, group in enumerate(self.line_actions):
            service = disj(self.steps[name] for name in group)
            for c in range(m.n):
                p = m.pl(l, "pending", c)
                goals[f"line{l}_core{c}_slot_serves_pending"] = a(
                    inv, T, eq(PHASE, NORMAL), eq(SLOT, str(l)), p, neg(service))
                grant = disj(self.steps[name] for name, target in self.grants.items()
                             if target == (l, c))
                # Event formulas can overlap; require urgency on every actual
                # pending grant, not just on a matching rule label.
                goals[f"line{l}_core{c}_actual_grant_forces_urgency"] = a(
                    inv, T, p, grant, neg(eq(PHASE+"_next", str(c))))
        for c in range(m.n):
            complete = disj(self.steps[name] for name in self.complete[c])
            ask = disj(self.steps[name] for name in self.ask[c])
            pending = disj(m.pl(l, "pending", c) for l in range(m.k))
            goals[f"core{c}_slot_asks_or_completes"] = a(
                inv, T, eq(PHASE, NORMAL), eq(SLOT, str(m.k+c)),
                m.cpu(c, "busy"), neg(pending), neg(o(complete, ask)))
            goals[f"core{c}_urgent_completes"] = a(inv, T, eq(PHASE, str(c)), neg(complete))
        # Every managed pending grant takes the urgent branch. Check each
        # scheduled rule directly (and the next urgent-state invariant above).
        for name, formula in self.rules():
            if name in self.grants:
                l,c = self.grants[name]
                goals["urgent_after_" + name] = a(inv, formula, m.pl(l,"pending",c),
                                                  neg(eq(PHASE+"_next",str(c))))
        return goals


def run(output, cores, lines, variant, candidate, timeout_ms=30000):
    b = completion_bound(cores, lines)
    output = Path(output)
    with tracked_report(output) as finish:
        manifest = source_manifest()
        m = StarvationSpec(cores, lines, variant, candidate)
        s = BoundedScheduler(m)
        e = Evidence(output, timeout_ms)
        checks = []
        d, g = arithmetic_goals()
        checks += [e.check("arithmetic/"+n,d,q) for n,q in g.items()]
        checks += [e.check("backend/"+n,m.declarations(),q)
                   for n,q in (full_goals(m) | premises(m) | rank_bound_goals(m)).items()]
        checks += [e.check("scheduler/"+n,s.declarations(),q) for n,q in s.goals().items()]
        checks += [e.check("scheduler/initial_nonvacuity",s.declarations(),s.init(),expected="sat")]
        if any(hashlib.sha256((ROOT / n).read_bytes()).hexdigest() != h for n,h in manifest.items()):
            raise RuntimeError("Proof sources changed during run")
        report = {
            "passed": all(x["passed"] for x in checks),
            "cores": cores, "lines": lines, "variant": variant, "candidate": candidate,
            "scope": "Abstract centralized scheduler, issued architectural commands, modeled ticks; mathematical trace lifting, SMT premises only",
            "external_fairness_assumptions": [],
            "bound": b, "solver_version": e.version, "checks": checks,
            "source_sha256": manifest,
        }
        finish(report)
        return report


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--cores", type=int, default=4)
    p.add_argument("--lines", type=int, default=2)
    p.add_argument("--variant", choices=("MESI","MOESI"), default="MESI")
    p.add_argument("--candidate", choices=("baseline","batch_ack"), default="baseline")
    p.add_argument("--timeout-ms", type=int, default=30000)
    p.add_argument("--output-dir", type=Path, required=True)
    args = p.parse_args()
    r = run(args.output_dir,args.cores,args.lines,args.variant,args.candidate,args.timeout_ms)
    print(json.dumps({"passed":r["passed"],"bound":r["bound"]},indent=2))
    return 0 if r["passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
