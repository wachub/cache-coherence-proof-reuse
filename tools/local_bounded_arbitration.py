#!/usr/bin/env python3
"""Local bounded arbitration with receiver-held grant acknowledgements.

The backend remains the asynchronous MESI/MOESI model. Each directory, logical
network lane and CPU has its own transition relation. A round is a verification
clock: each actor ticks once in ANY order. The seen bits encode this interleaving
semantics, not a hardware-wide arbiter. See docs/LOCAL_BOUNDED_ARBITRATION.md.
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
NONE = "(- 1)"


def disj(items):
    items = list(items)
    return o(*items) if items else "false"


def local_bounds(cores, lines):
    if any(type(x) is not int or x < 1 for x in (cores, lines)):
        raise ValueError("Positive core and line counts required")
    h = (cores + 1) * (9 + 4 * cores)
    actors = cores + lines + cores * lines
    return {
        "actors_per_round": actors,
        "line_service_event_bound": h,
        "pending_to_grant_round_lengths": 2*h + 1,
        "pending_to_grant_ticks": actors * (2*h + 1),
        "busy_to_completion_round_lengths": 2*h + 5,
        "busy_to_completion_ticks": actors * (2*h + 5),
    }


class LocalArbitration:
    def __init__(self, m):
        self.m = m
        self.steps = dict(m.steps())
        if len(self.steps) != len(m.steps()):
            raise ValueError("Duplicate backend labels")
        self.stutter = a(*(eq(m.v(key, True), m.v(key)) for key in m.keys))
        self.directories = [f"dir_{l}" for l in range(m.k)]
        self.channels = [[f"net_{l}_{c}" for c in range(m.n)] for l in range(m.k)]
        self.cpus = [f"cpu_{c}" for c in range(m.n)]
        self.actors = self.directories + [x for row in self.channels for x in row] + self.cpus
        self.service = {actor: [] for actor in self.actors}
        self.ask = [[] for _ in self.cpus]
        self.complete = [[] for _ in self.cpus]
        self.environment = [[] for _ in self.cpus]
        self.guards = {}
        self.grants = {}
        self.completions = {}
        protocol_guards, _ = capture_protocol_guards(m.p)
        for l in range(m.k):
            for label, guard in protocol_guards.items():
                if not (is_service(label) or label.startswith("dir:start_")):
                    continue
                name = f"l{l}::{label}"
                guard = m.map_line(guard, l)
                if label.startswith("dir:start_"):
                    c = int(label.rsplit("_c", 1)[1])
                    guard = a(guard, m._rr_selected(l, c))
                if label.startswith("net:deliver_"):
                    match = re.search(r"_c(\d+)$", label)
                    if not match:
                        raise ValueError("Unassigned network delivery: " + label)
                    c = int(match[1])
                    actor = self.channels[l][c]
                    if re.fullmatch(r"net:deliver_gr[SM]_c\d+", label):
                        self.grants[name] = (l, c)
                else:
                    actor = self.directories[l]
                self.guards[name] = guard
                self.service[actor].append(name)
        frontend = m.effective_frontend_guards()
        for name in self.steps:
            if name in self.guards:
                continue
            match = re.match(r"core(\d+):", name)
            if not match:
                raise ValueError("Backend action without a local actor: " + name)
            c = int(match[1])
            if name.startswith(f"core{c}:ask_"):
                self.guards[name] = frontend[name]
                self.ask[c].append(name)
            elif name.startswith(f"core{c}:complete_"):
                self.guards[name] = frontend[name]
                self.complete[c].append(name)
                target = re.search(r"_line(\d+)$", name)
                if not target:
                    raise ValueError("Completion without line: " + name)
                self.completions[name] = (int(target[1]), c)
            else:
                self.environment[c].append(name)
        if not set(self.guards) <= self.steps.keys():
            raise ValueError("Guard without an actual backend step")
        if set(self.grants.values()) != {(l,c) for l in range(m.k) for c in range(m.n)}:
            raise ValueError("Incomplete grant inventory")
        if any(not group for group in self.ask + self.complete):
            raise ValueError("Missing core service action")
        if any(not self.service[x] for x in self.directories + [x for row in self.channels for x in row]):
            raise ValueError("Missing directory or network service action")
        names = [self.hold(l) for l in range(m.k)] + [self.seen(x) for x in self.actors]
        if set(names) & set(m.keys) or len(set(names)) != len(names):
            raise ValueError("Added state name collision")

    def hold(self, l, nxt=False):
        return f"local_held_ack_{l}" + ("_next" if nxt else "")

    def seen(self, actor, nxt=False):
        return "local_round_seen_" + actor + ("_next" if nxt else "")

    def held_by(self, c):
        return disj(eq(self.hold(l), str(c)) for l in range(self.m.k))

    def nextify(self, formula):
        names = {self.m.v(k): self.m.v(k, True) for k in self.m.keys}
        names.update({self.hold(l): self.hold(l, True) for l in range(self.m.k)})
        return substitute(formula, names)

    def declarations(self):
        return self.m.declarations() + "\n" + "\n".join(
            f"(declare-const {self.hold(l,nxt)} Int)"
            for l in range(self.m.k) for nxt in (False, True))

    def clock_declarations(self):
        return "\n".join(f"(declare-const {self.seen(x,nxt)} Bool)"
                         for x in self.actors for nxt in (False, True))

    def init(self):
        return a(self.m.init(), *(eq(self.hold(l),NONE) for l in range(self.m.k)))

    def complete_enabled(self, c, l=None):
        return disj(self.guards[name] for name in self.complete[c]
                    if l is None or self.completions[name][0] == l)

    def invariant(self, nxt=False):
        m = self.m
        terms = [m.inv(nxt)]
        for l in range(m.k):
            h = self.hold(l,nxt)
            terms.extend([f"(<= (- 1) {h})", f"(< {h} {m.n})"])
            for c in range(m.n):
                enabled = self.complete_enabled(c,l)
                if nxt:
                    enabled = self.nextify(enabled)
                terms.append(f"(=> (= {h} {c}) {a(m.cpu(c,'busy',nxt),eq(m.cpu(c,'target',nxt),str(l)),m.pl(l,'gack',c,nxt),eq(m.pl(l,'tx',nxt=nxt),str(c)),eq(m.pl(l,'phase',nxt=nxt),'1'),enabled)})")
        for c in range(m.n):
            for l in range(m.k):
                for other in range(l+1,m.k):
                    terms.append(neg(a(eq(self.hold(l,nxt),str(c)),
                                       eq(self.hold(other,nxt),str(c)))))
        return a(*terms)

    def managed_guard(self, name):
        guard = self.guards[name]
        # The physical acknowledgement is withheld at the receiver. The old
        # gack bit denotes receipt/ack obligation, not a visible wire message.
        if "::dir:accept_gack_c" in name:
            l = int(name.split("::",1)[0][1:])
            return a(guard,eq(self.hold(l),NONE))
        return guard

    def service_enabled(self, actor):
        return disj(self.managed_guard(name) for name in self.service[actor])

    def update_holds(self, name):
        values = []
        for l in range(self.m.k):
            old = self.hold(l)
            value = old
            if name in self.grants and self.grants[name][0] == l:
                c = self.grants[name][1]
                value = f"(ite {self.m.pl(l,'pending',c)} {c} {old})"
            if name in self.completions and self.completions[name][0] == l:
                c = self.completions[name][1]
                value = f"(ite (= {old} {c}) {NONE} {old})"
            values.append(eq(self.hold(l,True),value))
        return a(*values)

    def choices(self, actor):
        """Yield (label, selection guard, full backend relation). Idle is explicit."""
        if actor not in self.cpus:
            for name in self.service[actor]:
                yield name, self.managed_guard(name), self.steps[name]
            yield "idle_"+actor, neg(self.service_enabled(actor)), self.stutter
            return
        c = self.cpus.index(actor)
        held = self.held_by(c)
        allowed = {name: a(self.guards[name],
                           o(neg(held),eq(self.hold(self.completions[name][0]),str(c))))
                   for name in self.complete[c]}
        comp = disj(allowed.values())
        ask = disj(self.guards[name] for name in self.ask[c])
        for name, guard in allowed.items():
            yield name,guard,self.steps[name]
        for name in self.ask[c]:
            yield name,a(neg(held),neg(comp),self.guards[name]),self.steps[name]
        idle = a(neg(held),neg(comp),neg(ask))
        # Optional unmanaged input/speculative actions cannot steal a managed
        # ask/completion tick, or replace a held command.
        for name in self.environment[c]:
            yield name,idle,self.steps[name]
        yield "idle_"+actor,idle,self.stutter

    def relation(self, actor):
        return disj(a(guard,step,self.update_holds(name))
                    for name,guard,step in self.choices(actor))

    def transition(self):
        return disj(self.relation(actor) for actor in self.actors)

    def line_service_names(self,l):
        return set(self.service[self.directories[l]]).union(
            *(self.service[x] for x in self.channels[l]))

    def nonservice_relation(self,l):
        excluded = self.line_service_names(l)
        return disj(a(guard,step,self.update_holds(name))
                    for actor in self.actors for name,guard,step in self.choices(actor)
                    if name not in excluded)

    def round_init(self):
        return a(self.init(),*(neg(self.seen(actor)) for actor in self.actors))

    def clock_step(self,actor):
        last = a(*(self.seen(x) for x in self.actors if x != actor))
        return a(neg(self.seen(actor)),*(eq(self.seen(x,True),
                 f"(ite {last} false {'true' if x == actor else self.seen(x)})")
                 for x in self.actors))

    def round_transition(self):
        return disj(a(self.clock_step(actor),self.relation(actor)) for actor in self.actors)

    def clock_goals(self):
        valid = neg(a(*(self.seen(x) for x in self.actors)))
        valid_next = neg(a(*(self.seen(x,True) for x in self.actors)))
        count = lambda nxt: "(+ 0 " + " ".join(
            f"(ite {self.seen(x,nxt)} 1 0)" for x in self.actors) + ")"
        clock = disj(self.clock_step(x) for x in self.actors)
        return {
            "clock_preserves_valid_mask": a(valid,clock,neg(valid_next)),
            "clock_advances_or_resets": a(valid,clock,neg(eq(count(True),
                f"(ite (= {count(False)} {len(self.actors)-1}) 0 (+ {count(False)} 1))"))),
            "clock_has_unseen_actor": a(valid,neg(disj(neg(self.seen(x)) for x in self.actors))),
        }

    def concurrency_witness(self, evidence):
        """An initialized five-round path with simultaneous protected grants.

        Each round explicitly ticks every local actor exactly once. A fixed
        actor ordering is a witness only, never a constraint on other traces.
        """
        m = self.m
        if m.n < 2 or m.k < 2:
            return None
        schedules = []
        net = [x for row in self.channels for x in row]
        def round_of(order, active):
            assert len(order) == len(self.actors) and set(order) == set(self.actors)
            schedules.extend((actor,active.get(actor,"idle_"+actor)) for actor in order)
        round_of(self.directories+net+self.cpus,
                 {self.cpus[c]:f"core{c}:issue_2_line{c}" for c in (0,1)})
        round_of(self.cpus+self.directories+net,
                 {**{self.cpus[c]:f"core{c}:ask_write_line{c}" for c in (0,1)},
                  **{self.directories[c]:f"l{c}::dir:start_rqW_c{c}" for c in (0,1)}})
        round_of(self.cpus+self.directories+net,
                 {**{self.directories[c]:f"l{c}::dir:grant_M_c{c}" for c in (0,1)},
                  **{self.channels[c][c]:f"l{c}::net:deliver_grM_c{c}" for c in (0,1)}})
        round_of(self.directories+net+self.cpus,
                 {self.cpus[c]:f"core{c}:complete_store_line{c}" for c in (0,1)})
        round_of(self.directories+net+self.cpus,
                 {self.directories[c]:f"l{c}::dir:accept_gack_c{c}" for c in (0,1)})
        types = dict(m.types,**{self.hold(l):"Int" for l in range(m.k)})
        def lift(formula,t):
            mapping = {key:f"{key}_t{t}" for key in types}
            mapping.update({key+"_next":f"{key}_t{t+1}" for key in types})
            return substitute(formula,mapping)
        decl = "\n".join(f"(declare-const {key}_t{t} {typ})"
                         for t in range(len(schedules)+1) for key,typ in types.items())
        formulas = [lift(self.init(),0)]
        for t,(actor,name) in enumerate(schedules):
            matches = [a(guard,step,self.update_holds(label))
                       for label,guard,step in self.choices(actor) if label==name]
            if len(matches)!=1:
                raise ValueError("Witness choice missing or ambiguous: "+name)
            formulas.append(lift(matches[0],t))
        boundary = 3*len(self.actors)
        formulas += [lift(a(*(eq(self.hold(c),str(c)) for c in (0,1))),boundary),
                     lift(a(*(eq(self.hold(c),NONE) for c in (0,1)),
                            *(neg(m.cpu(c,"busy")) for c in (0,1)),
                            *(eq(m.pl(c,"tx",nxt=False),NONE) for c in (0,1))),
                          len(schedules))]
        result = evidence.check("local/concurrent_protected_grants",decl,a(*formulas),expected="sat")
        return dict(result,path=[{"actor":actor,"label":name} for actor,name in schedules],
                    simultaneous_holds_at_tick=boundary)

    def goals(self):
        m = self.m
        inv = self.invariant()
        T = self.transition()
        goals = {
            "local_initial": a(self.init(),neg(inv)),
            "local_induction": a(inv,T,neg(self.invariant(True))),
            "local_refines_backend_or_stutter": a(inv,T,neg(o(m.T(),self.stutter))),
        }
        for actor in self.actors:
            # Optional environment actions are not relied on for totality.
            choices = [guard for name,guard,_ in self.choices(actor)
                       if name in self.guards or name == "idle_"+actor]
            goals[actor+"_has_choice"] = a(inv,neg(disj(choices)))
        for name,guard in self.guards.items():
            successor = explicit_successor(m,self.steps[name])
            goals["constructive_"+name] = a(m.inv(),guard,neg(substitute(self.steps[name],successor)))
        for l in range(m.k):
            actors = [self.directories[l]] + self.channels[l]
            pending = disj(m.pl(l,"pending",c) for c in range(m.n))
            free = eq(self.hold(l),NONE)
            goals[f"line{l}_unheld_pending_enables_actor"] = a(
                inv,free,pending,neg(disj(self.service_enabled(x) for x in actors)))
            ns = self.nonservice_relation(l)
            # No-line-service stability of an enabled ACTOR, not an individual
            # message opcode (e.g. a recall of E can become a recall of M).
            for actor in actors:
                enabled = self.service_enabled(actor)
                goals[actor+"_enabled_persists_without_line_service"] = a(
                    inv,free,pending,enabled,ns,neg(self.nextify(enabled)))
                goals[actor+"_tick_services_if_enabled"] = a(
                    inv,self.relation(actor),enabled,
                    neg(disj(self.steps[name] for name in self.service[actor])))
            for c in range(m.n):
                p = m.pl(l,"pending",c)
                pn = m.pl(l,"pending",c,nxt=True)
                grant = disj(self.steps[name] for name,target in self.grants.items() if target == (l,c))
                comp = disj(self.steps[name] for name,target in self.completions.items() if target == (l,c))
                held = eq(self.hold(l),str(c))
                held_next = eq(self.hold(l,True),str(c))
                goals[f"line{l}_core{c}_grant_is_protected"] = a(inv,T,p,grant,neg(held_next))
                goals[f"line{l}_core{c}_pending_departure_is_protected_grant"] = a(
                    inv,T,p,neg(pn),neg(a(grant,held_next)))
                goals[f"line{l}_core{c}_hold_persists_until_completion"] = a(
                    inv,T,held,neg(comp),neg(held_next))
                goals[f"line{l}_core{c}_held_cpu_tick_completes"] = a(
                    inv,self.relation(self.cpus[c]),held,neg(a(comp,eq(self.hold(l,True),NONE))))
                goals[f"line{l}_core{c}_ack_cannot_release_while_held"] = a(
                    inv,T,held,self.steps[f"l{l}::dir:accept_gack_c{c}"])
                goals[f"line{l}_core{c}_no_new_hold_without_grant"] = a(
                    inv,T,neg(held),held_next,neg(a(p,grant)))
        for c in range(m.n):
            pending = disj(m.pl(l,"pending",c) for l in range(m.k))
            progress = disj(self.steps[name] for name in self.ask[c]+self.complete[c])
            goals[f"core{c}_busy_unpending_tick_asks_or_completes"] = a(
                inv,self.relation(self.cpus[c]),m.cpu(c,"busy"),neg(pending),neg(progress))
        return goals


def run(output,cores,lines,variant,candidate,timeout_ms=30000):
    b = local_bounds(cores,lines)
    with tracked_report(output) as finish:
        m = StarvationSpec(cores,lines,variant,candidate)
        s = LocalArbitration(m)
        manifest = source_manifest()
        e = Evidence(output,timeout_ms)
        checks = []
        decl, goals = arithmetic_goals()
        for prefix,d,g in (
            ("arithmetic",decl,goals),
            ("backend",m.declarations(),full_goals(m) | premises(m) | rank_bound_goals(m)),
            ("local",s.declarations(),s.goals()),
            ("clock",s.clock_declarations(),s.clock_goals())):
            for name,goal in g.items():
                checks.append(e.check(prefix+"/"+name,d,goal))
        checks.append(e.check("local/initial_nonvacuity",s.declarations(),s.init(),expected="sat"))
        # The original acknowledgement transition would be enabled even while
        # the receiver's command still holds its reservation. The new local
        # relation must reject exactly this kind of premature release.
        checks.append(e.check("negative/unprotected_ack_is_possible",s.declarations(),
            a(s.invariant(),eq(s.hold(0),"0"),s.steps["l0::dir:accept_gack_c0"]),expected="sat"))
        witness = s.concurrency_witness(e)
        if witness is not None:
            checks.append(witness)
        if any(hashlib.sha256((ROOT/name).read_bytes()).hexdigest()!=digest
               for name,digest in manifest.items()):
            raise RuntimeError("Proof sources changed during run")
        report = {
            "passed": all(x["passed"] for x in checks),
            "scope": "Local transition relations, bounded-round interleaving, issued architectural requests; mathematical trace lifting, fresh SMT premises",
            "clock_assumption": "Each independent actor receives one tick per round; arbitrary within-round order; no extra global stutters",
            "external_event_fairness_assumptions": [],
            "cores": cores,"lines": lines,"variant": variant,"candidate": candidate,
            "bounds": b,"actors": s.actors,"checks": checks,"solver_version": e.version,
            "source_sha256": manifest,
        }
        finish(report)
        return report


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--cores",type=int,default=4)
    p.add_argument("--lines",type=int,default=2)
    p.add_argument("--variant",choices=("MESI","MOESI"),default="MESI")
    p.add_argument("--candidate",choices=("baseline","batch_ack"),default="baseline")
    p.add_argument("--timeout-ms",type=int,default=30000)
    p.add_argument("--output-dir",type=Path,required=True)
    args=p.parse_args()
    r=run(args.output_dir,args.cores,args.lines,args.variant,args.candidate,args.timeout_ms)
    print(json.dumps({"passed":r["passed"],"bounds":r["bounds"]},indent=2))
    return 0 if r["passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
