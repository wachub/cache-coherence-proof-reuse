#!/usr/bin/env python3
"""Parallel acknowledgement reduction and a linear round-latency proof target.

Extends LocalArbitration: independent receiver lanes, protected grants,
and an atomic directory reduction of all currently ready invalidation acks.
The reduction is a verified sequential macro, not a new coherence rule.
"""
import argparse
import hashlib
import json
import re
from pathlib import Path

from handoff_contracts import a, o, neg, eq
from handoff_evidence import Evidence, substitute
from starvation_verify import StarvationSpec, premises, explicit_successor
from progress_v16_verify import rr_distance
from verify_handoff import full_goals, source_manifest
from proof_run import tracked_report
from local_bounded_arbitration import LocalArbitration, NONE, disj

ROOT = Path(__file__).resolve().parents[1]
STRIDE = 8


def linear_bounds(cores, lines):
    if any(type(x) is not int or x < 1 for x in (cores, lines)):
        raise ValueError("Positive core and line counts required")
    actors = cores + lines + cores * lines
    rank = STRIDE * cores + STRIDE - 1
    # Rank+1 complete rounds, plus initial partial round, two round lengths
    # to ask and two to complete. Round lengths are not physical cycles.
    grant = rank + 2
    completion = grant + 4
    return {
        "actors_per_round": actors,
        "pending_rank_upper_bound": rank,
        "pending_to_grant_round_lengths": grant,
        "busy_to_completion_round_lengths": completion,
        "pending_to_grant_serial_ticks": actors * grant,
        "busy_to_completion_serial_ticks": actors * completion,
        "amortized_useful_line_services_to_grant": amortized_service_bound(cores),
        "single_ack_local_completion_round_bound_if_local_gates_pass": 2*amortized_service_bound(cores)+5,
    }


def ite(cond,yes,no):
    return f"(ite {cond} {yes} {no})"


def count_flags(flags):
    return "(+ 0 " + " ".join(ite(flag,"1","0") for flag in flags) + ")"


def amortized_rank(m,l,c,nxt=False):
    """Potential paying for creation/removal of each shared copy only once.

    Phase credit pays for a single owner recall, response, grant and release;
    per-copy credit pays for both invalidation and acknowledgement.
    """
    mode_s = count_flags(eq(m.pl(l,"mode",i,nxt),"1") for i in range(m.n))
    acks = count_flags(m.pl(l,"ack",i,nxt) for i in range(m.n))
    recalls = count_flags(m.pl(l,"recall",i,nxt) for i in range(m.n))
    responses = count_flags(m.pl(l,"wb",i,nxt) for i in range(m.n))
    grants = disj(m.pl(l,field,i,nxt) for i in range(m.n) for field in ("grS","grM"))
    active = ite(eq(m.pl(l,"phase",nxt=nxt),"0"),
                 f"(+ 12 (* 4 {recalls}) {responses})",ite(grants,"8","4"))
    phase = ite(eq(m.pl(l,"tx",nxt=nxt),NONE),"0",active)
    queued = o(m.pl(l,"rqR",c,nxt),m.pl(l,"rqW",c,nxt))
    d = rr_distance(m.v(f"l{l}__rr_turn",nxt),str(c),str(m.n))
    return f"(+ {phase} (* 2 {mode_s}) {acks} {ite(queued,f'(* 20 (+ {d} 1))','0')})"


def amortized_service_bound(cores):
    # At most N queued distance credits (20 each), 17 active-phase
    # credits (single owner), and at most 3N shared/ack credits.
    return 23*cores+18


def amortized_backend_goals(m):
    """Independent obligations for the original, even single-ack, backend."""
    inv,T=m.inv(),m.T()
    steps=dict(m.steps())
    limit=amortized_service_bound(m.n)-1
    goals={}
    for l in range(m.k):
        prefix=f"l{l}::"
        internal=disj(f for name,f in steps.items() if name.startswith(prefix)
            and (name[len(prefix):].startswith(("net:deliver_","dir:accept_","dir:grant_","dir:start_"))))
        for c in range(m.n):
            p,pn=m.pl(l,"pending",c),m.pl(l,"pending",c,nxt=True)
            rank,rn=amortized_rank(m,l,c),amortized_rank(m,l,c,True)
            key=f"line{l}_core{c}_"
            goals[key+"amortized_rank_range"]=a(inv,p,neg(a(f"(<= 0 {rank})",f"(<= {rank} {limit})")))
            goals[key+"amortized_nonincrease"]=a(inv,T,p,pn,f"(> {rn} {rank})")
            goals[key+"amortized_strict_line_service"]=a(inv,internal,p,pn,f"(>= {rn} {rank})")
    return goals


class LinearArbitration(LocalArbitration):
    def __init__(self,m):
        super().__init__(m)
        self.bulk = {}
        self.expansion = {}
        for l in range(m.k):
            self.bulk[l], self.expansion[l] = self.make_bulk(l)

    def ready_ack(self,l,c):
        return a(self.m.pl(l,"ack",c),self.m.pl(l,"wait",c))

    def ack_ready(self,l):
        return disj(self.ready_ack(l,c) for c in range(self.m.n))

    def make_bulk(self,l):
        """Construct disjoint conditional patches from actual single-ack steps.

        Expansion checks evaluate each original full transition on the explicit
        intermediate states, including every frame. No fresh data is invented.
        """
        m = self.m
        original = {key:m.v(key) for key in m.keys}
        current = dict(original)
        changed = set()
        expansion = {}
        for c in range(m.n):
            name = f"l{l}::dir:accept_ack_c{c}"
            step = self.steps[name]
            patch = explicit_successor(m,step)
            updates = {key:patch[m.v(key,True)] for key in m.keys
                       if patch[m.v(key,True)] != original[key]}
            expected = {f"l{l}__{field}_{c}" for field in ("ack","wait","share")}
            if set(updates) != expected or changed & updates.keys():
                raise ValueError("Single-ack patch is not the expected disjoint update")
            if set(updates.values()) != {"false"}:
                raise ValueError("Acknowledgement update must clear the three bits")
            selected = self.ready_ack(l,c)
            following = dict(current)
            for key,value in updates.items():
                following[key] = ite(selected,value,current[key])
            mapping = {m.v(key):current[key] for key in m.keys}
            mapping.update({m.v(key,True):following[key] for key in m.keys})
            expansion[f"line{l}_core{c}_selected_microstep_legal"] = a(
                selected,neg(substitute(step,mapping)))
            expansion[f"line{l}_core{c}_skipped_microstep_stutters"] = a(
                neg(selected),neg(a(*(eq(following[key],current[key]) for key in m.keys))))
            current = following
            changed.update(updates)
        formula = a(*(eq(m.v(key,True),current[key]) for key in m.keys))
        return formula, expansion

    def is_ack_accept(self,name):
        return "::dir:accept_ack_" in name

    def choices(self,actor):
        if actor not in self.directories:
            yield from super().choices(actor)
            return
        l = self.directories.index(actor)
        ready = self.ack_ready(l)
        yield f"bulk_ack_{l}",ready,self.bulk[l]
        remaining = [name for name in self.service[actor] if not self.is_ack_accept(name)]
        for name in remaining:
            yield name,a(neg(ready),self.managed_guard(name)),self.steps[name]
        yield "idle_"+actor,a(neg(ready),neg(disj(self.managed_guard(n) for n in remaining))),self.stutter

    def named_relation(self,actor,name):
        return disj(a(guard,step,self.update_holds(label))
                    for label,guard,step in self.choices(actor) if label==name)

    def stage(self,l):
        m = self.m
        in_flight = disj(m.pl(l,field,c) for c in range(m.n) for field in ("inv","recall"))
        ack = disj(m.pl(l,"ack",c) for c in range(m.n))
        wb = disj(m.pl(l,"wb",c) for c in range(m.n))
        grant = disj(m.pl(l,field,c) for c in range(m.n) for field in ("grS","grM"))
        revocation = ite(in_flight,"7",ite(a(ack,wb),"6",ite(o(ack,wb),"5","4")))
        delivery = ite(grant,"3",ite(neg(eq(self.hold(l),NONE)),"2","1"))
        return ite(eq(m.pl(l,"tx"),NONE),"0",ite(eq(m.pl(l,"phase"),"0"),revocation,delivery))

    def rank(self,l,c):
        m = self.m
        queued = o(m.pl(l,"rqR",c),m.pl(l,"rqW",c))
        d = rr_distance(m.v(f"l{l}__rr_turn"),str(c),str(m.n))
        stage = self.stage(l)
        return ite(queued,f"(+ (* {STRIDE} (+ {d} 1)) {stage})",stage)

    def obligations(self,l):
        """Actors that must still do useful work at the current phase level.

        If the target rank does not drop, this set cannot grow, and a tick of
        any member removes that member. This captures parallel revocations
        without counting N distinct acknowledgement events as N elapsed rounds.
        """
        m = self.m
        stage = self.stage(l)
        result = {
            self.directories[l]:disj(eq(stage,str(i)) for i in (0,1,4,5,6))
        }
        for c in range(m.n):
            result[self.channels[l][c]] = o(
                a(eq(stage,"7"),o(m.pl(l,"inv",c),m.pl(l,"recall",c))),
                a(eq(stage,"3"),o(m.pl(l,"grS",c),m.pl(l,"grM",c))))
            result[self.cpus[c]] = a(eq(stage,"2"),eq(self.hold(l),str(c)))
        return result

    def goals(self):
        m,inv,T = self.m,self.invariant(),self.transition()
        local = {
            "initial":a(self.init(),neg(inv)),
            "induction":a(inv,T,neg(self.invariant(True))),
        }
        normal = disj(a(guard,step,self.update_holds(name))
                     for actor in self.actors for name,guard,step in self.choices(actor)
                     if not name.startswith("bulk_ack_"))
        local["nonmacro_refines_original_or_stutter"] = a(inv,normal,neg(o(m.T(),self.stutter)))
        for l in range(m.k):
            local.update(self.expansion[l])
            bulk = self.named_relation(self.directories[l],f"bulk_ack_{l}")
            local[f"line{l}_bulk_removes_all_ready_acks"] = a(
                inv,bulk,self.nextify(self.ack_ready(l)))
            local[f"line{l}_bulk_guard_constructive"] = a(
                self.ack_ready(l),neg(substitute(self.bulk[l],explicit_successor(m,self.bulk[l]))))
        for actor in self.actors:
            available = [guard for name,guard,_ in self.choices(actor)
                         if name in self.guards or name.startswith("bulk_ack_")
                         or name=="idle_"+actor]
            local[actor+"_total_choice"] = a(inv,neg(disj(available)))
        for c in range(m.n):
            busy = m.cpu(c,"busy")
            bn = m.cpu(c,"busy",True)
            pending = disj(m.pl(l,"pending",c) for l in range(m.k))
            complete = disj(self.steps[name] for name in self.complete[c])
            ask = disj(self.steps[name] for name in self.ask[c])
            pn = self.nextify(pending)
            local[f"core{c}_busy_persists"] = a(inv,T,busy,neg(complete),neg(bn))
            local[f"core{c}_completion_clears_busy"] = a(inv,T,complete,bn)
            local[f"core{c}_command_identity"] = a(inv,T,busy,bn,neg(a(*(
                eq(m.cpu(c,field),m.cpu(c,field,True)) for field in ("op","target","expected","newval")))))
            local[f"core{c}_ask_creates_pending"] = a(inv,T,busy,ask,neg(pn))
            local[f"core{c}_tick_asks_or_completes"] = a(
                inv,self.relation(self.cpus[c]),busy,neg(pending),neg(o(ask,complete)))
        for l in range(m.k):
            needed = self.obligations(l)
            limit = linear_bounds(m.n,m.k)["pending_rank_upper_bound"]
            for c in range(m.n):
                p,pn = m.pl(l,"pending",c),m.pl(l,"pending",c,nxt=True)
                rank = self.rank(l,c)
                rn = self.nextify(rank)
                same = eq(rank,rn)
                held = eq(self.hold(l),str(c))
                hn = eq(self.hold(l,True),str(c))
                grant = disj(self.steps[name] for name,target in self.grants.items() if target==(l,c))
                complete = disj(self.steps[name] for name,target in self.completions.items() if target==(l,c))
                prefix = f"line{l}_core{c}_"
                ar,arn=amortized_rank(m,l,c),amortized_rank(m,l,c,True)
                local[prefix+"amortized_nonincrease_with_bulk"] = a(inv,T,p,pn,f"(> {arn} {ar})")
                # Bulk actions on this line must also pay at least one credit.
                bulk=self.named_relation(self.directories[l],f"bulk_ack_{l}")
                local[prefix+"amortized_bulk_strict"] = a(inv,bulk,p,pn,f"(>= {arn} {ar})")
                local[prefix+"rank_range"] = a(inv,p,neg(a(f"(<= 0 {rank})",f"(<= {rank} {limit})")))
                local[prefix+"rank_nonincrease"] = a(inv,T,p,pn,f"(> {rn} {rank})")
                local[prefix+"needs_some_actor"] = a(inv,p,neg(disj(needed.values())))
                local[prefix+"pending_departure_protected"] = a(inv,T,p,neg(pn),neg(a(grant,hn)))
                local[prefix+"actual_grant_protected"] = a(inv,T,p,grant,neg(hn))
                local[prefix+"held_persists"] = a(inv,T,held,neg(complete),neg(hn))
                local[prefix+"held_cpu_completes"] = a(
                    inv,self.relation(self.cpus[c]),held,neg(a(complete,eq(self.hold(l,True),NONE))))
                local[prefix+"held_ack_not_consumed"] = a(inv,T,held,self.steps[f"l{l}::dir:accept_gack_c{c}"])
                for actor,need in needed.items():
                    nn = self.nextify(need)
                    local[prefix+actor+"_no_new_need_at_same_rank"] = a(
                        inv,T,p,pn,same,neg(need),nn)
                    local[prefix+actor+"_tick_discharges_need_or_rank"] = a(
                        inv,self.relation(actor),p,pn,same,need,nn)
        return local

    def bulk_witness(self,evidence):
        """Local invariant-level (not reachable-trace) fan-in sanity check."""
        if self.m.n < 3:
            return None
        l = 0
        q = a(self.invariant(),self.ready_ack(l,0),self.ready_ack(l,1),
              self.named_relation(self.directories[l],f"bulk_ack_{l}"),
              neg(self.nextify(self.ready_ack(l,0))),
              neg(self.nextify(self.ready_ack(l,1))))
        positive = evidence.check("controls/two_ready_acks_one_tick",self.declarations(),q,expected="sat")
        single = self.steps["l0::dir:accept_ack_c0"]
        # Under the old single-ack rule, another ready ack can remain, so the
        # directory's obligation at the same phase level is NOT discharged.
        # This is an invariant-level countermodel, not a reachable bug.
        old = a(self.invariant(),eq(self.stage(l),"5"),
                self.ready_ack(l,0),self.ready_ack(l,1),single,
                self.update_holds("old_single_ack"),
                eq(self.nextify(self.stage(l)),"5"),
                self.nextify(self.ready_ack(l,1)))
        negative = evidence.check("controls/single_ack_fails_phase_discharge",
                                  self.declarations(),old,expected="sat")
        return [positive,negative]


def run(output,cores,lines,variant,candidate,timeout_ms=30000):
    bounds = linear_bounds(cores,lines)
    with tracked_report(output) as finish:
        m = StarvationSpec(cores,lines,variant,candidate)
        s = LinearArbitration(m)
        manifest = source_manifest()
        e = Evidence(output,timeout_ms)
        checks = []
        for prefix,d,g in (
            ("backend",m.declarations(),full_goals(m)|premises(m)|amortized_backend_goals(m)),
            ("linear",s.declarations(),s.goals()),
            ("clock",s.clock_declarations(),s.clock_goals())):
            for name,goal in g.items():
                checks.append(e.check(prefix+"/"+name,d,goal))
        checks.append(e.check("linear/initial_nonvacuity",s.declarations(),s.init(),expected="sat"))
        w=s.bulk_witness(e)
        if w is not None:
            checks.extend(w)
        w=s.concurrency_witness(e)
        if w is not None:
            checks.append(w)
        if any(hashlib.sha256((ROOT/name).read_bytes()).hexdigest()!=digest
               for name,digest in manifest.items()):
            raise RuntimeError("Proof sources changed during run")
        report={
            "passed":all(x["passed"] for x in checks),
            "cores":cores,"lines":lines,"variant":variant,"candidate":candidate,
            "scope":"Linear modeled-round bound, not linear serialized ticks or physical cycles; mathematical lifting with fresh SMT premises",
            "clock_assumption":"Each actor ticks once per round in arbitrary order; directory bulk-ack reduction costs one abstract tick",
            "bounds":bounds,"solver_version":e.version,"checks":checks,"source_sha256":manifest,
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


if __name__=="__main__":
    raise SystemExit(main())
