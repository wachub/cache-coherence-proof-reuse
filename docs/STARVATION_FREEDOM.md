# Conditional starvation freedom

The new result says: **every issued architectural Read, Store or CAS eventually
completes, provided the scheduler satisfies the fairness conditions below.**
Other cores may continue issuing operations. The proof has no execution-length
bound and imposes no finite set of data values or fixed instruction sequence.
CAS success and comparison failure both count as completion.

There are two distinct checked parts:

1. `proofs/Starvation.lean` proves the general infinite-trace theorem in Lean.
   `proofs/StarvationState.lean` lifts local state-machine obligations through
   invariant induction to the first completion of the current request. The
   theorem is polymorphic in the state, core and line types.
2. `tools/starvation_verify.py` freshly checks the actual MESI/MOESI local
   obligations, full invariant induction and safety using Z3. The concrete
   release checks four cores and two/three lines, both protocols and both
   acknowledgement handlers. It does not replace the concrete transitions with
   a finite lasso abstraction. A stronger **proof invariant**, described below,
   is checked; initialization, state layout and transition formulas are unchanged.

This is a conditional temporal proof with trusted SMT premises. The Python
SMT encoding, interpretation of SMT formulas as the Lean contract fields, and
Z3's UNSAT answers are trusted. SMT proof certificates are **not** replayed in
Lean. It is therefore not an independently kernel-checked encoding of the entire
original concrete system. The general state-machine/temporal reasoning itself
is kernel checked, rather than only documented mathematics.

## Exact fairness conditions

For a trace `s(0), s(1), ...`, enabled predicates refer to `s(t)` and firing
predicates refer to the actual relation between `s(t)` and `s(t+1)`.
Stuttering is allowed. Fairness is an assumption restricting infinite traces,
not a scheduling algorithm implemented by this change.

- **Weak fairness for each line's combined internal event.** This is the
  disjunction of all servicing actions (`net:deliver_*`, `dir:accept_*`,
  `dir:grant_*`, including pairwise acknowledgement consumption) and directory
  starts with their actual round-robin selection guard. If that combined event
  remains enabled forever, it must occur infinitely often.
- **Weak fairness for each core's ask event.** This is the disjunction of its
  actual `ask_read` and `ask_write` actions over all configured lines.
- **Strong fairness for each core's completion event.** This is the disjunction
  of its actual Read/Store/CAS completion actions. If completion becomes enabled
  infinitely often, it must occur infinitely often.

These are the precise event groupings used by the theorem. This verifier does
not silently identify weak fairness of a disjunction with weak fairness of its
individual members, or inherit a different fairness premise from an old report.

Strong completion fairness matters: another core can revoke a delivered
permission before the CPU completes its operation. Completion opportunities may
recur without remaining continuously enabled. Weak fairness alone permits
ignoring all such opportunities. `StarvationCounterexamples.lean` kernel-checks
that temporal distinction and an indefinitely stuttering pending request when
internal fairness is removed. These are abstract fairness counterexamples, not
new reachable MESI/MOESI lasso certificates. The historical v1.5 reachable lasso
and payload stall remain historical results for their original model.

## Rank and proof steps

For a pending request from core `c` on line `l`, let `R` be the existing internal
transaction-service rank, `d` the cyclic distance from `rr_turn` to `c`, and
`B = 9 + 4 * cores`. The request rank is

```text
queued request:     B * (d + 1) + R
already servicing: R
```

`B` exceeds the maximum service rank in the configured invariant. Starting a
different request reduces cyclic distance enough to pay for the new service
rank. Starting the selected request removes its queue-distance component.
Servicing steps decrease `R`. New requests and activity on other lines cannot
increase the rank of an existing pending request. The verifier checks these
facts against **all actual transitions**, including speculative frontend actions.

The Lean proof establishes:

1. If a request stayed pending forever, line internal enabledness and weak
   fairness would force strict decreases of a nonincreasing natural-number
   rank indefinitely. This is impossible.
2. Pending requests persist until a grant is delivered. Therefore every pending
   request eventually receives a grant, yielding a CPU completion opportunity.
3. A busy CPU without a pending request can ask or complete. Weak ask fairness
   and recurring grants force recurring completion opportunities if it never
   finishes. Strong completion fairness then forces completion.
4. Busy persists until completion. The proof selects the first completion and
   keeps busy true throughout the interval. Concrete transitions preserve
   operation, target, expected CAS value and new value throughout that busy
   interval, and cannot issue a replacement command while busy. The separate kernel-checked command-identity lemma lifts that
   one-step preservation through the interval: this completion belongs to the
   same issued command.

The state-machine adapter uses integer ranks converted with `Int.toNat`.
Nonnegative pending ranks and strict integer descent imply strict natural-number
descent whenever pending persists; this conversion is checked in Lean.
The abstract theorem is parameterized by arbitrary core/line types, but its
concrete round-robin rank premises are checked at selected finite counts.
There is **no all-core/all-line concrete induction theorem** in this release.

## Proof-only invariant strengthening

The inherited invariant admits states that mix an active read grant with a
pending CPU write/CAS (or an active write grant with a CPU read). Those states
make “delivered grant enables completion” false even though they are excluded
by the actual initialization and transitions.

The strengthened invariant says: when a core has a pending request, owns the
active transaction, and no longer has a queued request on that line, its
transaction kind agrees with the CPU operation. Read kinds 1/3 serve Read;
write kind 2 serves Store/CAS. The queue condition is essential because an old
grant acknowledgement can coexist with a newly queued command.

Initialization and complete transition induction are rechecked with this
strengthening for every configuration. A SAT query with the old invariant
demonstrates why the extra fact is needed; it is **not** presented as a reachable
protocol bug. Another SAT negative control disables round-robin selection and
violates pending-rank nonincrease. Both must be detected for the run to pass.

Enabledness is also checked constructively: each claimed effective guard must
admit an actual successor with an explicit assignment for **every** next-state
field, and each actual event step must imply that guard. Missing, conflicting or
cyclic next-state assignments cause a hard failure. This avoids relying on a
guard that has no satisfiable transition.

## Scope

- Covers busy, issued architectural operations, including confirmed FIFO stores
  **after issue** and speculative reads **after replay issues an ordinary read**.
  There is no promise that unconfirmed or repeatedly squashed speculative work
  retires. Waiting for speculative confirmation/issue/fast retirement needs
  additional frontend fairness and stability premises and is outside this theorem.
- The two private speculative store slots and one speculative read per core are
  retained. Unrelated speculative activity is included in the preservation checks.
- Generalizes over arbitrary workloads and infinite execution length at the
  concretely checked sizes. The abstract theorem can be instantiated at other
  sizes only after establishing its concrete premises there.
- Does not establish full sequential-consistency trace refinement, arbitrary
  implementation/certificate transfer, RTL correctness, a real-time latency
  bound, or progress under a scheduler that ignores the fairness requirements.
- This is a separate temporal check. An old successful safety-composition run
  does not acquire this result automatically.

## Reproduction and evidence

Reference tools: Python 3.12.3, Z3 library version 4.8.12.0, Lean 4.19.0 (commit
`6caaee842e94`). Lean is an additional proof dependency. The pinned toolchain
name is in `proofs/lean-toolchain`; see the [official Lean installation guide](https://lean-lang.org/install/manual/)
or the [official 4.19.0 release](https://github.com/leanprover/lean4/releases/tag/v4.19.0).
Use `--lean /absolute/path/to/lean`, set `LEAN_BIN`, or put `lean` on PATH.
The temporary verification installation used here is
`/tmp/lean-4.19.0-linux/bin/lean`; it is not a permanent system installation.

```bash
export LEAN_BIN=/absolute/path/to/lean
python3 tools/starvation_verify.py --cores 4 --lines 2 3 \
  --variant both --candidate both --output-dir /tmp/starvation_checks
python3 -m unittest discover -s tests -v
LEAN_BIN="$LEAN_BIN" python3 tools/verification_gui.py
```

The GUI's **starvation** mode and **Starvation freedom** preset run the kernel
theorem and all concrete gates for the selected protocol/handler/counts. The
result and Rule & evidence tabs show fairness, trust boundaries, source hashes
and negative controls. No Lean installation, solver timeout/unknown, failed
kernel check or changed source during the run can produce a passing certificate.
The script has no solver-result cache.

`summary.json` records exact configurations, solver/prover versions, timeout,
seed, every query result/hash, source hashes and proof dependencies. Standalone
SMT-LIB files, Lean compiler output and initialized Read/Store/CAS-success/
CAS-failure traces with independently replayed SAT paths are saved alongside it.
Each successful trace ends quiescent, so it has a fair idle-stuttering extension;
the full initialized traces provide a nonvacuity check without assuming the
proof invariant in their search.

The compact release record is [results/starvation_freedom.json](results/starvation_freedom.json).
Lean proofs contain no unfinished placeholders or added axioms. Reported
dependencies are Lean's standard `propext`, `Classical.choice` and `Quot.sound`.
