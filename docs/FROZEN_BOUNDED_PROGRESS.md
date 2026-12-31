# Frozen end-to-end architectural bounded progress — 2026-12-31 IST (C28)

## Exact scope and statements

Controller source: `f1f324d47c56a7033fe4af4b0539eb23ff3805f1`. The executable
system remains exactly `parameterized_capacity.full_initial()` and
`transition()`. Use C26's [integrated invariant](FROZEN_INTEGRATED_INDUCTION.md)
and C27's [constructive actor totality](FROZEN_CONSTRUCTIVE_TOTALITY.md).
No changes to controller, scheduler, resource capacities or program semantics.

For all positive finite N (cores), L (lines), D (backing levels), Q
(store-buffer capacity), R (ROB capacity), C (private L1 slots), P (program
size), G (register count), K >= 0 (PSO bypass cap), valid trap vectors and
the frozen mode choices (MESI/MOESI, TSO/PSO, WB/WT), define:

    T = N + L + N*L + L*D              abstract ticks per scheduler round
    B = 8*N + 13                      rounds, already-busy backend command
    W = 13                            rounds, retained replacement plan
    H = (Q+3)*B + 17*Q + 75           rounds, architectural head
    U = 24*N + 110                    rounds, next publication with nonempty buffer
    V = Q*(K+1)*U                     rounds, tagged buffered store

**Theorem A (architectural head).** For every maximal legal initialized trace,
every reachable state at index t, and any core c with stage != HALTED at t,
within H*T further actual transition ticks c either retires the architectural
head present at t or takes its synchronous trap. Formally, there exists
0 < d <= H*T with s_retired(c) + s_traps(c) increased from its value at t.
Until the first such event, the ROB head's dynamic ID, architectural PC,
register state and event counters are unchanged. The event is for the same
head (no bypass); HALT itself is retirement, but an already halted core has
no next-head guarantee.

**Theorem B (tagged coherent store publication).** If any accepted store is
live in a core's buffer at index t, its same ticket, address and payload
publish to coherent reference memory within V*T further actual ticks,
including when the core has halted. The ticket is tracked through compaction
and bounded PSO bypass. Publication removes it and writes its authoritative
payload to the corresponding coherent reference line. An architectural STORE
retirement by enqueue inserts precisely this ticket in the buffer; therefore
a head that completes by enqueue has coherent publication within (H+V)*T
ticks from the observation of that head. It may instead fault/trap, in which
case no store publication is promised for that faulting instruction. A fence
or CAS may wait for drainage, not DRAM persistence; a CAS may fail comparison.

These are uniform worst-case bounds, independent of particular workloads,
not estimates of expected latency, and deliberately conservative rather than
tight. All size parameters in the proof remain symbolic. The clock and all
progress premises are internal to the frozen model, not hypotheses about
an externally fair scheduler. No guarantee is made for optional younger
wrong-path ROB operations or program termination.

## Proof assembly

### Clock, exact rank bridge, issued commands

The clock relation visits each of the T distinct actors once per round,
resets exactly at full visitation, and forbids duplicate visits. C27 gives
a successor for every unseen actor. Hence no finite maximal run is stuck,
the delay to a boundary is <= T, and any specified actor ticks in <= 2*T
from any observation. In this idealized model a directory tick may perform
both eviction macros atomically.

For all 87 actual cases check that the actual outer step entails the
underlying backend step plus exact clock/actor. Directory cases entail
both precise intermediate prelude relations. C26's proved intermediate
invariants justify applying the base lemma, and fresh checks establish
that both preludes frame the abstract rank projection at every line.
For a relevant actor, check the projected abstract rule, including all
CPU issue, ask, completion/idle cases; an off-line CPU remains a legal
abstract CPU tick, not an unconstrained stutter. Distinct-line directory/
network and hierarchy actions frame the projected line and map to the
abstract other_line rule. The dir_idle local bridge is replayed from the
frozen source; its finite-minimum premise is supplied by the fresh
finite-prefix RR minimum proof and actual start-guard implication.
The abstract projected invariant and pending mapping are checked.

The abstract control proof (fresh `parameterized_progress.py` replay)
states for a persistent pending command: nonnegative rank at most 8N+7,
no increase, nonempty needed-actor set, no new need at unchanged rank,
selected needed actor discharges need at unchanged rank, and departure
is its matching grant. Same-rank complete round impossible: start with
empty visitation; inductively a visited actor cannot remain needed if
rank stays unchanged. All actors are visited at the end; nonempty need
contradiction. Thus after a possibly partial round there can be no more
than 8N+8 full still-pending rounds, and grant by 8N+9 round lengths
from any pending state. A busy nonpending command must ask or complete
by its next CPU tick (<=2 round lengths). After grant the abstract
protected phase persists until the matching CPU completion, at most
another 2 round lengths. The actual busy command retains its opcode and
target while busy; the abstract busy mask matches its actual command
on that line. This gives B=8N+13, also from arbitrary already-busy
reachable state, including speculative reads and store drains.

The fresh active-transaction rank proof (`parameterized_eviction_service.py`)
has stage rank 1..7 with the same round reasoning. Remaining release
to idle occurs within 9 round lengths. This is the actual projected
transaction on the victim line, not a new fairness premise.

### Retained replacement

If a core is waiting, it is not busy. Its plan kind, exact operands,
target and tags are unchanged while waiting. An already active transaction
on the valid conflicting victim line releases within 9 round lengths.
Only a directory start can move that line from idle into a new transaction.
At the next directory tick (<=2 round lengths) the actual capacity prelude
invalidates the conflicting victim before any subsequent start. The
invalidated victim cannot become resident while that plan remains waiting.
When conflict is absent the next selected CPU tick must exit waiting and
issue the retained target, within <=2 further round lengths. If there was
no conflict at observation, that last CPU obligation suffices. Thus
W=9+2+2=13. A planned drain can retire an architectural head on its
resume tick; persistent wait, not all exits, frames the head.

### Tagged head and interval-count induction

Assume no head event during a finite prefix starting with a nonhalted
head. Partition observed-core states into idle, waiting, drain busy,
architectural busy, speculative busy. The checked actual-case contracts
establish that while the head does not advance:

- its dynamic ID, PC and registers are unchanged; the two architectural
  event counters increment by exactly one at the first event;
- numeric stage rank (3 for stage 0, 2 for stage 1, 1 for stage 2 or 3,
  0 for HALTED) never increases; HALTED is not newly entered without
  retirement;
- committed buffer length cannot grow; a completed drain decreases
  it exactly once; a busy architectural read/CAS completion is an event;
- speculation credit never replenishes; a new speculative issue spends
  the one-per-head credit; active speculation itself implies used credit;
- a wait episode exits only into a backend issue; an idle selected CPU
  tick that neither starts waiting nor issues must lower the stage rank.

Checked ghost-counter base/step induction (no extra controller state)
tracks category entrances, completed drains and interior idle CPU ticks.
The actual-contract-to-ghost-step implications are separately checked.
There can be at most Q+1 drain-busy intervals (Q completions and one
possibly incomplete), one architectural-busy interval, one speculative
interval. Hence at most Q+3 busy intervals. Each exited wait creates a
new busy interval, so at most Q+4 waits including a possible unfinished
one. At most 2Q+8 idle intervals, since the number of idle intervals is
at most busy intervals + wait intervals + 1. At most three interior
idle CPU ticks decrease the stage rank. Every interval between such
ticks or a category exit is bounded by 2*T; the final partial interval
is treated the same. Busy intervals are bounded by B*T and waiting
intervals by W*T, including initially outstanding episodes.

Therefore any prefix without the selected head event has length at most
[(Q+3)*B + (Q+4)*W + 2*(2Q+11)]*T. Add one full round for strict endpoint
slack; the arithmetic certificate verifies this is H*T with
H=(Q+3)*(8N+13)+17Q+75. An arbitrarily long such prefix is impossible.

### Tagged coherent store

For a nonempty buffer in a prefix with no publication, the optional
credit cannot replenish, and any non-drain issue consumes it. A drain
command completing is a publication, so at most one drain-busy interval
in such a prefix. There can be one initial non-drain busy interval and
one additional optional non-drain issue, hence at most 3 busy intervals,
4 waiting intervals, 8 idle intervals, and at most one interior idle
credit-spending tick. This does not exclude HALTED cores. Separate
ghost-counter base/step and actual-to-ghost bridge checks pass.
The no-publication prefix has length <= (3B+4W+18)*T; with strict slack
U=3B+4W+19=24N+110.

For a live observed store position p and bypass counter s, rank
(K+1)p+K-s is nonnegative and < Q(K+1). Every other publication strictly
decreases the rank, while non-publication steps preserve it. Actual
ticket/address/data identity at the adjusted live position and absence
of the selected ticket after own publication are checked against every
outer case. The actual store-publish variants imply the precise source
buffer and ticket updates; hard compaction goals split into live-index,
tag, address and data equalities. Scalar effects/induction check the
PSO rank arithmetic, including the source bounds. The selected
store-publish effects update the authoritative coherent reference line.
With its store still pending the buffer is nonempty, so every U round
lengths there must be a publication. The rank implies at most Q(K+1)
publications including its own. Thus V=Q(K+1)*U. Exact actual enqueue
check provides the ticket at retirement and hence H+V when head
retirement is a store enqueue.

## Solver evidence, replay, and limitations

The final fail-closed coverage gate covers all **2,492 primary SMT
obligations: 2,475 directly UNSAT, 17 closed by checked decomposition**.
28+ separate resolution/ghost-bridge checks and 19 scalar arithmetic/
ghost-count induction checks; fresh abstract rank module 196 expected
results, active-eviction module 126 expected results (66 active-rank
checks), local rank refinement 35 expected results after an exact
60-second replay of its direct dir_idle UNKNOWN. Z3 4.13.3.0.

Earlier attempts are preserved. In particular an overweak prelude-frame
context and enqueue context produced SAT and were strengthened only
with the already-proved invariant; an overstrong waiting-no-advance
condition was corrected because the drain issue can advance on wait exit.
An unneeded concrete hold equivalence is not used: the proof uses the
abstract protected phase and exact busy projection. No SAT/UNKNOWN is
accepted as proving the final goal. The coverage checker regenerates
current formulas, checks source hashes and exact query identity, and
rejects any uncovered obligation. C26 and C27 artifacts are bound by
exact SHA-256 and source fingerprints. The prior 3,202-check full legacy
regression remains source-identical; only the specified rank/refinement/
eviction and scheduler gates were freshly rerun in this task.

```sh
python3 tools/integrated_progress_gate.py --work-dir /tmp/frozen-progress --jobs 5
python3 tools/integrated_progress_gate.py --work-dir /tmp/frozen-progress --check-existing
```

[Coverage](../proofs/evidence/frozen-integrated-induction/bounded-progress-coverage.json),
[failed/initial attempts](../proofs/evidence/frozen-integrated-induction/bounded-progress-attempts.json),
[resolution/bridge](../proofs/evidence/frozen-integrated-induction/bounded-progress-resolution.json),
[arithmetic and ghost induction](../proofs/evidence/frozen-integrated-induction/bounded-progress-budget.json).
Per-primary-obligation index: [1](../proofs/evidence/frozen-integrated-induction/bounded-progress-index-1.tsv),
[2](../proofs/evidence/frozen-integrated-induction/bounded-progress-index-2.tsv),
[3](../proofs/evidence/frozen-integrated-induction/bounded-progress-index-3.tsv),
[4](../proofs/evidence/frozen-integrated-induction/bounded-progress-index-4.tsv).

**Trust boundary:** this is a source-bound SMT verification of the local
premises and arithmetic/ghost induction, with explicit mathematical
temporal composition as above, using ordinary finite induction and the
checked rank/Need contracts. It is not a standalone kernel-checked
Lean theorem or independent replay of Z3 UNSAT proof objects. No extra
assumed fairness or unchecked architecture-specific response premise is
used. The guarantees concern the abstract version-token mini-ISA, not
full SC/TSO/PSO trace refinement, the historical fixed-core payload model,
speculative writes, integrated MMU/TLB/TBE, physical timing, real queues
and links, DRAM persistence, or RTL. Future work may improve the bound
or independently mechanize the proof assembly without changing the
frozen architecture.
