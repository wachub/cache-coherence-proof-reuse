# Frozen integrated invariant induction — 2026-12-31 IST

## Scope and theorem

Frozen controller commit: `f1f324d47c56a7033fe4af4b0539eb23ff3805f1`.
The executable model is exactly `tools/parameterized_capacity.py`'s
`full_initial()` and scheduled `transition()`, not a new surrogate.
No protocol transition, scheduler or invariant imported from the model is edited.

Let `A` be the static context in `C.pre()` (positive finite core count N,
line count L, hierarchy depth D, store-buffer size Q, ROB size R, L1 slot
count C, program size P and register count G; K >= 0; valid trap vectors).
MESI/MOESI, TSO/PSO and WB/WT choices remain symbolic. The actor scheduler,
single outstanding backend command per core, version-token data abstraction,
atomic directory eviction preludes, direct-mapped private L1 and resident
shared backing levels are those of the frozen model. No bound on N or L is
introduced.

Let I be the conjunction of the following source predicates, universally
quantified over valid core or line indices where appropriate:

| Index | Predicate |
|---|---|
| Core | CPU wellformedness (pointwise M.cpu_inv) |
| Core | Store-buffer invariant W.cpuinv |
| Core | Architectural instruction, ticket and speculation invariant X.inv, including projected I.inv and S.inv |
| Core | ROB invariant R.inv |
| Core | Finite private L1 invariant C.inv |
| Core | Retained replacement-operation plan C.plan_inv |
| Line | Projected version-token coherence B.invariant |
| Line | Hierarchy row validity and private-WT currency H.hierarchy_inv |
| Line | Reference-payload agreement W.meminv |
| Line | Requested eviction interface E.einv |
| Global | Non-full scheduler mask not W.all_seen |

For every allowed parameter valuation:

1. A and full_initial imply I.
2. A and I and the actual scheduled transition imply I' for every
   legal actor and every successor.
3. Therefore all finite reachable states from full_initial satisfy I.
   Pointwise UNSAT with free valid observed indices proves universal
   preservation. The antecedent contains only sufficient instances of I,
   not an extra assumption restricting reachable states. The nonvacuity
   witness is intentionally fixed size; the induction queries are symbolic.

The generator asserts exact equality between the actual disjunctive transition
and the catalogue of 87 cases (77 normal variants, one speculative issue,
three speculative backend steps, four replacement start-wait cases, wait and
flush). Every one of the 11 families is checked against every case.

## Proof result

Z3 4.13.3.0. 11 initialization and 957 preservation obligations discharged;
one expected SAT initial-state witness. All 969 primary records covered.
The direct attempt gave 948 UNSAT, 1 SAT, 20 UNKNOWN. Replaying the exact
queries with larger timeout discharged 12 more. Three retained-plan goals
closed under reduced globally implied premises. Five directory goals closed
through a checked factorization of the actual transition, not a claim that
a timeout is UNSAT. The decomposition has 37/37 UNSAT checks, including the
wiring implications, the two prelude induction/frame lemmas, and the final
backend induction/frame lemmas for every directory case.

More explicitly, each relevant actual outer step entails the capacity
prelude, the explicit requested-eviction prelude operating on the resulting
intermediate state, and the final backend step. An SMT-checked affected-line
invariant at each intermediate state is fed into the next stage; SMT-checked
projection equality frames an arbitrary distinct observed line. CPU fields
are unchanged by preludes. The replacement-plan reduced premises are source
invariant instances; conditional instances at the intended target follow
because a waiting core has a valid target. The coverage checker regenerates
every stored SMT formula, checks its digest and its recorded result, and
fails if any primary goal lacks a complete proof route. Solver results are
trusted, not independently certified proof objects.

All 17 previous regression modules were also rerun: 3,181 UNSAT, 21 expected
SAT (3,202 primary expected results), and 27 separately derived TBE
conclusions. Two legacy capacity plan checks initially timed out and were
replayed with unchanged formulas at 60 seconds; both returned UNSAT. The
other modules passed their original timeout settings. The initial integrated
direct checks used 2.5s, replay 30s, reduced 18s, decomposition 12s. Parallel
execution and hardware affect timeouts. The connector export had an
extra final LF in the locally tested source files; removing just that LF
recovered the exact pinned Git blobs, and the coverage checker regenerated
the same queries from those exact sources.

## Reproduction

From the root of the proof branch (requires Python and libz3):

```sh
python3 tools/integrated_induction_gate.py --work-dir /tmp/frozen-induction --jobs 4
# Verify an existing complete run, including all exact query files:
python3 tools/integrated_induction_gate.py --work-dir /tmp/frozen-induction --check-existing
```

Artifacts: [coverage report](../proofs/evidence/frozen-integrated-induction/integrated-coverage.json),
[query index](../proofs/evidence/frozen-integrated-induction/integrated-evidence.tsv),
[legacy regression](../proofs/evidence/frozen-integrated-induction/integrated-regression.json).
The runner emits standalone SMT-LIB and status files to the supplied output
directory. The committed query index preserves every attempted result,
including UNKNOWN; it is not a proof object or an archive of all solver inputs.
The generator reconstructs those inputs. A machine-independent formal
certificate checker or solver-proof replay is not claimed.

## Deliberately excluded claims

This closes the integrated **invariant induction** gate. It does not prove
global enabledness/constructive totality of every scheduled case, whole-ISA
bounded response, unconditional termination, SC or full TSO/PSO trace
refinement, speculative writes, integrated MMU/TLB or multi-transaction
CHI-style TBE, correspondence to the historical fixed-core Python
payload model, RTL implementation, or cycle timing. The independently
checked TBE/VM modules are not integrated by this regression. The next
proof gate for the same frozen architecture is constructive totality of the
actual scheduled outer transition followed by tagged architectural
completion with explicit bounds and endpoints. Do not expand the controller
to address that proof gap.

**Follow-up (2026-12-31, C27):** [constructive scheduled actor-totality](FROZEN_CONSTRUCTIVE_TOTALITY.md) is now closed on the same frozen controller. The end-to-end tagged architectural bounded-response theorem remains open.

**C28 follow-up (2026-12-31):** [End-to-end bounded progress for the unchanged frozen model](FROZEN_BOUNDED_PROGRESS.md) is now verified at the SMT-premise and arithmetic/ghost-induction level, with explicit mathematical temporal composition. It gives symbolic head-retirement/trap and tagged coherent-publication bounds. It is not independent kernel replay.
