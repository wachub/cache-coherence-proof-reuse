# Frozen integrated constructive deadlock-freedom — 2026-12-31 IST

## Exact theorem

The controller is unchanged at `f1f324d47c56a7033fe4af4b0539eb23ff3805f1`.
Use its `parameterized_capacity.full_initial()` and `transition()`.
Let I be the eleven-family invariant established by
[C26 integrated induction](FROZEN_INTEGRATED_INDUCTION.md), and A its static
assumptions (positive finite N,L,D,Q,R,C,P,G, K >= 0, valid trap vectors and
the existing version-token architecture and scheduler). These parameters
are symbolic, including MESI/MOESI, TSO/PSO and WB/WT choices.

For every state s with A and I(s), and every valid unseen scheduler actor a,
there exist all legal transition choices (including any applicable recipient,
operation input, intermediate array definitions and successor state s') such
that the **actual scheduled outer transition** T(s,a,s') holds.

There are four actor classes: directory/line, network/line/core, CPU/core,
and backing-link/line/level. The mask invariant guarantees that some unseen
actor exists. Consequently every state reachable from initialization has a
successor; more strongly, no unseen actor can prevent the specified
bounded-round scheduler from completing a round. The old clock lemmas
establish exactly one visit per actor per round, so the scheduler-only round
length is N + L + NL + LD abstract actor ticks.

This is literal transition-system deadlock freedom and per-actor totality;
**idle ticks count as legal transitions**. It is not yet a proof that an
outstanding request or instruction cannot remain pending forever while legal
ticks continue. The tagged bounded-response/functional-progress theorem is
a separate remaining obligation. There are no physical-clock or RTL claims.

## Constructive proof

The new gate `tools/verify_integrated_totality.py` imports the actual
transition catalogue. It asserts exact equality to `transition()`,
then extracts next-state, mark, raw-memory and intermediate array
assignment equations from each of the 87 actual disjuncts. Every declared
state-next field is assigned, and the dependency graph of referenced
assignment terms is acyclic. Unreferenced auxiliary inputs can be chosen
arbitrarily. For normal CPU cases select the actual ROB idle or advance
alternative, and for speculative ask/idle select the ROB idle alternative.
The remaining 60 post-dependent constraints are proved under the dependency
cones of those equations. This constructs existence of a successor rather
than relying on SAT of a single sample or a necessary-only guard.

The pre-guard coverage is checked against the actual extracted guard,
not a manually asserted enabledness relation:

- **Directory:** both nested eviction preludes have shared acyclic
  intermediate assignments independent of recipient. Check exact source
  identity of the active guard disjunction / its complementary directory-idle
  guard, plus implication from each actual intermediate backend guard to its
  outer guard. If active, choose an existential valid recipient; otherwise
  choose zero. The first direct quantified query returned UNKNOWN; its
  checked factorization replaces that unsuccessful proof attempt.
- **Network and hierarchy:** actual guard coverage, including idle or flush,
  at arbitrary valid actor coordinates.
- **CPU:** cover busy architectural load/store/CAS ask, completion and idle;
  active speculative-read ask/completion/idle; ready forward/load/store/CAS/
  fence offers; head drain; no-offer idle; conflicting replacement start and
  wait; and exact planned drain/load/CAS/speculative-read issue after the
  conflict clears. External architectural offer fields are chosen as in the
  actual program-decoding variants. A nonempty forwarding match set has a
  youngest live index: the four finite-prefix base/step checks are generated
  from the actual source predicates, and mathematical induction on the
  nonnegative finite buffer length supplies this existential witness.
- **Actor availability:** check that the non-full mask implies a legal unseen
  actor exists. C26 supplies invariant preservation after any selected step.

The assembly is ordinary mathematical logic (DAG-defined witnesses, case
partition, finite-prefix induction, and reachability induction); the
individual nontrivial SMT implications are checked by Z3. No quantified
existential over whole successor arrays is assumed solved, no UNKNOWN is
accepted, and no independent solver-proof-object checker is claimed.

## Evidence and replay

Final run: Z3 4.13.3.0, 10s per query, 87 acyclic case witnesses, 106 UNSAT
(60 post-dependent constraints, 41 coverage checks, four finite-prefix
checks, one positive guard check), 2 expected SAT (actual initialized HALT
successor; counterexample to omission of the HALT variant in the
frontend-idle catalogue). All 108 expected results passed, no UNKNOWN.
The initial direct attempt was 93 UNSAT and 1 UNKNOWN, preserved separately.

```sh
python3 tools/verify_integrated_totality.py --output-dir /tmp/frozen-totality --jobs 4
```

The verifier binds the preceding C26 coverage artifact by SHA-256 and checks
its source hashes against the actual running source, the 87-transition
catalogue count and all 11 families. Its default induction evidence path is
the checked-in C26 report; for a local earlier run use
`--induction-evidence /path/to/integrated-coverage.json`. The new report
contains per-query digests and status, source hashes, proof hash, and the
C26 artifact digest. Filtered runs are explicitly marked incomplete.

- [Final coverage report](../proofs/evidence/frozen-integrated-induction/constructive-totality.json)
- [Initial direct attempt](../proofs/evidence/frozen-integrated-induction/constructive-totality-direct-attempt.json)
- [C26 induction report](../proofs/evidence/frozen-integrated-induction/integrated-coverage.json)
- [C26 fresh 17-module regression](../proofs/evidence/frozen-integrated-induction/integrated-regression.json)

The prior fresh full 3,202-check regression (and 27 separate TBE-derived
conclusions) is bound to the identical frozen source hashes; it is not
claimed as another execution in this task. No changes to any model module.
The remaining architectural bounded-progress theorem must compose actual
request/transaction service and replacement delay, buffer drainage and
architectural retirement/trap handling with this total scheduler.

**C28 follow-up (2026-12-31):** [End-to-end architectural bounded progress](FROZEN_BOUNDED_PROGRESS.md) now establishes bounded head retirement/trap and coherent publication of each accepted buffered store from the exact C26/C27 proofs. This is distinct from the C27 totality theorem itself, with explicit mathematical temporal composition and checked premises.
