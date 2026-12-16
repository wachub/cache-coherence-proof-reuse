# Mathematical rigour — kernel-checked quantitative proof contracts

## Current direction: SAT/SMT first (2026-12-16 UTC)

The user explicitly selected SAT/SMT as the primary verification methodology. Keep Lean as supplementary reusable mathematical background; do not prioritize migration or SMT-to-Lean translation unless a demonstrated fundamental bottleneck warrants it. A difficult quantified query is not by itself such a bottleneck: first try sound decomposition, sharper invariants, constructive witnesses and exact projections.

**Concrete improvement:** the capacity verifier had checked the first mini-ISA variant of each ordinary physical rule, even though the transition relation includes all variants. Commit f215dd98285c8be745981bbd88cecf61745aeb35 defines one shared normal_cases() catalogue and checks every variant for capacity induction, retained-plan induction and victim stability, with other applicable checks. Its summary records per-variant coverage. The first regression (49744133156) stopped earlier on UNKNOWN for a positive local eviction witness. Commit 5a16fb80b3786b70a97459b852c2c3fa91f0106e fixes the pre-state arrays to a concrete two-core queued write/shared-copy example; it retains the original local invariant and actual eviction relation and all symbolic universal checks. This is a local feasibility witness, not initialized reachability.

[Successful SMT regression 49744316493](https://github.com/wachub/cache-coherence-proof-reuse/actions/runs/49744316493): Z3 4.13.3.0, tested 5a16fb80b3786b70a97459b852c2c3fa91f0106e, 346 capacity checks over all 77 normal variants (previously 175 checks), 3,202 total expected SMT answers, 27 separately derived TBE conclusions. No protocol transition semantics or Lean proofs changed. This closes the representative-variant gap for these three capacity properties, not the broader integrated refinement, totality or temporal-proof gap. The next priorities are actual successor/coverage checks and independent SMT reference refinement, not new proof-assistant development.

## Evidence for the supplementary Lean theorems (2026-12-16 UTC)

The new proof development is [proofs/QuantitativeProgress.lean](../proofs/QuantitativeProgress.lean). Lean 4.19.0 (compiler commit 6caaee842e94) checked it and the existing Starvation, StarvationState and StarvationCounterexamples modules in [CI run 49742324585](https://github.com/wachub/cache-coherence-proof-reuse/actions/runs/49742324585), job 153233681453, tested repository commit `84b4d3ddadcf109af8235ea78fc114717e969cde`, new proof source blob `a1c3ab6b39668f81fd008e0e7825cb60d0800854`. All four modules passed. [Kernel output, source SHA-256 hashes and version artifact 16973116875](https://github.com/wachub/cache-coherence-proof-reuse/actions/runs/49742324585/artifacts/16973116875).

The new [quantitative Lean workflow](../.github/workflows/quantitative-lean.yml) pins the toolchain, treats compiler errors as failures, prints theorem axiom dependencies and rejects sorryAx/unexpected axioms. Eleven new principal theorem/counterexample declarations and six earlier declarations have printed axiom audits in the successful log. The only axioms reported are Lean's standard propext, Classical.choice and Quot.sound; projected_trace is axiom-free. No new protocol-specific axioms or admitted lemmas. These are conditional mathematical theorems, with explicit contract hypotheses. They are not the same as a complete Lean proof of the concrete processor.

The previous SMT regression of 3,031 expected checks (and 27 derived TBE conclusions) is separately recorded at [CI 49738873868](https://github.com/wachub/cache-coherence-proof-reuse/actions/runs/49738873868). No Python transition semantics were changed in this proof milestone, and no new complete SMT regression was run for these Lean-only changes. The concrete SMT validity-to-Lean bridge is still not machine checked.

## 1. Trace semantics and the exact time metric

Let S be a state type, A an actor type, and T(a,s,s') an actor-labelled transition relation. A trace x : Nat -> S and actor sequence a : Nat -> A satisfy T(a(i),x(i),x(i+1)) for every i and the initial predicate at x(0). This is a universal statement about legal infinite traces; it does not establish that a legal infinite trace exists. Initial satisfiability and constructive actor totality must be supplied separately.

Fix the *same* request across the argument (e.g. core, address, generation/ticket). Its pending predicate P(s) and response event R(a,s,s') refer to this request, not arbitrary traffic from that core. ResponseWithin(R,t,b) means there exists k<b with R at transition t+k. The last allowed response is at t+b-1 and the post-response state is t+b. This strict endpoint convention prevents an off-by-one when adding bounds. Time here is the number of abstract serialized actor ticks. A window may contain w such ticks. It is not a physical clock cycle or a measured elapsed latency.

## 2. Rank–obligation descent

The core theorem window_strict_descent assumes a natural-number rank rho, a predicate Need(i,a) and selected actor at each tick i. For a window [lo,hi), assume rank nonincrease. If equal rank, no new need may appear, and the chosen actor is absent from the successor's Need. Each relevant actor must occur within the window, and Need at hi must be nonempty.

Proof: if rho(hi) is not smaller than rho(lo), monotonicity forces equality at every intermediate tick. Pick any needed actor at hi. Coverage supplies a tick where it was chosen; discharge removes its need and noNew preserves absence up to hi. Contradiction. interval_preserved and rank_nonincrease_interval provide the finite interval induction. The proof does not count the number of actors or require that they tick in a predetermined order.

The state-machine adapter uses the more natural actual obligations: if a selected actor was needed, it is discharged; if it was not needed, noNew prevents its appearance. Thus unconditional post-tick absence at equal rank follows from the two checked cases. Omitting discharge admits the explicit kernel-checked no_discharge_counterexample (Unit actor always scheduled, rank zero, persistent need and no response). This is a counterexample to a weaker proposed proof rule, not an initialized coherence counterexample.

## 3. Quantitative theorem and partial rounds

bounded_response proves:

    pending(t), rho(t) <= B, w > 0
    and request persistence unless matching response
    and local nonincrease/noNew/discharge/nonempty while pending
    and coverage in each [t+j*w,t+(j+1)*w)
    => exists k < (B+1)*w: response(t+k).

Assuming no response in the claimed interval, persistence gives pending at all its states. Each complete coverage window strictly decreases the nonnegative rank. Inductively rho(t+j*w)+j <= B; take j=B+1 for contradiction. No well-foundedness axiom specific to the protocol is used.

The aligned-window assumption matters. In the actual round scheduler an issued request may arrive after some actors have already ticked. partial_window_response permits a first boundary b with t<=b<=t+w and coverage windows starting at b. If no response occurs before b, rank nonincrease and persistence retain the original ceiling there. The bound becomes w+(B+1)*w. The phase_rank_bound corollary substitutes B=8N+7 for the aligned case: (8N+8)*w. The partial-window theorem gives (8N+9)*w when the boundary delay is at most w. This matches the documented pending-to-grant round count under the corresponding concrete hypotheses, not an unconditional theorem for the full implementation.

compose_response formally adds two stage budgets A+B. First-stage handoff at i, second starts at i+1 and must respond within its B-tick interval. This is the correct convention for composing issue/ask/grant/completion or translation stages; if two stages overlap, this sequential bound can be conservative. The second stage must concern the same operation and must actually start at the handoff. No arbitrary inferred per-stage constants are built into the theorem. The previous 8N+13 issued-command bound, store-buffer, ROB/capacity and MMU response bounds still require model-specific handoff premises and coverage to be wired to these theorems.

## 4. State contracts, projection, and clocks

BoundedContract State Actor makes all premises fields of a structure: initial establishment, invariant preservation for *every* actual actor-labelled step, pending persistence absent matching response, local rank nonincrease, noNew, conditional selected discharge, nonempty Need. state_invariant proves the invariant on the initialized trace by induction; state_bounded_response specializes the generic theorem. Coverage and initial rank ceiling remain explicit trace hypotheses.

indexed_invariant formalizes pointwise composition: given a local invariant and preservation theorem, every global transition must prove a legal projected local step at the updated index, and equality of projected state at all other indices. Then global pointwise invariant preservation follows by case split. This is the exact mathematical pattern behind the TBE UNKNOWN resolution. It is not an automatic claim that a new rule has a suitable projection.

projected_trace maps a concrete initialized trace to an abstract trace with the *same actor sequence*. Concrete stuttering must project to a legal abstract actor-labelled step (idle is allowed only when the abstract rule permits it). projected_bounded_response additionally requires eventSound: an abstract response must be a matching concrete response. Merely preserving states or eventuality is insufficient. It preserves the same tick metric and coverage; many-to-one actor maps, multiple microsteps per abstract step and changes of window length need a weighted refinement proof not supplied here.

mark_implies_visited proves that a mark at the end of an initially empty accumulating visitation mask has a witnessing actual actor tick in the interval, provided a new mark implies either an earlier mark or that actor's selection. In a concrete clock use the final **pre-reset** mark: reset clears all stored marks. This lemma plus all-marked-at-reset implies coverage of a complete round. A further concrete finite-cardinality and total-enabledness argument is necessary to establish that a round terminates by exactly the advertised tick budget. The proof does not hide infinite delay in an abstract notion of a round.

## 5. Connection to actual current proof obligations

The table is a source-level applicability map, not a certified translation or import of solver truth into Lean.

| Lean premise/result | Existing symbolic evidence | Remaining bridge |
|---|---|---|
| Initial and inductive invariant | parameterized_progress.py: initial, per-rule induction | Same typed SMT-to-Lean state interpretation and trusted solver bridge |
| Natural rank ceiling | rank_range (0<=rho<=8N+7) | Integer-to-Nat conversion; exact index and pending interpretation |
| Pending persistence | per-rule pending_departure | Event identity must be matching grant for fixed request |
| Rank nonincrease | per-rule rank_nonincrease | Actual transition and valid actor domain coverage |
| Need monotonicity | per-rule no_new_need | Instantiate at arbitrary valid actor |
| Selected discharge | per-rule selected_discharge | Actor mapping must agree exactly |
| Need nonempty | some_actor_needed | Restrict actor type to one directory, valid lanes/cores |
| Projected controller steps | parameterized_refinement.py, actor-labelled simulation | Kernel-certified schema correspondence remains open |
| Arbitrary-line composition | parameterized_multiline.py, actual local projections/frames | Formal instantiation of indexed_invariant |
| Clock coverage | mark_exactly_selected, actual_actor_marked, reset_only_after_all_visited, round_covers_every_projected_actor | Finite cardinality, no-repeat, progress-totality and partial-boundary bridge |
| TBE pointwise line induction | parameterized_tbe.py, 27 derived entries with checked dependencies | Exact instance of indexed_invariant, not automatic Lean import |
| Full virtual/ROB/capacity progress | Individual local gates and older derived bounds | Audit every variant, constructive successor, handoff/actor/observation mapping and full scheduler |

The new kernel proofs reduce the handwritten temporal and logical part of the trust base. They do not reduce the need to check concrete transition formulas, exact variable binding, integer-array domain guards, all step variants or real scheduling assumptions. The previous symbolic SMT proofs have not been translated into Lean proof objects. No claim of a closed end-to-end hardware theorem.

## 6. Next concrete rigour milestones

- **Typed source-to-formula boundary.** Replace regex substitution in SMT generation by binder-safe terms or a checked translation, and map actual transition schemas into a common formal representation. Earlier VM witness parser errors are concrete motivation.
- **Concrete adapter proof.** Give a typed finite actor type (directory, lane, CPU), prove scheduler round termination/cardinality, and instantiate BoundedContract for actual parameterized control. Bind each proof obligation to exact rule/query hash and evidence. Distinguish trusting SMT answers from replaying certificates.
- **Independent architectural reference.** Specify visible memory, instruction semantics, translation, permission and fault events without sharing the implementation's decoder/next-state machinery; establish full trace refinement including weak memory and aliases.
- **Cross-layer composition.** Integrate TBE/VM with actual ROB/capacity, discharge full outer-transition coverage, enabledness, resource dependencies and event soundness. Separate virtual-to-physical access authorization from information-flow hyperproperties.
- **Proof quality.** Negative controls for missing persistence/discharge/coverage, initialized execution witnesses, source provenance and proof-dependency auditing. Do not confuse solver check counts with number of independently established theorems.

## Reproduction

With Lean 4.19.0 installed:

    cd proofs
    export LEAN_PATH=.
    lean -o Starvation.olean Starvation.lean
    lean StarvationState.lean
    lean StarvationCounterexamples.lean
    lean QuantitativeProgress.lean

The CI logs print axioms and archive source hashes. This proof development is a step toward a checked quantitative composition calculus (C01/C02/C09), not an assertion of novelty.
