# Verification technique library — current symbolic model

**SAT/SMT first (user decision 2026-12-16).** The primary workflow is explicit symbolic formulas, UNSAT obligations and SAT witnesses, not manual Lean proofs. See [mathematical rigour and latest coverage audit](MATHEMATICAL_RIGOUR.md). Use shared actual-transition catalogues and check every applicable variant; never silently infer coverage from representative variants.

Start here for new architecture features. This is a navigation and reuse guide, not a certificate. The historical experiments and older tooling remain valuable, but are not the active integrated model. The earlier integrated architecture regression is [2,551 checks at 357323be](https://github.com/wachub/cache-coherence-proof-reuse/actions/runs/49658594339); the [latest combined regression](https://github.com/wachub/cache-coherence-proof-reuse/actions/runs/49732754370) adds 270 separate multi-TBE backend/clock checks and 27 derived conclusions. For the chronological research history and failed attempts, see [RESEARCH_RECORD.md](RESEARCH_RECORD.md). Consult the exact source and proof evidence before applying a technique.

For potential original contributions and the distinction between established methods and new conjectures, consult [RESEARCH_CONTRIBUTIONS.md](RESEARCH_CONTRIBUTIONS.md). It tracks candidate IDs and evidence, not a certification of novelty.

The [kernel-checked mathematical foundation](MATHEMATICAL_RIGOUR.md) now provides explicit Lean theorems for rank/Need, state contracts, matching-event projection, sequential response budgets and partial-round accounting. These are supplementary reusable lemmas; use them as reference for mathematical lifting, not a requirement to develop new Lean code. Concrete applicability must still be established.

## Deeper research notes (December 2026)

- [Architecture and proof notebook](ARCHITECTURE_PROOF_NOTEBOOK.md): complete layer map, failed approaches, rank derivations, architectural intuitions and transferable patterns.
- [Verification engineering](VERIFICATION_ENGINEERING.md): source-level recipe, solver heuristics, proof reuse distinctions, feature worksheet and integrated-model audit backlog.
- [Research extension roadmap](RESEARCH_EXTENSION_ROADMAP.md): planned features, concrete proof obligations, mutants, benchmark designs and possible methodology research.

The catalog now indexes 24 patterns. The notebook and engineering guide distinguish existing evidence from proposed extensions; no new proof results are implied.

## CHI-inspired resource extension track

See [CHI_TBE_EXTENSION.md](CHI_TBE_EXTENSION.md) for the separately developed finite transaction-buffer backend and actor clock. This does not replace the active integrated architecture; use its exact verified status and integration requirements. Reuse persistent identity and reservation patterns, but do not transfer old frontend/ordering proofs automatically.

For translation, TLB, protection and actual page-walker transactions, see [VIRTUAL_MEMORY_MMU.md](VIRTUAL_MEMORY_MMU.md). The virtual-request frontend is a separate wrapper of the physical memory-ordering model, not an integrated ROB/finite-capacity target.

## Read only what the task needs

Active entrypoint: `tools/parameterized_capacity.py` (transition(), full_initial()). Follow its imports only as needed. For new work, use the following map; do not read every historical snapshot.

| Task | Read first | Implementation |
|---|---|---|
| Permission/data changes | PARAMETERIZED_PROGRESS.md | parameterized_line.py, parameterized_bridge.py |
| Shared resource or many lines | PARAMETERIZED_MULTILINE.md | parameterized_multiline.py |
| Fair arbitration or latency | LINEAR_BOUNDED_ARBITRATION.md, PARAMETERIZED_PROGRESS.md | parameterized_progress.py, parameterized_refinement.py |
| Memory order, write policies | HIERARCHY_WEAK_MEMORY.md | parameterized_hierarchy.py, parameterized_weak_memory.py |
| Request identity and admission | INSTRUCTION_STARVATION.md | parameterized_instruction.py |
| Architectural state, traps, eviction | MINIISA_SPECULATION_EVICTION.md | parameterized_miniisa.py, parameterized_eviction_service.py |
| ROB, speculative traffic, capacity | ROB_SPECULATION_CAPACITY.md | parameterized_rob.py, parameterized_speculative_backend.py, parameterized_capacity.py |
| Solver mechanics and exact cache reuse | FAST_SOLVER_PLAYBOOK.md | fast_verify.py, benchmark_solver.py, invariant_core_hints.py |
| Handoff contracts | CACHE_COMPOSITION_RULE.md | cache_composition.py, verify_handoff.py |

All documentation paths in the table are under docs/ and implementations under tools/. The structured catalog is compositional_strategies.json; use composition_inventory.py with --strategy ID to inspect relevant evidence. Historical exact-query caching is not wired into the latest symbolic runners.

## Reusable patterns from the current model

### 1. Arbitrary-size pointwise induction (symbolic_index_projection)
Represent families of components by SMT arrays indexed by symbolic bounded integers, not by generating separate state variables for each N or L. Prove Init => I and I & T => I' at arbitrary observed indices; split affected index = observed index vs distinct. Nested line/core arrays allow one line invariant to be reused for all lines. Explicitly prove shared-state projection (busy and target) and cross-line frames. Example: parameterized_multiline.py project(), at(), same(), global_rule(), goals(). Do not infer arbitrary-size results from fixed-size checks.

### 2. Actor-labelled forward simulation (actor_labelled_rank_refinement)
Project implementation state to the smallest useful control abstraction: pending flags, transaction phase, RR pointer, outstanding obligations, busy state. Preserve the actual actor label (directory, network lane, CPU), request identity, rank and need predicates. Verify that every concrete step projects to a legal abstract step or legal actor-labelled idle; an arbitrary stutter on a required actor is not legitimate. Example: parameterized_refinement.py project() and parameterized_multiline.py joint_goals(). Payload/metadata may be erased only if the bridge is checked. Reuse the abstract theorem rather than rebuilding a global rank for every data-path change.

### 3. Rank + actor obligation progress theorem (rank_need_round_descent)
For a persistent pending operation define integer rank rho in [0,B] and Need(a). Check nonincrease on every still-pending step; nonempty Need; no new Need at equal rank; a selected needed actor loses Need at equal rank. With every relevant actor visited once per complete round, an equal-rank round is impossible: Seen(a) implies not Need(a), hence no Need remains at round end. At most B full pending rounds, plus boundary allowances. Also check departure is real completion, protected grant, stable identity, total enabledness and actual actor masks. Examples: parameterized_progress.py rank(), need(), goals(); proofs/linear_round_lemma.smt2; parameterized_eviction_service.py active_goals(). This is a reusable theorem schema, not yet a fully kernel-mechanized end-to-end theorem. Fairness is explicit, not physical clock time.

### 4. Compress phases and amortize work (phase_and_amortized_rank)
RR distance pays for transactions ahead of a request; a bounded phase rank pays for active transaction work. Bulk ready-ack reduction enables a constant-height phase rank. Alternative amortized potential counts shared copies, ack tokens and owner responses, preventing double charging invalidation work. See LINEAR_BOUNDED_ARBITRATION.md. For new resources (MSHRs, buffers, ports), identify what creates each obligation, what consumes it and whether it can be recreated while the tracked request waits. Bulk macros require legal refinement and resource/timing assumptions; do not equate one abstract tick with one hardware cycle.

### 5. Stable request + bounded interference (persistent_admission_and_budget)
Track individual offers with persistent latch/ghost tickets, immutable operands, mandatory ready admission, and no younger bypass unless bounded. If blocked, force a concrete drain/service step with an explicit decreasing resource rank. For PSO a tracked store at position p with bypass counter s has rank (K+1)p+K-s; every other publication decreases it. Derive a separate admission bound, service bound and publication bound. For speculative reads, one-per-head credit and empty committed buffer avoid unbounded interference. See parameterized_instruction.py, parameterized_weak_memory.py, parameterized_speculative_backend.py. Do not confuse CAS termination with lock success or an external unpresented instruction with a captured request.

### 6. Atomic prelude preserving old progress (projection_preserving_prelude)
At an idle transaction boundary perform a writeback/eviction prelude and then execute the original directory step on the intermediate state. Verify prelude invariant preservation, exact old control projection, same actor label, unchanged unrelated state, coherent data/version preservation, and constructive enabledness of the post-prelude ordinary step. This can preserve an issued-request bound without recomputing the whole old rank. See parameterized_eviction_service.py prelude(), rule(), active_goals() and parameterized_capacity.py prelude(), normal(). Macro may require real synchronization or additional ticks in a physical implementation; do not assume it is free.

### 7. Speculative state with authoritative validation (private_candidate_refinement)
Keep speculative candidate, ticket and result separate from committed state. Real speculative coherence reads use the old backend; project them out of architectural occupancy only, not out of coherence occupancy. A candidate never publishes a store or traps architecturally. At retirement validate against authoritative reference result; on mismatch take that result and invalidate affected younger candidates. This avoids unbounded replay by construction but does not prove an optimized pipeline or side-channel security. See parameterized_miniisa.py, parameterized_rob.py, parameterized_speculative_backend.py. Prove identity, all architectural frames, correct branch suffix handling, and actual backend choice coverage.

### 8. Persistent reservation plans (capacity_reservation_plan)
Separate physical slot reservation from the abstract line identity. Before issue, latch exact target and operand witnesses if the slot conflicts. Force eviction at a safe boundary, check dirty writeback, prove victim invalidity remains stable while stalled, and show planned actual issue guard becomes enabled. No other allocation may bypass the plan. See parameterized_capacity.py inv(), plan_inv(), start_wait(), reserve(). For associativity or multiple MSHRs add resource ownership/injectivity and demonstrate absence of circular waits. Direct-mapped private L1 proof does not transfer automatically to shared caches or set-associative replacement.

### 9. Data abstraction with authoritative payload (version_payload_refinement)
Use monotonically advancing version tokens for coherence freshness; separately map version to actual payload and reference memory. Equal values at different versions are legal; CAS compares values, not tokens. Check that each successful publication updates the payload map and latest token consistently, and that returned values use the current coherent token or youngest forwarded store. See parameterized_line.py and parameterized_weak_memory.py. Do not strengthen memory ordering merely by making all physical backing versions current.

### 10. Solve the smallest actual obligation (solver_query_decomposition)
Use one named query per transition/contract instead of a giant disjunction when debugging. Derive scalar contracts from actual guarded assignments, then prove reduced induction with those contracts; never assume unproved postconditions. Separate nonlinear rank arithmetic from quantified array hypotheses. Use small concrete SAT witnesses for local feasibility, and separate initialized/replayed traces for reachability. Watch substitution capture in generated SMT lambda/forall terms: substitute free parameters only, rename binders, test emitted syntax. Historical fast_verify.py implements shared context and exact formula caching; invariant_core_hints.py provides diagnostic UNSAT cores. A reduced formula must be independently rechecked and justified. UNKNOWN, parser errors, and missing obligations fail.

## Feature-addition workflow

1. Specify architectural observables, changed resources, actors, assumptions and the property being extended.
2. Select techniques from this guide/catalog, read their actual source and prior obligations, and state what will be reused versus re-proved.
3. Generate one-step guarded assignments with complete frames. Make unknown transition classification a hard error. Keep historical models intact.
4. Check initialization (including SAT nonvacuity), old-step/new-state induction, new-step/old-state induction, reference/actor simulation and all actual variant coverage. If using representative variants, prove the common backend/patch factorization or check every variant.
5. For progress, check constructive enabledness and scheduler coverage, then persistent identity, ranks/need, finite interference and bound arithmetic. Do not infer temporal progress from safety or from a restricted relation that could deadlock.
6. Run the affected local gates first; run the complete active CI regression before claiming a new integrated result. Record actual solver statuses, commit, configuration, query hashes/artifact, assumptions, and whether each conclusion is solver-checked or mathematically derived.
7. Add initialized positive and mutant counterexample traces where feasible; invariant-level SAT witnesses are not reachable traces. Investigate failed and UNKNOWN queries, never silently discard them.
8. Update this guide and compositional_strategies.json with any new reusable pattern, implementation paths, evidence and limitations. Keep AGENTS.md short at its top and direct future agents here.

## Research opportunities, not implemented claims

- Automated dependency slicing and proof-impact analysis for the symbolic stack.
- Shared solver sessions and exact-context cache for the symbolic runners; measure cold/warm time, number of fresh checks, and effect of each technique independently.
- Automatic rank/need contract generation and proof-carrying component composition.
- Full mechanization of temporal lifting, source correspondence, and exact integrated transition coverage.
- Mutation and reachable-trace coverage for recent layers, including resource-contention cases.

No solver speedup or agent-token savings is claimed without measurement. The integrated model still assumes dedicated actor lanes, atomic macros, one outstanding backend command/core, resident shared backing levels, and the defined mini-ISA; check the latest feature-specific scope before extending any guarantee.


## 2026-12-20 — Target-relative event ledger extraction and repair (C22)

Research-only implementation [source_progress_extraction](../research/source_progress_extraction/RESEARCH_NOTE.md), catalog strategy target_event_ledger_synthesis. From supplied stage/queue/Need templates and actual symbolic transition formulas, discover candidate equal-queue edges in small N, find SCC heights, then reject unless every symbolic-N local ledger and zero-charge Need premise holds. Bind candidate to source hash and check separately from synthesis; SAT/UNKNOWN violate universal obligations. Use countable ghost event rows and common actor-clock deadline to compose an elapsed-tick bound. Repair a failed selected-discharge by checking pointwise token-mask noncreation and loss, not by assuming bounded interference. Original bulk policy refines checked MESI/MOESI source; isolated single-ack control variant requires a fresh source bridge. No speedup or independent proof-object replay claim. Reproduction commands and exact status/hash evidence in research note; full integrated CI not run for this additive research artifact.


## 2026-12-20 — Phase-selective service composition (C23)

[Theorems, actual isolated shared-role wrapper, and evidence](../research/phase_service_composition/RESEARCH_NOTE.md), catalog phase_selective_service_composition. Prove flat residence using actor-specific bounded-service windows rather than a common global round; weighted phase costs pay for actual elapsed blocks, a target-prefix ledger pays for reset edges. For hierarchical RR prove service windows from invocation gaps/fanouts and persistent eligibility, with fresh actor/source/totality/clock obligations. Active versus queued phase cuts can improve the bound. Reuse source contracts only where source hashes, actual actor and cost correspondence match; the new scheduler's obligations are independent. Negative control frozen network pointer yields initialized source starvation lasso. Check symbolic obligations and retain unresolved UNKNOWN if present; no hardware timing or full integrated release inference. Variable-duration and credit/backpressure eligibility require additional discharges.


## 2026-12-20 — Independent German bounded-response benchmark (C24)

[External-source experiment, theorem, reproduction and measured evidence](../research/german_benchmark/RESEARCH_NOTE.md). Parsed all 12 guarded rules from pinned German control-only Murphi blob ef760c46592324d5d31e7095159c24fcf4c4ac9a, sharing restricted guard/assignment AST between execution and SMT. Hand-supplied local per-cache two-counter work certificate; isolated D/R/C scheduler with bounded RR service, not original unconstrained semantics. 64 symbolic counterexample obligations UNSAT (Z3 4.13.3.0, 0.942s); derived matching grant-send bound for all N>=1, B=(N+1)[3(2N+1)+6N²]+3N. Exact initialized finite oracle: N=2/3/4 maxima 43/82/133 vs B 123/309/627, 1,946/31,116/469,464 reachable states, 0.086/0.886/18.527s. N=5 state cap (800,001 discovered), B=1113 still covered. Stronger matched uniform-active bound at N=4=1032, 39.2% reduction; not superiority to published tools. Frozen receiver pointer yields reachable pending cycle. No main controller edits or integrated CI rerun; source correspondence of restricted adapter and proof temporal lifting trusted, manual templates; exact exploration vs sufficient certificate is not like-for-like precision. See C24 note for limitations and next experiments.


## 2026-12-20 — Agent-facing design gate and exact proof-impact replay (C25)

C25 consolidates C22/C23/C24 into [agent-facing bounded-progress design gate](../research/agent_progress/README.md) (`design.py`, `report.json` schema coherence-design-gate/v1). Rebuild every obligation from proposed source transitions; reuse only byte-identical SMT contexts with conclusive UNSAT in the same process/version, then force a full replay of a selected proposal. Inputs specify N/L, deadline (at selected N), and external one-outstanding-invalidation objective. In-memory external German SendInv guard proposal (serial vs original parallel vs disabled) preserves other rules/scheduler. At N=3: exact maxima 82/100/pending cycle, observed peak logical invalidations 3/1/0, 31,116/20,013/5,076 reachable states; serial satisfies cap and B=309<=400; 63/77 exact-goal reuse, 14 fresh, all 77 UNSAT on replay. Parallel violates cap, disabled fails active-enabledness with reachable nonresponse cycle. Project mode rechecks C22 105 and C23 196 gates (298 UNSAT +3 expected SAT), uses pinned 265 source premises without rerun; at N=3,L=2 common-round 362 and isolated shared-role 279 ticks are distinct schedules. Fresh-process replay 77 UNSAT; tampered AST digest rejected, deadline 308 rejected, 1ms 40 UNKNOWN/37 UNSAT yields inconclusive. Unit tests pass. No main controller or original proof edits. Existing local invariant/weights and candidate vocabulary supplied; no general synthesis, physical buffer/timing, independent proof-object replay, integrated CI, or published-tool novelty claim.

## Frozen integrated invariant induction (C26, 2026-12-31)

[Full theorem and replay](FROZEN_INTEGRATED_INDUCTION.md). For the frozen outer scheduled capacity model, generate every transition variant from the same source catalogue and assert exact equality with the actual disjunction. Check initialization and pointwise preservation of all 11 conjuncts against all 87 transitions; a finite collection of valid global-invariant instances weakens the antecedent soundly. If nested eviction/array formulas time out, check actual-wrapper-to-component wiring, intermediate affected-line invariants, and projection equality for every distinct observed line. This avoids loading all preludes into one quantifier-heavy solver query. A reduced context is admissible only when every premise follows from the global invariant plus static context. The gate rebuilds each query, validates recorded digest/status and exact coverage; UNKNOWN cannot close a goal. Fresh 969 primary records all covered and 3,202 existing regression checks all as expected after two exact-query replays. All 37 directory decomposition checks UNSAT. Reproduce with `python3 tools/integrated_induction_gate.py --work-dir /tmp/frozen-induction --jobs 4`. This proves invariant induction, not transition totality, trace refinement or tagged architectural progress.

## Actual scheduled successor construction (C27, 2026-12-31)

[Frozen constructive totality](FROZEN_CONSTRUCTIVE_TOTALITY.md). Extract the assignments for all next-state variables and referenced intermediate variables directly from each actual transition disjunct. Select a legal ROB idle/advance alternative, verify assignment DAG and dependency cones; the remaining non-assignment clauses must be checked under the guard and constructed assignments. Then prove **coverage of the extracted guards** for each valid unseen actor. An existential over arbitrary successor arrays is not needed. For the shared directory preludes, check exact source identity of recipient-existential active guards / their idle complement and individually discharge outer guard implications. For store forwarding, finite-prefix induction supplies the youngest matching index. Bind the previous integrated invariant result by exact source hashes. 87 acyclic successor definitions, 106 UNSAT, 2 expected SAT, no UNKNOWN. Reproduce with `python3 tools/verify_integrated_totality.py --output-dir /tmp/frozen-totality --jobs 4`. This rules out scheduler transition deadlock; idle ticks do not alone prove useful architectural progress.

## Frozen end-to-end quantitative progress composition (C28, 2026-12-31)

[Theorem and exact replay](FROZEN_BOUNDED_PROGRESS.md). First bind C26 simultaneous invariant and C27 constructive actor totality. For each of the 87 actual scheduled disjuncts establish backend relation and clock identity; check nested-prelude projection framing, local projection invariant, exact per-case actor-labelled abstract simulation, including off-line CPU idle (not unconstrained stutter). Finite-prefix RR minimum supplies directory-idle refinement premise. Replay abstract pending and residual-active rank proofs, derive busy <=8N+13, replacement wait <=13 round lengths. Then check all outer cases for exact head/tag identity, counter/phase/credit changes, waiting/issue/exit and victim service. Solver-check base and step of proof-only category/tally induction and actual-to-ghost implications; scalar inequalities compose lengths with strict endpoint slack. Separate no-publication credit tally and tracked PSO rank plus exact compaction/ticket/payload interface. 2,492 primary goals covered (17 decomposed), 29 resolution/bridge and 19 arithmetic/ghost induction checks; source-hash binding to C26 and C27. Reproduce `python3 tools/integrated_progress_gate.py --work-dir /tmp/frozen-progress --jobs 5`. Bounds in abstract actor ticks, all positive symbolic architectural dimensions, no extra fairness. Explicit mathematical temporal composition, not independent SMT proof-object replay or physical implementation correctness.

## Independent architectural trace reference (C29)

For an integrated controller already covered by invariant induction, define an operational reference with only architectural state, committed queues and coherent memory, independently of cache/backend state. Project live queue contents rather than dead cells and check both post-state equality and exact event identity (equal payloads must not hide a missing event). Check every actual source case, including actor-domain and initialization obligations; when a concrete tick combines independent abstract actions, check a legal intermediate and exact macro decomposition. A latch-to-decode predicate is useful where atomic-operation operands are sampled earlier than retirement; establish it by actual-transition induction, not by assuming the desired reference event guard. The resulting local simulation supports explicit trace lifting; finite litmus tests/mutants serve as controls, not universal proof. [C29 scope and replay](FROZEN_MEMORY_REFINEMENT.md), `tools/architectural_memory_reference.py`, `tools/verify_integrated_memory.py`, `tools/integrated_memory_gate.py`. C29 covers 87 cases and 746 fresh queries; one-way mini-ISA TSO/PSO refinement, not an automated general abstraction-discovery algorithm or independent kernel theorem.
