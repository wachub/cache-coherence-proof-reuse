# Verification engineering: proof construction, reuse and audit

Companion to [ARCHITECTURE_PROOF_NOTEBOOK.md](ARCHITECTURE_PROOF_NOTEBOOK.md). This is an engineering playbook for future agents and researchers, not evidence of newly executed checks. Exact current feature sources and CI artifacts remain authoritative.

## 1. Choose the correct verification unit

Do not start by copying all 2,551 obligations. First determine which interface changes:

| Change | First proof obligations | Reuse target |
|---|---|---|
| Pure ghost/observation | Init, identity, frames, no new behavioral guard | Prior actual relation |
| New local metadata | Pointwise invariant, old-step frames | Other components' proofs |
| Restricted guard or arbitration | Old-step simulation, constructive successor, scheduler coverage | Safety; progress only after choice coverage |
| New micro-op with no observations | Architectural stutter, actual actor label, bounded stutter/credit | Reference safety and rank |
| Modified data update | Version/payload consistency, actual returned value | Control abstraction |
| Resource admission | Slot uniqueness, persistence, no circular wait, bound | Issued backend theorem |
| New topology/clock | Local assume/guarantee contracts, routing, actor service, fairness | Abstract rank scheme, not old numerical bound |
| New observable memory model | Independent reference machine and event relation | Coherence only; not old SC proof |

An invariant proof of a restricted relation is easy but may be vacuous if all steps are removed. Check that the scheduled relation is total over its reachable invariant for each selected actor, not merely that some action exists in the system.

### Standard proof contract

For old state o, extension e, parameters p, concrete rule T_new, observation projection pi, old invariant I, new invariant J:

1. Init_new => I(pi(s)) & J(s); separately check Init_new SAT.
2. I(pi(s)) & J(s) & T_new(s,s') => J(s') and I(pi(s')).
3. Under same premises, pi(s),pi(s') satisfy old step of matching event/actor, or specifically allowed stutter.
4. Architectural observations satisfy independent reference relation for the event (reference steps need their own enabling conditions).
5. For every required actor in a reachable state, construct a legal successor, including all extension fields and scheduling masks.
6. If a step departs pending/active state, identify completion/cancel/fault of the *same* tracked request.
7. For progress, prove rank/need or other well-founded descent with all interference and resource admission covered; then lift to traces.

Safety reuse by simulation is sound with an overapproximation of actual traces. Progress reuse also needs divergence sensitivity and matching scheduling assumptions: infinitely many new internal steps can preserve all safety but destroy liveness.

## 2. Concrete source map and expression discipline

The symbolic stack uses SMT-LIB strings rather than Python Z3 expressions. The helper modules are:
- parameterized_progress.py: A/O, eq/imp/ite, sel/store, valid, dist, stage, rank, need, rules, z3_eval.
- parameterized_line.py: B.F field map, invariant, rules, repl, nxt.
- parameterized_multiline.py: M.F/M.CPU, g/cpu, project, at, same, local_guard/local_idle, global_rule, scheduled_rule and clock.
- parameterized_weak_memory.py: W.CASES mapping frontend action to real backend name, extra guard and patch; cpu_contract/latest_contract and local_cpu_guard; combined clock, actor_for, schedule.
- Later wrappers use patchrel / effects / rule / flush / transition, with explicit frames on all remaining fields.

Use actual functions and current imports instead of reconstructing old transitions from prose. For an affected line x and arbitrary observed line ell, instantiate necessary invariants at x, ell, and any additional target/victim line. Avoid whole-global quantified invariants if only those instances are needed. For a CPU patch, distinguish acting u from arbitrary c. Ensure that a directory witness u is not mistakenly interpreted as the CPU actually scheduled. Declare parameters positive and relevant free indices valid at each gate, and prove all domain premises used by the lifting.

### Substitution and array pitfalls

B.repl is regex-based simultaneous text substitution. It is **not binder-aware**. A previous head-choice proof accidentally substituted idx inside the backend's lambda binder. Use unique free names and alpha-rename binders; only substitute free occurrences. Avoid sequential string replacement that turns x into an expression with another replaceable name. Test with nested lambda, forall, shadowed indices, pre/post suffixes and array-valued terms. For a production verifier, migrate to a typed AST with capture-avoiding substitution and canonical term serialization. This is proposed, not implemented.

SMT arrays are total over integers. Bound live queue prefixes and valid indices explicitly. Preserve or mask irrelevant cells intentionally; avoid comparing whole arrays if only valid-index equality is semantically required. A lambda compaction expression should preserve the unconstrained tail or deliberately define a canonical tail. Verify shift of identity, operands, value and order simultaneously. Prove finite maximum/minimum existence by base/extension induction or a separate finite-domain lemma, then use a witness in actual guard.

For a multi-step prelude, create explicit intermediate variables for only changed fields, frame the rest, prove intermediate invariant/projection, and substitute into the actual subsequent step. Do not assume the old rule is still enabled after the prelude. For multiple nested preludes audit substitution order, intermediate freshness and interactions.

### Diagnostic query shape

    pre = parameter_domains AND valid_indices
    context = pre AND required_old_invariant_instances AND new_invariant
    actual = guard AND all_next_state_assignments
    obligation = context AND actual AND NOT desired_postcondition

Check actual => reduced_contract separately before substituting that reduced contract in the induction. If desired_postcondition is already a conjunct of actual, an UNSAT implication is a wiring check, not an independent semantics proof. Label it as such. A tautological frame or false-guard query cannot stand in for coverage.

## 3. Solver techniques that have worked

| Technique | Why useful | Evidence/status |
|---|---|---|
| Per-schema queries, named gates | Localize the exact transition and invariant clause | All symbolic runners |
| Local invariant instances | Avoid unnecessary quantifier interaction | Multi-line and capacity |
| Pairwise order instead of neighbor-only | Avoid missing symbolic-length induction | Hierarchy invariant |
| Scalar nonlinear arithmetic isolation | Multiplication/rank arithmetic without irrelevant arrays | Weak-memory rank range originally UNKNOWN |
| Concrete SAT sanity witness | Quantified model construction can time out even when induction succeeds | ROB two-entry and dirty-conflict cases |
| Guard implications then reduced contract induction | Keep formulas narrow while proving actual supplies premise | Weak-memory and instruction layers |
| Shared context push/pop | Reuse declaration parsing and solver state; guard assertion leakage | Historical fast_verify.py |
| Exact-query content cache | Skip solving identical queries/configuration | Historical fast_verify.py and compositional_verify.py |
| Diagnostic UNSAT cores | Identify sufficient invariant clauses, independently recheck | Historical invariant_core_hints.py |
| Template-based effect inference | Learn within authored event vocabulary, reject incompatible changes | infer_ordering_contracts.py |

The latest symbolic runners call z3_eval with a fresh context per query. They are not yet integrated with the historical exact-query cache or dependency slicer. Do not conflate shorter development loops with measured solver acceleration. Historical measurements in FAST_SOLVER_PLAYBOOK.md and COMPOSITIONAL_VERIFICATION.md apply only to their exact fixed-size suites.

### Counterexample triage

- SAT on induction: inspect model, identify wrong transition vs too-weak invariant vs missing domain/bridge. A stronger invariant must itself be initialized and inductive. Never add an assumption solely to eliminate the counterexample.
- SAT on enabledness: check stale guard, resource cycle, impossible payload, missing witness, wrong actor, or unsupported environment input.
- UNKNOWN: save exact script and reason; isolate arithmetic/quantifiers; simplify using proved implications; use alternate solver strategies/timeout only as diagnostic. Never reinterpret UNKNOWN as UNSAT.
- Parser error: verify generated SMT syntax and declarations; Python compile check first; enforce exact solver output status. Old syntax and substitution bugs illustrate why typed generation is valuable.
- Unexpected UNSAT on a positive control: inspect consistency of Init and assumptions, and whether the proposed behavior was really permitted. For a meaningful positive test, start at Init and replay actual transitions, not just a satisfying invariant state.
- Mutation tests: remove one necessary mechanism and demand a violation; distinguish invariant-level negative model from initialized reachable trace.

Examples of useful mutant targets: omit grant protection; replace RR with arbitrary selection; drop payload update; allow PSO same-address reorder; remove bypass cap; allow younger overwrite of offer; choose stale rather than youngest producer; commit speculative write; discard dirty victim without writeback; allow two tags in same slot; suppress a selected actor's managed action; replenish speculation budget without head progress.

## 4. Proof reuse levels — do not mix them up

A. **Identical query reuse:** hash full normalized exact query plus declarations, options, Z3 version/build, timeout/seed as applicable. Only a previous exact expected result can be returned, labelled cached. Source hashes assist planning but cannot prove semantic equality. Include dependency changes and invalidation. Use a fresh release check.

B. **Lemma instantiation:** a proved abstract lemma may be substituted into concrete expressions after fresh applicability gates. Example CACHE_COMPOSITION_RULE.md: I=>K, I & B=>A, K & A=>P imply I & B=>P. Derived conclusion has zero new solver calls and is not another solver result. Historical 12 client lemmas reused 84 times and 240 derived local conclusions; no universal speedup established.

C. **Parametric theorem reuse:** symbolic N,L proof covers all legal sizes of the same transition schemas. Changed schemas need fresh induction and bridges. Same N,L parameterization is not source equivalence.

D. **Progress/refinement reuse:** retain abstract rank theorem if every actual new actor action is a legal old action, pending identity retained, and actor/obligation coverage unchanged. New microsteps may require a weighted simulation and revised bound. Reusing a progress lemma is not the same as rerunning the old solver suite.

E. **LLM knowledge reuse:** technique library and catalog prevent repeated discovery, but prose is not proof. Retrieve relevant code, exact obligations and evidence, then apply the theorem's hypotheses. Do not require full history ingestion.

### Proposed next implementation for automatic reuse

Create a typed contract inventory keyed by (component, state schema, observed event, actor family, property). For each query record reads, writes, invariant clauses, direct dependencies, parameters and source/query digest. Build a dependency DAG. A changed transition marks its induction, frames, observation, enabledness and rank gates stale; a changed invariant marks all consumers stale; a new actor marks scheduler/clock/coverage stale. Unknown action or dependency blocks release. Identical-query cache is safe even if slicing is conservative; a smaller dependency slice needs proof of sufficiency. Keep a full fresh regression as reference and compare selective results against it.

Measure cold versus warm versus single-feature delta; report solver calls, cache hits, logically derived applications, wall time, memory, obligation counts and gate-coverage outcomes. Use at least several repetitions under same solver/build/machine and include no-cache baseline. Measure agent retrieval separately by files/tokens and correctness of chosen reuse contracts. This automatic analysis for the symbolic stack is not yet implemented.

## 5. Integrated-model audit backlog (important before stronger claims)

These are source-review questions/gaps, not newly solved counterexamples. Each is a proposed audit target. The 2,551-check CI evidence is valid for its recorded queries; it is not by itself an exhaustive temporal proof of the outermost transition relation.

| Risk | Exact location | What to establish next |
|---|---|---|
| Full coverage across wrappers | parameterized_capacity.transition(), normal(); goals() uses next(S.variants(name)) | Enumerate all actual variants or formally establish factorization of the capacity/plan projection; check all outer steps including spec, wait and flush |
| Preludes compose correctly | E.prelude(), capacity.prelude(), atmid(normal) | Prove both intermediate invariants, hierarchy propagation, old progress projection and total enabledness after nested evictions, especially external eviction plus automatic conflict |
| Planned issue is really enabled | capacity.plan_guard(), reserve(), wait(), start_wait() | Existing gates include actual backend issue guard; additionally construct a successor of the full selected wrapper with exact pending operands, stage, ROB patches, clock and reservations. Prove no deadlocked idle after victim invalidation |
| Speculative occupancy projection | speculative_backend.projected(), inv(), normal(), spec_step() | Global invariant for active and inactive cores; preserve actual coherence occupancy while masking only architecture; every actual managed read choice has a successor and matching rank step |
| Candidate substitution and reference | ROB.candidate_map(), old_rule(), advance() | Check actual complete architecture/reference relation with private-state substitution; verify result/identity framing on all retirement variants; retain authoritative validation |
| Arithmetic and temporal lifting | rank/need and all timing docs | Mechanize actual round proof, then compose admission, dispatch, interference and publication; distinguish already-issued versus pre-issue; test bound off-by-one and initial states |
| Speculative optional work | ROB.work_relation(), speculative_backend.eligible() | Explicitly state no fairness of wrong-path work. Check at most one speculative miss and replacement plan per head; audit all replenishment paths and separate store publication priority |
| Finite capacity policy | capacity.tag(), inv(), prelude() | Beyond slot uniqueness, establish full reachable dirty conflict/refill traces, reservation/eviction interactions and no reacquisition while stalled |
| Nonvacuity of current layers | latest goals() SAT cases | Invariant-level SAT controls do not show complete reachable ROB/miss/replacement programs; add initialized trace/litmus and mutant replay suite |
| Trust chain | parameterized_line.repl(), source translation, ctypes Z3 | Typed term generation, proof replay/certificates where practical, and mechanically checked source refinement |
| Interface assumptions | combined clock and writeback macros | Replace dedicated logical actors with real shared finite queues, prove arbitration and microstep expansion; revise time metric |

Specific caution: some formulas in the latest suite assert a projection of a transition that was constructed with that exact projection, or a reference equation directly implied by the patch. These are useful consistency gates, but they should be distinguished from new semantic bridge obligations and independent cross-checks. Likewise a successful old regression after adding an outer layer does not show every old theorem applies to all outer traces without the bridge and enabledness proof.

## 6. Recommended proof and CI workflow

- Read AGENTS.md then the technique library; select a catalog ID and run composition_inventory.py for relevant sources and evidence.
- Record baseline commit and exact property. Make smallest change; leave historical snapshots untouched.
- Run Python compile and local targeted gates before launching complete workflow. If remote-only, push the smallest diagnostic fix and inspect logs by commit.
- For new symbolic module use --output-dir and --timeout-ms; emit exact SMT2, stdout, expected status, digest and summary. An initial failed run is evidence of work in progress, not a completed proof.
- Full release workflow: .github/workflows/hierarchy-weak-memory.yml. Inspect actual job logs and per-module summaries, not only green icon. Record tested commit/blob IDs and artifact link, not a later docs commit as source proof.
- Record proof status as solver-checked premise, derived mathematical consequence, independently mechanized theorem, initialized witness, local SAT witness, proposed or open. Never count derived conclusions as additional UNSAT results.

### Feature worksheet (copy for every extension)

    Feature / architectural motivation:
    Existing layer and affected transition families:
    Parameters and legal ranges:
    State added / observations / actor ownership:
    Changed resources and finite capacities:
    Reference semantics and linearization/retirement events:
    Old invariant/contract reused and exact applicability premises:
    New safety invariant and progress measure:
    Enabledness successor construction:
    Identity preservation / cancellation / exception behavior:
    Scheduler fairness assumptions and time metric:
    Expected positive traces and mutants:
    Local query names, full regression evidence, solver version:
    Actual status and remaining proof gaps:
    Reusable technique learned and catalog update:

This worksheet is a research record, not a substitute for source and proof evidence.
