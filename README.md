> **CAV public working manuscript:** [View the latest compiled PDF](https://github.com/wachub/cache-coherence-proof-reuse/blob/preview/cav/CAV-Paper.pdf) · [LaTeX source and build instructions](paper/cav/README.md) · [Build status](https://github.com/wachub/cache-coherence-proof-reuse/actions/workflows/cav-paper.yml) · [Evidence and revision](https://github.com/wachub/cache-coherence-proof-reuse/tree/preview/cav). The PDF is updated only by successful builds on the canonical source branch, `main`.

> **Repository workflow:** [Branch, milestone and CI policy](docs/REPOSITORY_WORKFLOW.md). Source, proof evidence, and manuscript are kept together on `main`; `preview/cav` is generated output only.

> **Immediate TODOs (2027-01-01):** [Ordered roadmap and acceptance criteria](docs/RESEARCH_EXTENSION_ROADMAP.md#0-immediate-todos--user-selected-priorities-2027-01-01-ist) — (1) [completed: frozen architectural TSO/PSO refinement (C29)](docs/FROZEN_MEMORY_REFINEMENT.md), (2) multiple concurrent outstanding transactions per core, (3) finite interconnect resources, credits and backpressure. The [frozen C26–C28 proof](https://github.com/wachub/cache-coherence-proof-reuse/blob/3f94860eecb2577645654b9204a5e3bb015dd5b9/docs/FROZEN_BOUNDED_PROGRESS.md) remains the baseline; P2 is scoped-closed in C35 (multiple allocating requests, checked completion, ordered publication and derived progress); general integrated P3 remains open; C31 supplies configurable transport and C32 the restricted integrated multi-request foundation, C33 the quiescent permission-batch extension, and C34 actual permission/foreground overlap (not full unrestricted P2). C29 preserves all controller sources and provides the trace-inclusion proof for the frozen mini-ISA, not a commercial ISA or language-level refinement.

> **C30 — Finite shared multilevel caches (separate verified extension):** [theorem and replay](docs/FINITE_SHARED_CACHE.md). Arbitrary depth and independently parameterized finite capacities, direct-mapped non-inclusive all-write-through shared levels. Exact tick-preserving refinement carries C26–C29 guarantees and abstract bounds; 1,398 conclusive SMT checks including an initialized 862-tick trace with RAM, L2 and L3 grants. The frozen controller stays unchanged. Shared-level WB capacity and distinct cache-hop latency remain open; C31 below adds conservative optional finite transport.

> **C31 — Optional finite interconnect (separate verified extension):** [configuration, theorem and replay](docs/CONFIGURABLE_TRANSPORT.md). Abstract bypass or explicit FIFO transport, independently symbolic capacities per packet type (zero = unbounded). Serialized epochs with reserved endpoint lanes; all C30 guarantees transfer, with explicit-mode bounds multiplied by `18*N*L+19` and abstract bounds unchanged. 377 fresh conclusive checks. Arbitrary-size multi-transaction/overlapping NoC resources remain open.

> **C32 — Integrated multi-request window (restricted P2 milestone):** [theorem, architecture and replay](docs/MULTI_REQUEST_WINDOW.md). Symbolic total `J` commands/core: one reserved authoritative allocating lane plus `J-1` nonallocating coherent read-around TBEs; real overlapping reads and one store drain, independent tagged response completion, dependent private ROB operand view and validated data. All C31 guarantees transfer; old C30 bound multiplier is `1+H+N*(J-1)`, `H=0` or `18NL+18`, and each admitted probe completes/discards within three times that multiplier. 4,872 fresh conclusive checks. Concurrent allocating demand/write TBEs and generalized integrated P3 remain open.

> **C33 — Concurrent allocating permission batches (restricted P2 milestone):** [architecture, proof interface and replay](docs/ALLOCATING_REQUEST_BATCH.md). Symbolic optional `T` allocating slots/core (zero disables), actual simultaneous allocating read/RFOs, private-slot reservations, persistent identity, out-of-order ownership completion and frozen TSO/PSO data publication. 3,395 fresh expected SMT outcomes, source-linked cut and rank interfaces. The old C32 path remains unchanged. Batches are restricted to quiescent cuts; unrestricted overlapping architectural demands and general P3 remain open.

> **C34 — Overlapping allocating permission engines (restricted P2 milestone):** [architecture, proof interface, derived bounds and replay](docs/OVERLAPPING_ALLOCATING_REQUESTS.md). Removes C33's global foreground-quiescence requirement during service using line leases, physical-slot exclusion and writeback authority escrow. Symbolic optional T allocating permission slots/core; a real old store publishes and another instruction retires with two additional same-core RFOs active, one later completion is stale. 3,075 fresh expected SMT outcomes; 127 actual case labels. Finite epoch budget `NT+2(8N+20)L(2N+1)+1` for T>0, zero disabled, and conservative derived old-clock dilation `1+B`. Source proofs preserved. Full independent concurrent demand/architectural publication, continuous admission and integrated shared physical P3 remain open.

> **P2 proof-engineering audit (2027-01-02):** [completion/retirement contracts and replay](docs/P2_COMPLETION_CONTRACT.md). Proof-only work on unchanged C34: 127 actual labels reduce to three ticket-effect classes; four generic ticket obligations reduce from 508 to 12. 99 fresh expected SMT outcomes (96 UNSAT, three deliberate SAT controls). Persistent ticket relocation, physical versioned receipt validation, proposed local retirement macro and independent online TBE credit/issue contracts. Do not claim the new macro or continuous admission is installed. Next: bind actual allocating receipts to ROB/store tickets, verify the exact consumption and fallback interface, then per-line handoff/admitted-request and full architectural progress. Retain C29 and serialized ordered publication; no P3 expansion.

> **P2 local composition (2027-01-02 IST):** [proof-only contracts and integration order](docs/P2_LOCAL_COMPOSITION.md). 91 expected checks (87 UNSAT, four SAT controls), no frozen C34 transition changes. Disjunctive ROB footprint reduces all 127 labels to three effects; version history to four. Explicit preimages establish monotone IDs/no resurrection, historical payload prefix permits disposable receipt capture and preservation (H=0 disabled). Local take/return transfers one line without unrelated pool drain; distinct locally ready returns commute. Next implement capture, checked consumption and fallback; install local handoff with actual scheduling/guard coverage, prove conflict-local fair admission then integrate architectural memory and bounded progress. Full P2 and P3 remain open.

> **C35 — Online allocating requests (P2 scoped closure):** [architecture, integrated SMT interfaces, quantitative bounds and replay](docs/ONLINE_ALLOCATING_REQUESTS.md). 130 actual labels; T independently parameterized allocating TBEs/core, H optional result receipts/core; rolling local take/return, checked architectural load retirement or old-path fallback, stable store-ticket publication through the original ordered arbiter. Finite core/line admission charge between source ticks and forced four-stage clock give derived admitted-TBE and end-to-end head/publication bounds under continuous unrelated activity. 770 symbolic checks (767 UNSAT, 3 intended SAT) plus 16,559 initialized trace checks, total 17,329. Old C26–C34 controller sources unchanged. P2 is closed for this explicit architecture; optional uncredited speculative offers have no service guarantee, independent competing publication agents and shared finite overlay NoC are not claimed. General P3 remains open; bounds use source-pinned SMT premises and mathematical composition, not independent kernel temporal proof objects.

> **Verification policy: SAT/SMT first.** The primary method is symbolic transition-system verification, explicit counterexamples, induction and compositional proof obligations. Lean remains an optional supplement for established mathematical lemmas. See [current proof status](docs/MATHEMATICAL_RIGOUR.md) and [AGENTS.md](AGENTS.md).

> **Mathematical proof foundation:** [Kernel-checked quantitative progress and refinement contracts](docs/MATHEMATICAL_RIGOUR.md). Lean 4.19 verifies general trace, rank/obligation, projection, coverage and bounded-response theorems independently of the concrete SMT checks.

> **Virtual memory extension:** [Two-level MMU, finite TLB and user/supervisor protection](docs/VIRTUAL_MEMORY_MMU.md) — separate virtual-request frontend over the physical memory-ordering backend. See the document for verification evidence and integration limitations.

> **Potential research contributions:** [Idea-level research ledger](docs/RESEARCH_CONTRIBUTIONS.md) tracks candidate theories, algorithms, heuristics, evidence, related work and experiments needed to establish novelty. It complements the chronological record and practical technique library.

> **Research record (start here for the intellectual history):** [Chronological research notebook](docs/RESEARCH_RECORD.md) and [dated commit ledger](docs/RESEARCH_COMMIT_LEDGER_2026-12-16.md). This preserves failures, mathematical insights, corrections and evidence rather than presenting the development as a polished final result. The topical guides below remain useful for implementation.

> **CHI-inspired extension track:** [Multi-transaction backend and resource-credit design](docs/CHI_TBE_EXTENSION.md) introduces a separate symbolic version-token target with finite transaction slots, reserved credits and a line/core actor clock. It does not replace the integrated mini-ISA target. See its CI evidence and integration limitations before reusing guarantees.

> **For future coding agents:** Start with [the verification technique library](docs/VERIFICATION_TECHNIQUES.md) and [AGENTS.md](AGENTS.md). The [structured strategy catalog](docs/compositional_strategies.json) indexes both historical and current symbolic proof patterns, applicability gates and evidence. Use `tools/composition_inventory.py --strategy ID` for targeted proof planning; no proof transfer or solver speedup is implied by the index.
 
> **Research notebook:** [Architectural/proof lessons](docs/ARCHITECTURE_PROOF_NOTEBOOK.md), [verification engineering and audit](docs/VERIFICATION_ENGINEERING.md), and [extension roadmap](docs/RESEARCH_EXTENSION_ROADMAP.md) consolidate detailed reasoning, failed approaches, solver techniques and future experiments. The strategy catalog now indexes 24 patterns.

> **Parameterized ROB, real speculative coherence reads and finite private L1 capacity (2,551 SMT checks passed):** [docs/ROB_SPECULATION_CAPACITY.md](docs/ROB_SPECULATION_CAPACITY.md) documents dependency-aware out-of-order execution, authoritative retirement validation, actual speculative coherence commands, and automatic direct-mapped dirty replacement. [Successful full regression](https://github.com/wachub/cache-coherence-proof-reuse/actions/runs/49658594339). Issued backend progress is preserved; pre-issue replacement and speculative interference have separate derived allowances. One outstanding backend command per core and resident shared backing levels remain model restrictions.

> **Mini-ISA, speculative retirement, precise traps and bounded eviction (1,914 SMT checks passed):** [docs/MINIISA_SPECULATION_EVICTION.md](docs/MINIISA_SPECULATION_EVICTION.md) documents the abstract nine-opcode instruction set, private speculative candidate and validated retirement, branch recovery, precise synchronous exceptions and persistent per-line eviction service. The original progress projection and bounds are retained; eviction is bounded under the modeled atomic directory prelude and round scheduler. [Successful full regression](https://github.com/wachub/cache-coherence-proof-reuse/actions/runs/49656573679). This is not a complete commercial ISA or physical hardware refinement.

> **Instruction-level starvation freedom (1,327 SMT checks passed):** [docs/INSTRUCTION_STARVATION.md](docs/INSTRUCTION_STARVATION.md) adds persistent per-core instruction offers, mandatory ready acceptance and ticket tracking through buffered publication. The captured-offer acceptance bound is `(Q+1)(8N+15)` modeled round lengths; the proof covers stable external presentation through Read/Write/CAS/Fence completion with the documented temporal-lifting and interface assumptions. [Successful full regression](https://github.com/wachub/cache-coherence-proof-reuse/actions/runs/49654425083).

> **Multilevel WB/WT and TSO/PSO (969 SMT checks passed):** [docs/HIERARCHY_WEAK_MEMORY.md](docs/HIERARCHY_WEAK_MEMORY.md) documents the symbolic shared backing hierarchy, configurable private and backing write policies, bounded store buffers, data/order guarantees and combined actor scheduler. The issued-backend `8N+13` round bound is retained under the stated abstraction; buffered-store publication has a separate bound. [Successful full CI run](https://github.com/wachub/cache-coherence-proof-reuse/actions/runs/49653120407). Finite-capacity/private-tree caching and full speculative/ISA refinement remain outside the proof.

> **Combined parameterized progress (arbitrary positive N and L):** [docs/PARAMETERIZED_MULTILINE.md](docs/PARAMETERIZED_MULTILINE.md) records 204 passing symbolic composition and scheduler checks on nested line/core arrays and shared CPU state. Together with the preceding symbolic-N layers, the version-token controller has the `8N+13` modeled parallel-round completion bound for arbitrary core and line counts. Source-generator correspondence and physical timing are separate.

> **Parameterized progress proof (symbolic positive N):** [docs/PARAMETERIZED_PROGRESS.md](docs/PARAMETERIZED_PROGRESS.md) records 269 UNSAT and one expected SAT check for a quantified MESI/MOESI version-token model, including invariant induction and actor-labelled refinement to the linear waiting theorem. The source-generator correspondence is a handwritten schema argument, not a machine-checked translation of the complete payload/speculation model. The bound is `8N+13` modeled round lengths.

> **Linear bounded waiting (eight concrete SMT configurations passed):** See [docs/LINEAR_BOUNDED_ARBITRATION.md](docs/LINEAR_BOUNDED_ARBITRATION.md) for amortized linear useful coherence work, bulk acknowledgement reduction, and the `8N+13` modeled parallel-round completion bound. [CI evidence](https://github.com/wachub/cache-coherence-proof-reuse/actions/runs/49632511543) covers two and four cores, two lines, MESI/MOESI and both backend variants. Arbitrary-N concrete induction and physical timing remain open; serialized actor ticks are not claimed linear.

> **Local bounded arbitration (new verification target):** See [docs/LOCAL_BOUNDED_ARBITRATION.md](docs/LOCAL_BOUNDED_ARBITRATION.md) for independent directory, network-lane and CPU actors, receiver-held grant acknowledgements, and a bounded-round completion proof with fresh SMT gates. No new concrete solver results have been recorded yet.

> **Bounded scheduler (new verification target):** See [docs/BOUNDED_SCHEDULER.md](docs/BOUNDED_SCHEDULER.md) for a cyclic scheduler with immediate post-grant completion, an explicit global-tick bound, and fresh SMT gates. New concrete runs are pending; this is not a recorded passing certificate.

> **Bounded waiting (conditional):** See [docs/BOUNDED_WAITING.md](docs/BOUNDED_WAITING.md) for the rank-based service-event bound, quantitative scheduler contracts, and a fresh SMT premise checker. No new concrete execution results or unconditional elapsed-time guarantee are claimed.

> **v2.0 MESI/MOESI extension:** See [MESI_MOESI_EXTENSION_v2_0.md](MESI_MOESI_EXTENSION_v2_0.md) for new abstract coherence variants, verified 4-core safety, progress premises and reproducible scripts. The full global temporal theorem is still open.

> **Branch cleanup (2026-12-02):** The ongoing branch is
> `feature/mesi-moesi-composable`. Earlier branch tips, including the hierarchy
> lineage and old `main`, are recoverable from the [verified Git bundle and
> restore instructions](archives/README.md). Historical version tags are retained.

> **Active work: asynchronous MESI/MOESI and handoff verification.** The
> `feature/mesi-moesi-composable` branch also contains the
> [handoff-contract audit and client-proof reuse prototype](docs/HANDOFF_CONTRACTS.md).
> The separate atomic hierarchy experiment is parked on
> the archived `experiment/hierarchical-cache-width-v2.1` lineage for later work; its implementation
> is not part of this branch. Experiment numbering is preserved, so directory
> `14_handoff_contracts` intentionally follows `12_mesi_moesi` here.

# Cache concurrency / coherence formal verification experiments

**A reconstructed, version-controlled research archive** of the incremental models developed in the preceding discussion, from the first explicit-state cache checker to speculative writes with a two-entry per-core queue.

> **Archive history note:** The commits and version tags in this repository were reconstructed **on 2026-11-05** from the available earlier artifacts. They represent a logical sequence of milestones, **not original development timestamps**. Source files and recorded solver outputs are preserved in separate snapshots; they were not retroactively refactored into a single uniform implementation.

## First things to read

- [`docs/SC_REFINEMENT.md`](docs/SC_REFINEMENT.md): ordinary Read/Store/CAS sequential-memory simulation and Lean finite-trace lifting, with the full speculative-system boundary stated explicitly.
- [`docs/compositional_strategies.json`](docs/compositional_strategies.json): machine-readable catalog of the composition and proof-reuse strategies used so far, with results, evidence links, assumptions and open goals.
- [`tools/composition_inventory.py`](tools/composition_inventory.py): read-only JSON report comparing that catalog's recorded source hashes with the current worktree and listing required reuse gates and reproduction commands.
- [`SAT_SMT_HEURISTICS.md`](SAT_SMT_HEURISTICS.md): problem-specific solver tactics, proof-reuse patterns, common pitfalls, and a template for future optimizations.
- [`docs/PROOF_STATUS.md`](docs/PROOF_STATUS.md): which claims were checked, which are paper-level arguments, and which remain assumptions.
- [`docs/ADDING_A_FEATURE.md`](docs/ADDING_A_FEATURE.md): practical workflow for each new feature.
- [`manifest.json`](manifest.json): archival source names, SHA-256 hashes, and milestone mapping.

## Versioned milestone snapshots

| Tag | Directory | Content |
|---|---|---|
| `v0.1` | `experiments/01_explicit_state` | Asynchronous single-line protocol; explicit-state reachability and mutants |
| `v0.2` | `experiments/02_single_line_smt` | SMT induction for fixed cache counts; in-flight grants, writebacks, ownership |
| `v0.3` | `experiments/03_two_line_publication` | Two-line release/acquire publication; ordering constrained at the interface |
| `v0.4` | `experiments/04_fifo_publication` | Explicit FIFO buffer; inductive publication check and bad bypass mutant |
| `v0.5` | `experiments/05_flush_invalidate` | Alternative intentionally weak, global-lock model with whole-cache invalidation |
| `v0.6` | `experiments/06_four_core_sc` | 4-core multi-line abstract MSI with strict memory operation order |
| `v0.7` | `experiments/07_speculative_load` | Incremental speculative load with version checking and replay |
| `v0.8` | `experiments/08_speculative_stores` | Two-slot speculative store queue per core; safe FIFO retirement, mutants |
| `v0.9` | Docs / archive | Formal heuristics, proof caveats, original archived zip files and verification helper |

**Important:** `v0.5` is an *alternative* weak-coherence branch, not a strengthening of MSI. Later SC models reuse the directory-based MSI lineage, not the global-lock model.

The `experiments/` directories are deliberately self-contained snapshots. Some common source files appear in multiple snapshots; this preserves the exact runnable context of the corresponding proof rather than introducing an unverified refactor.

## Using the Git history

```bash
git log --oneline --decorate
git tag --list
# Inspect a snapshot without replacing your current checkout:
git show v0.7:experiments/07_speculative_load/speculation_incremental_project/new_proof/INCREMENTAL_SPECULATION_PROOF.md
```

## Requirements

- Python 3.10+ recommended; the original files were generated using Python 3.13.
- A local Z3 shared library (`libz3.so.4`) is required by most SMT scripts, which invoke it via `ctypes`. A normal standalone Z3 executable can run the archived `.smt2` scripts as well.
- No extra Python Z3 package is required for the included SMT helpers, provided `libz3.so.4` is available.

## Quick reproducibility checks

```bash
python tools/verify_representative.py
```

The helper re-runs representative **new** queries in a temporary directory. It does not modify the archived proof artifacts. For the complete configuration matrix and mutation witnesses, follow each experiment's README/report.

## Desktop verification GUI

Launch the standard-library Tk desktop app from the repository root:

```bash
python3 tools/verification_gui.py
```

The GUI opens in **Proof Composer** mode. Choose MESI, MOESI, or both; core and line counts; and the acknowledgement handler: baseline (one at a time) or pairwise acknowledgements. Line counts are entered as any positive integer or list, such as `4` or `2, 4, 8`. Every composition checks Read, Store and CAS together, including all their client bridges. Fresh backend safety and all handoff contracts must pass before any client lemma is reused. The result view reports fresh gates, reused lemmas and applications of a checked local safety rule. Pairwise handling also checks local enabledness and wait-count descent. This composition run does not check temporal liveness. See [the local composition rule](docs/CACHE_COMPOSITION_RULE.md).

The **starvation** mode checks a general Lean infinite-trace/state-machine theorem and fresh concrete MESI/MOESI premises: every issued architectural request eventually completes under weak line/ask fairness and strong completion fairness. It requires Lean (`LEAN_BIN` or PATH). Concrete SMT encoding and solver validity remain trusted; all-size concrete correctness, pre-issue speculative retirement and full SC refinement remain unproved. See [the exact statement, fairness conditions and reproduction commands](docs/STARVATION_FREEDOM.md).

The **line-rule** mode proves abstract client safety for any finite positive line count using symbolic indices; it does not instantiate a concrete backend. See [arbitrary-line composition](docs/ARBITRARY_LINE_COMPOSITION.md). Concrete backend checks still cover only selected counts. Proof results, live output, and composition rule/evidence have separate tabs. Presets, command preview/copy, searchable logs, recent runs and Markdown reports support repeatable runs. Each run folder contains `gui.log`, `run.json`, verifier summaries and SMT queries. Separate safety, original-backend progress, witness, negative-control and Python test runners are also available. The original progress tools do not establish progress for a changed acknowledgement handler.

Example direct reproduction:

```bash
cd experiments/08_speculative_stores/speculative_stores_project
python speculative_store_delta.py --cores 4 --lines 2 --out-dir /tmp/store_delta_check
```

## Scope and caution

This is **abstract finite-configuration protocol verification**, not signoff of commercial processors or RTL. UNSAT inductive-step checks imply unbounded execution *depth for each checked finite configuration*; they do **not** by themselves prove arbitrary cache counts, all memory programs, liveness, RTL correctness, or any full ISA memory model. Some trace-refinement/SC claims have supporting paper-level arguments rather than separate mechanized end-to-end proofs. See the individual reports and `docs/PROOF_STATUS.md`.

No new hardware verification claim is made merely by packaging these files in Git.


## v1.0 — Combined bounded speculative reads and writes (2026-11-05)

The latest snapshot lives at `experiments/09_combined_speculative_reads_writes/`.
It combines one speculative load with up to two earlier private speculative
stores per core, validates forwarded and cached reads, and recovers by replay.
Four-core configurations with two and three independent cache lines passed
incremental SMT proof obligations **and** independent full-system induction;
concrete positive and negative SAT traces are bundled.

The verified claim concerns abstract safety invariants and local read/ordering
contracts. The global sequential-consistency trace-refinement argument is not
separately mechanized; progress and hardware/RTL behavior are not verified.


## v1.1: Fast incremental SAT/SMT verification toolkit

The previous experimental models and proof tags remain intact. New development utilities:

- [`docs/FAST_SOLVER_PLAYBOOK.md`](docs/FAST_SOLVER_PLAYBOOK.md) — step-by-step incremental formal-verification workflow and problem-specific SAT heuristics.
- [`tools/fast_verify.py`](tools/fast_verify.py) — checks the **exact existing combined-speculation SMT formulas** using one shared Z3 context, an exact-formula cache, predecessor MSI proof reuse, full-induction cross-check, and automatic failing-transition localization.
- [`tools/benchmark_solver.py`](tools/benchmark_solver.py) — compares isolated, shared-context and cached solver sessions.
- [`tools/invariant_core_hints.py`](tools/invariant_core_hints.py) — diagnostic UNSAT-core mining with an independent reduced-formula recheck.
- [`tests/test_fast_verify.py`](tests/test_fast_verify.py) — guards against assertion leakage, unsound cached reuse, missed mutants, and SMT formula changes.

For a full safety recheck of the current 4-core, 2-line configuration:

```bash
python tools/fast_verify.py --cores 4 --lines 2 \
  --verify-baseline --full-regression --check-mutants
python -m unittest discover -s tests -v
```

The cache does not establish new proofs; it reuses prior Z3 answers only for an **identical** SMT obligation and solver configuration. The proof still excludes arbitrary queue bounds, full trace-level SC refinement, and liveness.

## Codex project onboarding (documentation-only v1.2)

To continue this project with a coding agent, first read [`AGENTS.md`](AGENTS.md)
and the detailed [`CODEX_PROJECT_HANDOFF.md`](CODEX_PROJECT_HANDOFF.md).
These two documents describe current verified guarantees, unresolved proof gaps,
reproduction commands, proof-reuse heuristics, and a feature-addition protocol.
No transition-system source or SMT proof obligation changed in v1.2.

## v1.3: compositional contracts, no cache model change

The new [`docs/COMPOSITIONAL_VERIFICATION.md`](docs/COMPOSITIONAL_VERIFICATION.md)
explains the seven typed interface contracts for the *existing* speculative
ordering behavior, automatic SMT-LIB2 `define-fun` layering, dependency-sliced
proof caches, and an incremental proof manifest. The cache protocol and all
historical experiments are unchanged.

```bash
python tools/compositional_verify.py --cores 4 --lines 2 --no-cache \
  --baseline --full-regression --check-mutants \
  --output-dir artifacts/compositional_4c2l
```

There is a separate [quickstart](docs/COMPOSITIONAL_QUICKSTART.md).
The 29 modular contract checks complement—not replace—baseline induction,
full-system induction, or the as-yet-unmechanized SC trace refinement.

## v1.4 — Automatic generation and reuse of speculative-ordering contracts

**No changes to cache models.** `tools/infer_ordering_contracts.py` learns each
speculative transition family's allowed architectural effects from a reusable
four-event vocabulary, emits portable SMT-LIB2 proof queries, checks against
v1.3 manually written contracts, and can prove that newly inferred contracts
preserve previously certified interfaces. For details and examples see
[`docs/AUTOMATIC_ORDERING_CONTRACTS.md`](docs/AUTOMATIC_ORDERING_CONTRACTS.md)
and [`docs/CONTRACT_SYNTHESIS_QUICKSTART.md`](docs/CONTRACT_SYNTHESIS_QUICKSTART.md).
This is template-based contract inference, **not** arbitrary contract discovery,
and it does not close the outstanding trace-level sequential-consistency proof.

## v1.5: protocol progress, deadlock, livelock, and starvation analysis

No cache or speculative-execution transitions were modified. The new `tools/liveness_verify.py` and [`docs/LIVENESS_PROGRESS_ANALYSIS.md`](docs/LIVENESS_PROGRESS_ANALYSIS.md) add four-core local progress checks, a decreasing rank for every active coherence transaction, conditional combined-system enabledness checks, and two machine-checked reachable negative examples: a symbolic-payload store stall and weakly fair starvation of a queued request. **Neither unconditional global liveness nor starvation freedom is claimed.**

```bash
python tools/liveness_verify.py --cores 4 --lines 2 3 --output-dir /tmp/cache_liveness
python -m unittest discover -s tests -v
```

### v1.6 revised fair-progress model

The original v1.5 safety/liveness model and its counterexamples are retained. A new
round-robin directory and mutable symbolic-data model is in
`experiments/10_fair_progress/`. It checks inductive safety, deadlock/progress
obligations, arbitrary-value store execution, starvation negative controls, and
symbolic-`N` rank/arbitration lemmas. Conditional fairness assumptions and proof
limits are documented in [`docs/FAIR_PROGRESS_V1_6.md`](docs/FAIR_PROGRESS_V1_6.md).
Run `python tools/progress_v16_verify.py --cores 4 --lines 2 3`.

### v1.7 experimental temporal-fairness branch

Branch `proof/temporal-fairness-v1.7` adds a proof-only confirmed-load invariant,
290 concrete SMT progress/induction obligations, and an exhaustive fair-lasso
checker for a finite request-progress abstraction. Fair liveness is reasoned
about under explicit weak/strong fairness assumptions; **a native machine-checked
global temporal proof of the original infinite-state model is not yet supplied**.
See [`TEMPORAL_FAIRNESS_v1_7.md`](TEMPORAL_FAIRNESS_v1_7.md).

### v1.9: progress and deadlock audit after directory-invariant minimization

Branch `proof/minimized-invariant-progress-v1.9` verifies 459 concrete SMT
obligations (169 freshly solved; 290 reused by exact SHA-256 matching of prior
UNSAT proof queries), 10 symbolic-N arithmetic lemmas and 15 finite fair-lasso
checks for the v1.8 minimized-invariant model. Three actual transition-trace
witness/mutant checks pass. The entire 41-test regression suite passes.

See `MINIMIZED_TEMPORAL_PROGRESS_v1_9.md` and run:

```bash
python tools/verify_temporal_progress_v19.py --cores 4 --lines 2 3
python -m unittest discover -s tests -q
```

**Limit:** this verifies no-terminal-deadlock enabledness and all local progress
premises, not a native global temporal liveness certificate for the unbounded
concrete state system.
