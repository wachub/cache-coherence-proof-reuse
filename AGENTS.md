# Current agent entrypoint (2026-12-22)

**Project mission (user decision, 2026-12-22): RAPID SYNTHESIS AND VERIFICATION.** Build tools that agents can call to rapidly generate, modify, optimize and formally verify cache-coherence protocols. The long-term vision is to accelerate the full flow through RTL synthesis, physical/electrical verification and pre-fabrication signoff; the current research scope is protocol generation and verification only. Do not expand into RTL, layout, electrical verification or additional processor features merely to enlarge the project. Dramatic or exponential speedup is a research aspiration, not an established result.

- Prioritize runnable agent-facing interfaces: formal protocol representation, constraint-driven candidate generation, compositional certificate extraction/reuse, SAT/SMT counterexample-guided repair and reproducible verification. Preserve the main controller unless the user explicitly authorizes an edit; use isolated design candidates with fresh checks.
- Pursue theory only when it removes a demonstrated bottleneck in rapid synthesis/verification, strengthens a necessary correctness guarantee, or enables a measurable algorithmic improvement. Prefer consolidating working results to mathematical generalization for its own sake.
- Evaluate practical progress by end-to-end time to a verified candidate, number of fresh proof obligations, human annotations, successful repair/transfer, soundness and scalability on independently sourced protocols. Distinguish abstract bounds from physical timing and measured improvements from aspirations. Publication is a means to disseminate useful methods, not a reason to divert the project.

**Immediate TODOs (user decision, 2027-01-01 IST):** (1) [completed architectural TSO/PSO memory-consistency refinement (C29)](docs/FROZEN_MEMORY_REFINEMENT.md) on the unchanged frozen model; (2) multiple concurrent outstanding transactions per core; (3) finite interconnect resources, credits and backpressure. All three are very high priority; carry out the latter architectural extensions on isolated candidates with fresh integrated proofs. See [the ordered TODO list and acceptance criteria](docs/RESEARCH_EXTENSION_ROADMAP.md#0-immediate-todos--user-selected-priorities-2027-01-01-ist). These priorities supersede older feature orderings below; no new model change is authorized by this roadmap update alone.

**C31 — Optional finite interconnect (separate verified extension):** [configuration, theorem and replay](docs/CONFIGURABLE_TRANSPORT.md). Abstract bypass or explicit FIFO transport, independently symbolic capacities per packet type (zero = unbounded). Serialized epochs with reserved endpoint lanes; all C30 guarantees transfer, with explicit-mode bounds multiplied by `18*N*L+19` and abstract bounds unchanged. 377 fresh conclusive checks. Arbitrary-size multi-transaction/overlapping NoC resources remain open.

**C32 — Integrated multi-request window (restricted P2 milestone):** [theorem, architecture and replay](docs/MULTI_REQUEST_WINDOW.md). Symbolic total `J` commands/core: one reserved authoritative allocating lane plus `J-1` nonallocating coherent read-around TBEs; real overlapping reads and one store drain, independent tagged response completion, dependent private ROB operand view and validated data. All C31 guarantees transfer; old C30 bound multiplier is `1+H+N*(J-1)`, `H=0` or `18NL+18`, and each admitted probe completes/discards within three times that multiplier. 4,872 fresh conclusive checks. Concurrent allocating demand/write TBEs and generalized integrated P3 remain open.

**C33 — Concurrent allocating permission batches (restricted P2 milestone):** [architecture, proof interface and replay](docs/ALLOCATING_REQUEST_BATCH.md). Symbolic optional `T` allocating slots/core (zero disables), actual simultaneous allocating read/RFOs, private-slot reservations, persistent identity, out-of-order ownership completion and frozen TSO/PSO data publication. 3,395 fresh expected SMT outcomes, source-linked cut and rank interfaces. The old C32 path remains unchanged. Batches are restricted to quiescent cuts; unrestricted overlapping architectural demands and general P3 remain open.

**C34 — Overlapping allocating permission engines (restricted P2 milestone):** [architecture, proof interface, derived bounds and replay](docs/OVERLAPPING_ALLOCATING_REQUESTS.md). Removes C33's global foreground-quiescence requirement during service using line leases, physical-slot exclusion and writeback authority escrow. Symbolic optional T allocating permission slots/core; a real old store publishes and another instruction retires with two additional same-core RFOs active, one later completion is stale. 3,075 fresh expected SMT outcomes; 127 actual case labels. Finite epoch budget `NT+2(8N+20)L(2N+1)+1` for T>0, zero disabled, and conservative derived old-clock dilation `1+B`. Source proofs preserved. Full independent concurrent demand/architectural publication, continuous admission and integrated shared physical P3 remain open.

**P2 proof-engineering audit (2027-01-02):** [completion/retirement contracts and replay](docs/P2_COMPLETION_CONTRACT.md). Proof-only work on unchanged C34: 127 actual labels reduce to three ticket-effect classes; four generic ticket obligations reduce from 508 to 12. 99 fresh expected SMT outcomes (96 UNSAT, three deliberate SAT controls). Persistent ticket relocation, physical versioned receipt validation, proposed local retirement macro and independent online TBE credit/issue contracts. Do not claim the new macro or continuous admission is installed. Next: bind actual allocating receipts to ROB/store tickets, verify the exact consumption and fallback interface, then per-line handoff/admitted-request and full architectural progress. Retain C29 and serialized ordered publication; no P3 expansion.

**P2 local composition (2027-01-02 IST):** [proof-only contracts and integration order](docs/P2_LOCAL_COMPOSITION.md). 91 expected checks (87 UNSAT, four SAT controls), no frozen C34 transition changes. Disjunctive ROB footprint reduces all 127 labels to three effects; version history to four. Explicit preimages establish monotone IDs/no resurrection, historical payload prefix permits disposable receipt capture and preservation (H=0 disabled). Local take/return transfers one line without unrelated pool drain; distinct locally ready returns commute. Next implement capture, checked consumption and fallback; install local handoff with actual scheduling/guard coverage, prove conflict-local fair admission then integrate architectural memory and bounded progress. Full P2 and P3 remain open.

**C35 — Online allocating requests (P2 scoped closure):** [architecture, integrated SMT interfaces, quantitative bounds and replay](docs/ONLINE_ALLOCATING_REQUESTS.md). 130 actual labels; T independently parameterized allocating TBEs/core, H optional result receipts/core; rolling local take/return, checked architectural load retirement or old-path fallback, stable store-ticket publication through the original ordered arbiter. Finite core/line admission charge between source ticks and forced four-stage clock give derived admitted-TBE and end-to-end head/publication bounds under continuous unrelated activity. 770 symbolic checks (767 UNSAT, 3 intended SAT) plus 16,559 initialized trace checks, total 17,329. Old C26–C34 controller sources unchanged. P2 is closed for this explicit architecture; optional uncredited speculative offers have no service guarantee, independent competing publication agents and shared finite overlay NoC are not claimed. General P3 remains open; bounds use source-pinned SMT premises and mathematical composition, not independent kernel temporal proof objects.

**Repository workflow:** use `main` as canonical source; create short-lived `research/<topic>` or `paper/<topic>` branches from it, merge only after checks, and create immutable proof milestone tags. Edit `paper/cav/` with the same source/evidence history. Never edit the generated `preview/cav` branch. See [repository workflow](docs/REPOSITORY_WORKFLOW.md).

**Verification policy (user decision, 2026-12-16): SAT/SMT is the primary method.** Work with explicit transition formulas, SAT counterexamples, symbolic induction, refinement and constructive successor obligations. Prefer solver-checkable decomposition to manual proof-assistant work. Lean is supplementary: preserve the existing reusable mathematical lemmas, but do not migrate the architecture or prioritize the SMT-to-Lean bridge unless a specific fundamental limitation of the SAT/SMT approach warrants it. Report that limitation and the attempted SMT alternatives first. UNKNOWN is not proof. Keep solver assumptions, source correspondence and mathematical lifting explicit.

**Maintain [docs/RESEARCH_RECORD.md](docs/RESEARCH_RECORD.md) as the chronological research record.** Append substantive dated entries for discoveries, failed approaches and proof changes. Record actual source/tested commits, results, assumptions, and unresolved issues; distinguish retrospective interpretations from contemporaneous evidence. Do not rewrite the research history as if the final design were known from the start. The recent commit ledger is an archival snapshot, not a substitute for the notebook.

**Maintain [docs/RESEARCH_CONTRIBUTIONS.md](docs/RESEARCH_CONTRIBUTIONS.md) as the permanent idea-level ledger.** Whenever a new mathematical result, nontrivial verification technique, heuristic, counterexample or candidate research contribution emerges, add or revise its stable ID with date, source, exact statement, evidence, limitations, prior-art status and next experiment. Keep technical maturity separate from novelty; retain refuted or subsumed ideas. Link the corresponding dated research entry. Do not claim originality without a claim-specific literature comparison.

**Read [docs/VERIFICATION_TECHNIQUES.md](docs/VERIFICATION_TECHNIQUES.md) first.** It routes tasks to the relevant proof pattern, source and evidence. Do not scan the historical experiments or load the full repository into context by default.

- Kernel-checked quantitative progress foundation: `proofs/QuantitativeProgress.lean`, [docs/MATHEMATICAL_RIGOUR.md](docs/MATHEMATICAL_RIGOUR.md), [Lean CI 49742324585](https://github.com/wachub/cache-coherence-proof-reuse/actions/runs/49742324585). Use these existing general lemmas as optional reference for SMT-based lifting; no new Lean development is required for routine extensions. SMT-to-Lean concrete instantiation remains open and is not the current priority; do not treat the abstract theorem as a complete processor proof.
- For deeper design reasoning or nontrivial extensions, read the relevant sections of `docs/ARCHITECTURE_PROOF_NOTEBOOK.md`, `docs/VERIFICATION_ENGINEERING.md`, and `docs/RESEARCH_EXTENSION_ROADMAP.md`. Use the engineering guide's integrated-audit checklist before extending progress claims. Do not ingest all files by default.
- Virtual-memory extension target: `tools/parameterized_virtual_memory.py` (virtual request frontend over `parameterized_weak_memory.py`); see `docs/VIRTUAL_MEMORY_MMU.md`. Distinct from the integrated mini-ISA and multi-TBE targets; do not assume their proofs compose automatically.
- Active integrated symbolic model: `tools/parameterized_capacity.py` (`transition()`, `full_initial()`); follow its imported layers only as needed.
- Latest recorded combined SMT regression: 3,202 expected checks plus 27 separately derived TBE conclusions, Z3 4.13.3.0, tested commit `5a16fb80b3786b70a97459b852c2c3fa91f0106e`, [CI run](https://github.com/wachub/cache-coherence-proof-reuse/actions/runs/49744316493). Includes all 77 normal ISA/backend variants in the capacity audit (346 checks in that module), 270 independent TBE backend/clock checks and 210 separate virtual-request frontend checks. Do not interpret this as a proof of their integration.
- **Agent-facing bounded-progress design gate (C25):** see `research/agent_progress/README.md` and `design.py` for a machine-readable design proposal / proof-impact / replay interface. Use project mode for the existing symbolic backend and German mode for the isolated external policy experiment. Never infer an integrated ISA/RTL guarantee, or apply a proposed external policy edit to the main controller without explicit authorization and fresh source correspondence.
- Use `docs/compositional_strategies.json` and `python3 tools/composition_inventory.py --strategy ID` to select a reuse pattern and required fresh gates. Read its exact source before editing. Source compatibility is not proof transfer.
- Reuse established symbolic invariants and actor-labelled rank contracts only after fresh applicability checks. Run the affected module first, then the full `.github/workflows/hierarchy-weak-memory.yml` regression for release. Record actual statuses and distinguish verified one-step premises from derived temporal bounds.
- Preserve old experiment snapshots. For each new feature, update the technique library and structured catalog with new reusable findings, source paths, evidence and limitations. Never treat UNKNOWN or an incomplete run as success.
- The current model is a defined mini-ISA with MESI/MOESI, TSO/PSO, WB/WT backing hierarchy, bounded ROB, actual speculative reads and finite direct-mapped private L1. It retains one outstanding backend command/core, atomic directory macros, resident shared backing caches and a bounded-round scheduler. C29 provides full one-way architectural TSO/PSO trace inclusion for this mini-ISA using source-linked symbolic step obligations and mathematical trace lifting. Full commercial-ISA/compiler/RTL refinement and independent kernel mechanization remain open.
- User-selected C30 is a *separate* verified [finite shared hierarchy](docs/FINITE_SHARED_CACHE.md), refining the all-WT shared configuration of the frozen source. It preserves private WB/WT, MESI/MOESI, TSO/PSO and single backend command/core. No physical-latency, shared WB eviction, additional outstanding commands or backpressure claim. Do not modify the C26–C29 baseline or silently transfer C30 to P2/P3.

The remainder of this file is historical guidance for earlier snapshots and tools. Where it refers to an old "current" model or priority, use the current entrypoint above instead. Historical safety and proof-evidence discipline still applies.

---

> **Active feature branch: `feature/mesi-moesi-composable` (v2.0).** Read
> `MESI_MOESI_EXTENSION_v2_0.md` before changes. Abstract MESI and MOESI
> implementations are in `experiments/12_mesi_moesi/`. Their new-model SMT
> safety proofs are fresh, not automatic reuse of the old MSI certificates.
> The complete global temporal-liveness and SC trace-refinement theorems
> remain unproved. Use `tools/verify_mesi_moesi_v20.py`,
> `tools/verify_extended_progress_v20.py`, and
> `tools/verify_extended_focused_v20.py` to reproduce the scope reported.

> **Handoff verification integration:** Read `docs/HANDOFF_CONTRACTS.md` for
> the isolated `experiments/14_handoff_contracts` extension and
> `tools/verify_handoff.py`. The atomic hierarchy is preserved in
> `archives/branch-history-2026-12-02.bundle` under its original
> `experiment/hierarchical-cache-width-v2.1` ref; see `archives/README.md` to restore
> it separately. Do not import it into this branch
> without an explicit request. Local client-theorem reuse does not establish
> full SC refinement, global temporal liveness or general certificate transfer.

# Codex agent instructions — cache concurrency formal verification

For an agent-readable index of implemented composition/reuse strategies,
their exact evidence files, applicability gates and remaining proof gaps, read
`docs/compositional_strategies.json`. Treat it as a catalog, not a proof
certificate; check the linked source, query and result before extending a claim.
Run `python3 tools/composition_inventory.py` to screen recorded source hashes
against the current worktree and obtain conservative fresh-check commands.

Read `CODEX_PROJECT_HANDOFF.md` first, then `docs/PROOF_STATUS.md`, `docs/FAST_SOLVER_PLAYBOOK.md`, `SAT_SMT_HEURISTICS.md`, and `experiments/09_combined_speculative_reads_writes/README.md`.

## Project scope
- Maintain and extend an **abstract asynchronous directory-based MSI model** and its SAT/SMT proof obligations. Do not switch to RTL, hardware synthesis, device implementations, or physical PPA work without being asked.
- Current baseline: four cores, two or three cache lines, ordinary Read/Store/atomic CAS, **two private speculative stores plus one younger speculative read per core**.
- Preserve historical experiments and Git tags. Add new features in their own experiment directories or in clearly delimited extensions.

## Verification rules
- Distinguish **machine-checked inductive safety** from an **unmechanized sequential-consistency trace argument**. Never assert a full SC refinement theorem until actually mechanized.
- Inherit old invariants only after checking old-step framing, new-step preservation and the architectural interface. New or modified transitions require new obligations.
- Unconfirmed speculative stores must remain private in the current model. Confirmed stores issue FIFO. A load must forward from the youngest earlier matching queued store, and cannot retire while an older operation is still pending (`busy=true`). Validate captured values or replay.
- CAS compares data values; symbolic version tokens track freshness and permit equal payloads/ABA. Explicitly frame unrelated state on every transition.
- For each feature, require a reachable successful SAT witness and a mutant that yields a SAT violation. `UNSAT` means no violating inductive step under the model's assumptions; `unknown` or timeout is not a proof.
- Report exact cores, lines, queue depths, solver version, relevant assumptions, proof obligation results, and what is **not** proved (liveness, RTL, arbitrary-size systems).

## Commands (from repository root)
```bash
python tools/fast_verify.py --cores 4 --lines 2 --verify-baseline --full-regression --check-mutants --no-cache
python tools/fast_verify.py --cores 4 --lines 3 --verify-baseline --full-regression --check-mutants --no-cache
python -m unittest discover -s tests -v
```

Use `tools/fast_verify.py` with shared sessions/caching for iteration; fresh `--no-cache` baseline + full-induction checks for a release. Cache entries may only be reused for identical SMT formulas and solver settings. Inspect `mutants.detected`, not just the `passed` field for deliberately broken mutants.

## Work approach
1. Inspect the exact source, proof formula, and previous proof logs before edits.
2. State the *smallest* semantics change and the invariant/interface delta.
3. Write and check isolated new obligations; localize any SAT transition.
4. Rerun full regression; record positive witnesses, broken mutants and measurements.
5. Commit only after successful fresh checks; document unresolved proof gaps explicitly.

Priority research direction: complete the missing machine-checked SC trace refinement; then queue-size generalization and more speculative reads. Do not falsely describe proposed solver heuristics as already implemented.

## v1.3 compositional verification (current priority)

**Current instruction: do not add cache-model features unless explicitly asked.**
Use `docs/COMPOSITIONAL_VERIFICATION.md`, `docs/COMPOSITIONAL_QUICKSTART.md`,
and `tools/compositional_verify.py` to improve proof reuse around the **unchanged**
combined model. The contract layer groups existing actions into seven typed
architectural effects; unfamiliar action names must cause a hard failure,
not silent omission. Separate *typed* `store_issue` / `load_retire` / `load_replay`
contracts from the older interface's broad union: the latter is too weak to
rule out every event misclassification. Verify the abstract interface and
retirement order independently of per-line MSI safety.

When optimizing proof code, prefer dependency-sliced SMT-LIB contexts over
adding new processor behaviors. If modifying a shared invariant, state layout
or contract, invalidate affected proof caches. Emit standalone SMT-LIB queries,
source SHA-256 manifest, regression output, and negative controls. Always
recheck both 4-core / 2-line and 4-core / 3-line models with `--no-cache
--baseline --full-regression --check-mutants` before release. Neither `UNSAT`
nor formula sharing by itself proves an end-to-end SC trace refinement.

## v1.4 — inferred ordering contracts, no cache implementation changes

- First read `docs/AUTOMATIC_ORDERING_CONTRACTS.md` and `docs/CONTRACT_SYNTHESIS_QUICKSTART.md`.
- Use `tools/infer_ordering_contracts.py` to **infer** the transition-family-to-architectural-event classification from the actual unchanged transition formulas. Never guess it from family names alone.
- The four architectural-effect templates are an explicit specification and are not synthesized from nothing. An inferred contract is a solver-checked one-step **overapproximation** of actual architectural effects within the supplied effect vocabulary only under the inherited invariants; it does not by itself establish sequential consistency.
- Always use `--previous-contracts` for extension compatibility; don't silently broaden a previously certified contract. A changed shared abstraction requires rebuilding/revalidating the reference contracts.
- An exact old proof may be reused only when its local SMT context, obligation and solver settings remain unchanged. New/changed deltas always require fresh Z3 checks and the full combined induction as a release gate.
- Continue to run the deliberately broken load-retirement and store-issue tests. Do not modify any historical files under `experiments/` to improve contract synthesis.

## v1.5 — progress and fairness analysis (unchanged cache model)

Read `docs/LIVENESS_PROGRESS_ANALYSIS.md`. Run `python tools/liveness_verify.py --cores 4 --lines 2 3 --output-dir /tmp/liveness_checks`. The new verifier checks enabledness and a decreasing transaction rank; it does NOT prove unconditional eventual request completion. Keep these distinctions explicit:

- Deadlock freedom / enabled progress requires excluding fresh client issues so the property is nonvacuous.
- Internal transaction rank descent proves no infinite *servicing-only* livelock, but scheduler fairness is needed for temporal progress.
- There is a **reachable symbolic-payload completion stall** in the inherited immutable `payload(version)` abstraction. Do not claim full read/write/CAS termination.
- There is a **reachable weak-fair starvation lasso** for a queued read while two other cores alternate ownership. Do not claim starvation freedom under weak fairness; strong fairness of arbitration or a fair directory algorithm is needed.
- Use generated SMT-LIB proofs, negative controls, and exact 4-core/2-line and 4-core/3-line configurations. Historical source files under `experiments/` must not be changed as part of this verification-only task.

## Fair-progress experimental branch (v1.7)

The `proof/temporal-fairness-v1.7` branch retains all previous commits and
keeps the v1.6 transition semantics unchanged. Read `TEMPORAL_FAIRNESS_v1_7.md`
before extending liveness. Reproduce with:

```bash
python tools/temporal_v17_verify.py --cores 4 --lines 2 3
python tools/fair_lasso_v17.py --max-cores 4
python -m unittest discover -s tests -q
```

The checked SMT queries are concrete one-step liveness premises, not an
independent global temporal model-checker certificate. The separate finite
abstract lasso checker is not a machine-checked refinement of the full model.
Do not claim that the original concrete infinite-state temporal theorem has
already been independently machine checked.
