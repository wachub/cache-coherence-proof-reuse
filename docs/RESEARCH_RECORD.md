# Research record — parameterized concurrent memory systems

## How to read and maintain this record

This is a chronological research notebook, not a release manual, publication claim, or replacement for the actual transition relations. Its purpose is to preserve discoveries, counterexamples, architectural decisions, mathematical arguments, and changes in the strength of our evidence. The longer-term aim is an open, executable reference architecture with reusable formal guarantees; the exact research contribution is still being explored.

**Retrospective compiled on 2026-12-16.** Dates and times in the chronology are UTC (IST is UTC+05:30). The [100-commit ledger](RESEARCH_COMMIT_LEDGER_2026-12-16.md) preserves the returned repository events from 2026-12-15 19:21:17 through 2026-12-16 06:13:00. Earlier anchors are from targeted commit searches and existing proof records. This is not a complete reconstruction of all branches or conversations. A commit timestamp establishes when code/documentation was recorded, not when an idea originated or a test first passed. Research interpretations below are retrospective unless supported by a dated source. Preserve this distinction in future entries.

Evidence terms:
- **Recorded check:** expected SMT SAT or UNSAT result in a named run; SAT witnesses count as tests, not proven safety claims.
- **Derived result:** mathematical consequence of checked premises, with assumptions stated. Not another solver call.
- **Mechanized theorem:** identify proof assistant, theorem, and any trusted bridge to SMT or implementation.
- **Proposal/open:** not yet established. Historical evidence is valid only for the model and configuration actually tested.

The detailed source-oriented guides remain [architecture/proof notebook](ARCHITECTURE_PROOF_NOTEBOOK.md), [verification engineering](VERIFICATION_ENGINEERING.md), [technique index](VERIFICATION_TECHNIQUES.md), and [extension roadmap](RESEARCH_EXTENSION_ROADMAP.md). Those are topical; this file records the evolution and research questions in time order. Do not overwrite historical results when later layers change.

The [research contributions ledger](RESEARCH_CONTRIBUTIONS.md) tracks stable candidate IDs, mathematical statements, evidence and novelty assessments separately from the chronology. A retrospective extraction on 2026-12-16 created C01–C12; this was a documentation and targeted literature-review exercise, not a new solver run or proof result. Future dated entries should link affected candidate IDs.

## Phase I — November 5–6: from finite MSI proofs to progress-aware design

### 2026-11-05: bounded speculative execution, solver reuse, then contracts

Recorded milestones: [63b05223363c](https://github.com/wachub/cache-coherence-proof-reuse/commit/63b05223363c) (15:54:14, combined bounded speculative reads/writes), [ff6e73e4ddc7](https://github.com/wachub/cache-coherence-proof-reuse/commit/ff6e73e4ddc7) (16:13:36, incremental SAT/SMT), [6d29d144b23a](https://github.com/wachub/cache-coherence-proof-reuse/commit/6d29d144b23a) (20:31:31, compositional contracts), [d2c86a447ecf](https://github.com/wachub/cache-coherence-proof-reuse/commit/d2c86a447ecf) (21:31:41, inferred ordering contracts).

The early models isolated cache safety, architectural issue and completion, speculative read capture/validation, private speculative write staging, and combined execution. The useful question became not just whether the model is safe but how much of a previous proof must be reconstructed when a new feature is introduced.

Two distinct reuse mechanisms emerged. The first is engineering: identical formula caching, shared solver contexts, dependency localization and diagnostic UNSAT cores. The second is logical: derive a narrow contract of actual old transitions, then reuse the abstract client obligation after checking that the implementation supplies the contract. Historical fixed-size benchmarks cannot be extrapolated to the current symbolic stack; it still creates fresh contexts in its runners. See [FAST_SOLVER_PLAYBOOK.md](FAST_SOLVER_PLAYBOOK.md) and [COMPOSITIONAL_VERIFICATION.md](COMPOSITIONAL_VERIFICATION.md).

**Research intuition:** the relevant unit is a verified interface contract, not a file or an entire configuration. Exact caching skips an identical question; theorem instantiation answers a different question under established premises. These are distinct, and experiments should quantify them separately.

### 2026-11-05 22:08:42: the first serious liveness failures

[58dd612e9de5](https://github.com/wachub/cache-coherence-proof-reuse/commit/58dd612e9de5), documented in [LIVENESS_PROGRESS_ANALYSIS.md](LIVENESS_PROGRESS_ANALYSIS.md).

Two negative results changed the direction of the work.

1. A six-step initialized SAT trace exposed an abstraction defect: the immutable ghost payload function could assign zero at every version, while the client requested a write of one. The old completion guard required payload(latest+1)=requested_value. No future version would allow completion. This is not a genuine hardware deadlock, but a model with a representation-induced progress defect.
2. A weak-fair lasso kept a queued reader from being selected while competing transactions repeatedly started and finished. Its start guard was recurrently enabled but never continuously enabled. A decreasing active-transaction rank remained valid throughout this starvation behavior.

The first result asks whether a modeling abstraction introduces spurious guards. The second separates transaction termination from per-request termination. A future automated verifier should include **constructive enabledness** and a persistent request identity in addition to invariant induction. A SAT lasso can expose a missing fairness contract even when every local rank proof succeeds.

### 2026-11-06: repair the architecture rather than hide the counterexamples

[70875d4e5f4e](https://github.com/wachub/cache-coherence-proof-reuse/commit/70875d4e5f4e) (05:26:16, v1.6) introduced round-robin selection and mutable ghost payloads. Successful writes update the ghost map at the new version; prior captured versions remain valid because the invariant bounds them by latest. This supports repeated data values and ABA; versions represent freshness, not data inequality. The old starvation lasso was excluded by RR, while unfair-selection mutation restored it.

Progress still required conditional fairness, especially for CPU completion if acquired permission could be revoked. Later v1.7 [f71e291b24cc](https://github.com/wachub/cache-coherence-proof-reuse/commit/f71e291b24cc) (09:03:04) explored fair-path/finite lasso obligations; v1.9 [f321253c62c6](https://github.com/wachub/cache-coherence-proof-reuse/commit/f321253c62c6) (09:55:38) audited reduced invariants. MESI/MOESI variants were added at [d5563b10928a](https://github.com/wachub/cache-coherence-proof-reuse/commit/d5563b10928a) (13:55:29). See [FAIR_PROGRESS_V1_6.md](FAIR_PROGRESS_V1_6.md).

The stronger abstraction should track authority across transient messages, not merely M/S/I labels. E carries exclusive clean permission; O carries dirty authority alongside readers. Safety needs a ledger of owner, sharers, in-flight grants, recalls, writeback and acknowledgements. Later rank proofs can erase the payload while retaining the ledger of outstanding control work.

## Phase II — December 1–2: reusable handoff obligations and trace-level proof direction

[ebe77531d7cf](https://github.com/wachub/cache-coherence-proof-reuse/commit/ebe77531d7cf) (2026-12-01 20:14:23 UTC; Dec 2 IST) integrated handoff auditing for MESI/MOESI; [300a506382c0](https://github.com/wachub/cache-coherence-proof-reuse/commit/300a506382c0) (20:14:43 UTC) recorded proof GUI and conditional progress/SC verification.

The useful composition rule is: if invariant I implies client context K, I and actual backend completion B imply abstract action A, and K and A imply client postcondition P, then I and B imply P. The client lemma can be shared; the concrete backend supply must be checked again. The [composition rule](CACHE_COMPOSITION_RULE.md) records 12 abstract client lemmas, their reuse across configurations, and derived conclusions distinguished from fresh SMT checks. Do not infer cross-backend proof reuse or solver speedup merely from that rule.

The [starvation](STARVATION_FREEDOM.md) and [SC refinement](SC_REFINEMENT.md) records contain concrete-size verification and Lean trace arguments; SMT-to-Lean transfer remains a trust boundary. Ordinary SC does not automatically transfer to TSO/PSO. The original full symbolic version-token source correspondence is not a kernel-checked equivalence. The exact timing of every older verification run is not reconstructed here; read those records for their own scopes.

## Phase III — December 15 19:20–19:54: quantitative progress becomes structural

### From useful-service bounds to a realizable scheduler

[BOUNDED_WAITING.md](BOUNDED_WAITING.md) and commits a0e37343b42c, e6a8e7457a25, c5177e742978 (19:20:29–19:21:17). The historical rank was B(d+1)+R while queued, with B=9+4N, cyclic RR distance d, and transaction rank R. A uniform bound H=(N+1)(9+4N) counts useful service, not elapsed transitions. A quantitative scheduler contract with internal-service window D, ask window A, and completion-opportunity limit K gave K(A+DH+1) global transitions. These letters are local to this historical theorem, not later store-buffer/ROB parameters.

Ordinary fairness is invariant under arbitrary finite stuttering prefixes; elapsed bounds cannot follow from it. The global ticked scheduler [d1e239a8f30b](https://github.com/wachub/cache-coherence-proof-reuse/commit/d1e239a8f30b) (19:34:22) introduced forced follow-up after grants. At [6909e4882ba6](https://github.com/wachub/cache-coherence-proof-reuse/commit/6909e4882ba6) (19:40:39), independent directory/network/CPU actors and receiver-held grant acknowledgements replaced the central cycle as the main design. A grant stays protected until its recipient completes; the directory cannot revoke it early. Separate commits added an initialized two-line simultaneous-protection witness and a premature-release negative control.

**Discovery:** make a service opportunity stable until the waiting participant uses it, instead of relying on increasingly strong fairness of recurrent opportunities. This idea transfers to credit allocation, resource locks, network grants, and replacement reservations.

The local scheduler visits each actor once per complete round in arbitrary order. This is a verification serialization and bounded-clock assumption, not a chip-wide physical barrier. See [LOCAL_BOUNDED_ARBITRATION.md](LOCAL_BOUNDED_ARBITRATION.md).

### Two routes to linearity, not one

[e6f253d818ee](https://github.com/wachub/cache-coherence-proof-reuse/commit/e6f253d818ee) (19:45:16) introduced bulk acknowledgement reduction and phase-ranked rounds. [b80f5d65eb89](https://github.com/wachub/cache-coherence-proof-reuse/commit/b80f5d65eb89) (19:46:36) added an independent amortized useful-service argument for single acknowledgements.

The amortized rank counts queue credit, bounded phase work, twice the number of shared copies, and unconsumed acknowledgements. Its documented upper bound is 23N+17, or 23N+18 useful service events including grant. The key is that a shared copy cannot be invalidated again unless it is created again. The earlier quadratic estimate charged the same potential resource repeatedly. Under the earlier service-window argument, a conservative single-ack completion bound is 46N+41 modeled round lengths.

The bulk alternative uses phase p in 0..7 and rank 8(d+1)+p for queued target, p otherwise. A single delivery may leave the phase unchanged, so requiring strict rank decrease on every step would fail. Instead track a set Need of actors that owe service. At equal rank, no new needs arise and a selected needed actor loses its need. With every actor visited once, a full constant-rank pending round is impossible: all actors have been seen, yet some need must remain. Hence strict decrease per complete pending round. Boundary costs give 8N+9 to grant and 8N+13 to issued-command completion.

These two proofs use different time/work metrics and resource assumptions. Bulk ack is an abstract constant-tick macro, not proven physical constant-time circuitry. [f635d394f4fe](https://github.com/wachub/cache-coherence-proof-reuse/commit/f635d394f4fe) records the single-ack negative control for the constant-round phase argument. [9708161f39d6](https://github.com/wachub/cache-coherence-proof-reuse/commit/9708161f39d6) adds seven generic SMT round/budget lemmas. Eight concrete configuration jobs passed as recorded in [LINEAR_BOUNDED_ARBITRATION.md](LINEAR_BOUNDED_ARBITRATION.md), [CI 49632511543](https://github.com/wachub/cache-coherence-proof-reuse/actions/runs/49632511543). At this stage the concrete backend checks were not a proof for every core count.

**Research question:** can rank/Need certificates be generated from local control transitions, with bounded service windows replacing ideal dedicated actor clocks? Can amortized obligation creation be synthesized automatically rather than hand-designed? Both remain open.

## Phase IV — December 15 20:00–20:41: symbolic parameterization and actor-preserving projection

[e778e8ea0e4b](https://github.com/wachub/cache-coherence-proof-reuse/commit/e778e8ea0e4b) (20:00:10) introduced symbolic N progress control; bf5bd76c842d, c4b42fe5a9ef, adb38df7cedd and 8e79a4aef0d4 added ownership/guard bridge, actual version-token controller induction and actor-labelled refinement. These are layers, not independent alternative whole architectures. They produced 270 expected checks: 196 control, 13 bridge, 26 line, 35 refinement. See [PARAMETERIZED_PROGRESS.md](PARAMETERIZED_PROGRESS.md).

The abstraction uses queue, invalidation/ack flags, optional owner recall/response, tx, RR pointer, phase and busy. The richer actual controller uses version tokens, stable and transient permissions. The bridge proves required concrete opcodes available; simulation matches the actual directory/network/CPU actor and preserves pending/rank/Need. Erasing irrelevant data is safe for the control theorem only with this bridge.

At [aedd98fcff86](https://github.com/wachub/cache-coherence-proof-reuse/commit/aedd98fcff86) (20:31:57), the global model indexed line state by symbolic L, shared CPU busy/op/target by core, and projected busy_at(line,core)=busy(core) AND target(core)=line. Same-line updates preserve the line theorem; foreign-line updates frame line state, except CPU actions still need correct actor-labelled idle semantics. An arbitrary observed line replaces enumeration over L. Clock masks mark actual actors and reset only after all are visited. There are N+L+NL logical ticks per round, so independence from L in the round bound does not mean independence in serialized work.

The independent CI [49640618421](https://github.com/wachub/cache-coherence-proof-reuse/actions/runs/49640618421) (tested 28612b7934fa) recorded 204 new gates, 474 combined. The recovered evidence audit was committed at 20:40:58 (acb762ed58e4). See [PARAMETERIZED_MULTILINE.md](PARAMETERIZED_MULTILINE.md). Generic temporal lifting and original-source equivalence remain distinct from SMT induction.

**Transferable insight:** abstract control proof, concrete single-component proof, and global projection proof are separate reusable artifacts. A newly restricted transition can preserve safety but remove every useful successor, so proof reuse also requires choice coverage.

## Phase V — December 15 21:29–21:43: hierarchy, ordering, and pre-issue progress

### Hierarchy and weak ordering (21:29–21:36)

e56e47cfae6f introduced an always-resident shared backing version chain; b50f186d08e7 strengthened pairwise monotonicity and equality through WT-connected intervals. This avoids requiring SMT to discover induction over symbolic depth from adjacency alone. WB link service pushes versions downstream; private WT strengthens the directory token after publication without changing the control rank. A stable top backing token propagates to memory within D complete subsequent rounds, not a promise that a dirty private owner spontaneously relinquishes authority.

ce0a851c4a37 added TSO/PSO buffers, forwarding, fence and CAS; 43ef1f75420b added the combined actor clock. A store may retire into a buffer before coherent publication. For PSO, oldest-per-address eligibility plus bounded nonhead bypass K gives a tracked-store rank (K+1)p+K-s with position p and skip count s. Every other publication decreases it. One optional idle-core action credit prevents endless load/enqueue activity from suppressing drain. CAS compares payload, not version. With backend C0=8N+13, documented publication allowance Q(K+1)(3C0+6), K=0 for TSO.

The solver initially returned UNKNOWN on nonlinear arithmetic; 953ebee130ef isolated scalar premises from quantified cache state. 31cbaebe688e corrected syntax; 989760106d42 avoided capture of the backend projection lambda index. This is evidence for typed/capture-avoiding term generation and arithmetic decomposition, not a measured general speedup. [CI 49653120407](https://github.com/wachub/cache-coherence-proof-reuse/actions/runs/49653120407) passed 969 expected checks at tested 989760106d42 (224 hierarchy, 271 weak-memory plus 474 earlier); documentation commit fbcf6966a5be at 21:36:21. See [HIERARCHY_WEAK_MEMORY.md](HIERARCHY_WEAK_MEMORY.md).

### Instruction admission (21:39–21:43)

[d7276e91b63c](https://github.com/wachub/cache-coherence-proof-reuse/commit/d7276e91b63c) created persistent external offers, exact tickets and mandatory acceptance. The issued-command theorem alone said nothing about a full buffer delaying a fence or an instruction indefinitely before issue. Capture on an existing CPU tick, stable operands, no younger acceptance, and forced drains address the missing interval. At most Q drain episodes while the offer waits. A conservative capture-to-acceptance allowance is (Q+1)(8N+15). Ticket compaction preserves identities of other stores, so completing any store is not enough to declare a target completed.

Initial checks needed a clock declaration and explicit held-grant-implies-busy bridge (398980a2b90b and 839d829c352a). These are examples of omitted hypotheses, not evidence that the real protocol deadlocked. [CI 49654425083](https://github.com/wachub/cache-coherence-proof-reuse/actions/runs/49654425083) passed 358 new, 1,327 cumulative checks at cdefbb61691d; docs 13bf2c61b403. See [INSTRUCTION_STARVATION.md](INSTRUCTION_STARVATION.md).

**Research opportunity:** compose response guarantees over admission, service and publication using explicit interface events and independent ranks. A lock acquisition theorem is not obtained from CAS success/failure termination. An external instruction never presented or withdrawn before handshake has no promised response.

## Phase VI — December 15 21:47–22:05: mini-ISA, speculation, and finite cache slots

### From quiescent eviction to persistent bounded service

a4055fca0387 (21:47:44) added quiescent eviction, 7f9f839b159d added the mini-ISA and 283734e75eb6 (21:51:21) made requested eviction persistent. Waiting for a completely quiet line does not guarantee service under continuing demand; instead use the next idle transaction boundary even if requests queue. The prelude invalidates/writebacks, then the actual old directory action executes on an explicit intermediate state in the same abstract tick. Check preservation of invariant and control projection. Active stage <=7 supplies a residual-transaction release argument; documented 12-round captured eviction allowance is conditional on the macro and scheduler.

Mini-ISA retirement includes branches, private speculative candidates, synchronous traps and return. The reference semantics share the existing memory reference and decode vocabulary, so they are not an independent full commercial ISA test. Authoritative value validation avoids infinite replay by construction, at cost of a conservative implementation. d37fdef614ad corrected a misprediction witness that previously did not actually mispredict and strengthened direct head/branch progress gates; a45320e70130 exposed full scheduled initialization. [CI 49656573679](https://github.com/wachub/cache-coherence-proof-reuse/actions/runs/49656573679) recorded 1,914 checks (19 basic eviction, 442 mini-ISA, 126 service plus 1,327). See [MINIISA_SPECULATION_EVICTION.md](MINIISA_SPECULATION_EVICTION.md).

### ROB and real speculative misses

7f99772c1a9d (21:57:11) introduced symbolic ROB capacity R with youngest preceding producer lookup. f0547fbe2203 (21:58:03) issued genuine speculative coherence reads, not speculative hits only. A speculative result is private until retirement; actual coherence busy remains visible to the backend while architectural projection masks it. 92d172bac449 wired the ROB head into authoritative validation and allowed surviving validated values; 25a242413e2e allowed independent ROB work while a miss was outstanding.

The initial symbolic positive witness for independent younger computation returned UNKNOWN, fixed by an explicitly sized two-entry witness (8164dd4f9d97). It demonstrates local feasibility rather than an initialized whole-program trace. 52c44cdcd05b required an empty committed store buffer before speculation: bounded one-per-head credit alone was not the intended publication-fairness policy. The architectural head pauses during the speculative miss, cancellation in flight is not implemented. Wrong-path cache effects are not ruled out by functional correctness. These choices simplify proofs but limit performance realism.

### Capacity and replacement

bfc27c168f5f (21:59:03) added direct-mapped C slots per core. Map address a to a mod C; reserve the slot for outstanding target; a conflict latches exact planned operation, target and operand witnesses. Eviction removes dirty authority safely at the victim line's next idle boundary. A stalled core cannot bypass its plan and cannot reacquire the invalid victim before issuing. The proof uses local reservation uniqueness, same control projection through the prelude, monotone memory versions and plan persistence.

After a syntax error (b72e4f348293) and UNKNOWN on a quantified dirty-conflict witness, e7da47abafd1 added a concrete witness and more plan gates; 357323be5c78 corrected successor evaluation of plan establishment and domain assumptions. [CI 49658594339](https://github.com/wachub/cache-coherence-proof-reuse/actions/runs/49658594339) passed 2,551 expected checks (161 ROB, 301 speculation, 175 capacity plus 1,914). Evidence recorded f0aec330b2d9 at 22:04:57. See [ROB_SPECULATION_CAPACITY.md](ROB_SPECULATION_CAPACITY.md).

The documented candidate extension bound J=8N+29 includes pre-issue replacement; acceptance (Q+1)J and publication Q(K+1)(3J+6) are mathematical liftings, not a new kernel-checked timed trace theorem. Audit representative variants and nested preludes before strengthening full integrated claims. The model still has one outstanding command/core, direct-mapped private L1, resident shared backing, atomic macros, ideal logical lanes and a mini-ISA. This milestone is not a complete industrial implementation.

**Design lesson:** reserve storage before consuming a resource-dependent issue event. Otherwise readiness can disappear under contention. Separate dirty data ownership from reservation of a future physical slot. For more realistic shared caches/MSHRs, check wait-for dependencies and escape capacity rather than assuming old deadlock freedom transfers.

## Phase VII — December 15 22:13–22:22: extraction of research knowledge

5ce42c2bfee5 introduced the technique library; 0c728725a61d indexed ten additional techniques; df03fddd15f9 linked agents to task-directed retrieval. dbbd0853b18e, ddf1d3ff910f and 9a8896f77206 produced the detailed notebook, engineering playbook and extension roadmap; 22bb0fead2f5 expanded the catalog to 24 patterns. This documentation exercise did not change transition formulas or measure speedups.

The research aim articulated during this development was to build a broad architecture as a testbed and mine recurring proof patterns. The potential contributions include compositional quantitative progress, automated obligation generation and selective rechecking, policy/rank co-synthesis, and a proof-carrying architecture generator. These are research directions, not established novelty or finished tools. The chronological record should retain intermediate failed designs rather than make the trajectory look predetermined.

## Phase VIII — December 15 22:38 to December 16 06:13: CHI-inspired multi-transaction fork and a proof-reuse experiment

### Separate backend target (December 15 22:38–22:40)

[081f25a7eb077](https://github.com/wachub/cache-coherence-proof-reuse/commit/081f25a7eb077fdbedd25765f5d5e6ae4e8df724) created parameterized_tbe.py. The motivation was to retain our architecture and borrow mature resource mechanisms from gem5 Ruby CHI, not port the entire standard. T positive request slots per core, free/reserved/active state, inverse slot/address map and monotonic per-slot epoch. Multiple independent lines can be active on one core; no more than one occupied slot per core/address. Credit actually reserves the slot; snoop service does not allocate request TBEs. Epoch is an observation ghost, not yet an actual response tag with late-reply checking.

ec8e797b16e6 added constructive successor and coverage gates. aa5c82aecce0 introduced the separate line/core actor clock; complete round contains L+2NL actors, not the earlier N+L+NL (or hierarchy clock). This is a stronger logical service assumption and does not implement a real shared-port scheduler. Credit admission before reservation is optional; no fairness claim for it. The new target is intentionally not yet integrated with TSO/PSO, ROB or capacity.

### Inconclusive proof (December 15 22:40–22:42)

Both [49665364215](https://github.com/wachub/cache-coherence-proof-reuse/actions/runs/49665364215) and [49665539177](https://github.com/wachub/cache-coherence-proof-reuse/actions/runs/49665539177) passed all prior 2,551 checks. TBE returned 180 expected of 184, with UNKNOWN on start_rqR, bulk_ack, accept_wb_E and accept_wb_O line induction. No unexpected SAT result was logged. Because the job failed, the clock verifier was not executed. This is inconclusive evidence, not a proof failure counterexample.

### Resolution (December 16 06:11–06:13)

[7c6e249d16ae](https://github.com/wachub/cache-coherence-proof-reuse/commit/7c6e249d16ae86e7250cb26290b5ab3c2894d50c) (06:11:10) removed the hard monolithic query by changing the proof decomposition, not transition semantics. For each actual new step T and observed line ell:
- independently recheck local original rule induction in its original vocabulary;
- prove actual same-line projection and raw guard implication;
- prove off-line frame, then split ell=x versus ell!=x.

The runner separately records 27 derived conclusions with explicit dependencies. [49732633649](https://github.com/wachub/cache-coherence-proof-reuse/actions/runs/49732633649) confirmed 207 TBE SMT checks and all 27 derived conclusions but failed on a Python syntax error in clock witness construction. [d8681b893789](https://github.com/wachub/cache-coherence-proof-reuse/commit/d8681b8937892796ce77f0f1f7dd262c74f7c99e) (06:12:01) corrected that syntax. [49732754370](https://github.com/wachub/cache-coherence-proof-reuse/actions/runs/49732754370) then passed 2,821 SMT checks (2,551+207+63), plus 27 separately derived conclusions. [Artifact 16967619436](https://github.com/wachub/cache-coherence-proof-reuse/actions/runs/49732754370/artifacts/16967619436). Evidence recorded 4bc91b47e649 at 06:13:00. See [CHI_TBE_EXTENSION.md](CHI_TBE_EXTENSION.md).

**Nontrivial observation:** this is a concrete example of local theorem reuse resolving UNKNOWN without increasing timeout or weakening the protocol. It is not yet a statistically controlled performance benchmark. A useful follow-up would replay both exact query sets with multiple repetitions and report logical reuse count, solver time, and the reason for each original UNKNOWN where available.

## State at the end of this reconstruction

Two distinct targets:
- Integrated mini-ISA, TSO/PSO, ROB, actual speculative read, direct-mapped L1 capacity: tools/parameterized_capacity.py, 2,551 prior regression checks.
- Multi-TBE version-token backend and logical clock: tools/parameterized_tbe.py and tools/parameterized_tbe_clock.py, independent 270 additional checks plus 27 derived conclusions. Combined CI is 2,821 checks, not an integrated multi-TBE processor proof.

Important open research problems: fair admission before credit; real finite shared communication and response resources; integrated frontend/ordering and capacity bridge for multiple outstanding commands; cancellation/late response identity; full actual transition/variant and enabledness audit; independently mechanized temporal lifting; typed SMT and automated proof-impact analysis; initialized traces/mutations for newer layers. See the detailed [roadmap](RESEARCH_EXTENSION_ROADMAP.md) for suggested feature experiments, not claims of completion.

## Protocol for future entries

Append research entries in actual time order, retaining prior failures and corrections. Separate observed evidence from inference and proposal. Link source commits, exact tested commits, CI/artifact and proof scope; if no run occurred, say so. Record the smallest mathematical idea or architectural mechanism that changed the outcome, not merely file names or the number of checks. A failed proof might be a bad model, a false property, a weak invariant, missing premise, or solver limitation; record the distinction and evidence.

Template:

    UTC / local date if useful:
    Research question or prior conjecture:
    Starting model and proof boundary:
    Attempted change and rationale:
    Observed failure or counterexample (exact scope):
    Mathematical/architectural insight:
    Repair or alternative (what actually changed):
    Evidence: source commit, tested commit, query/CI/artifact, expected statuses:
    Result: checked / derived / mechanized / unresolved:
    Transferable heuristic and next discriminating experiment:

Keep the topical handbook for selective reading; maintain this chronology as the durable record from which later papers can recover the real research path.

## Phase IX — December 16 06:51–06:55 UTC: fundamental virtual-memory layer

The research priority changed from increasingly advanced microarchitecture to basic architectural completeness: virtual addressing, MMU, TLB, page walking, privilege and protection. [cb1de06b5b82](https://github.com/wachub/cache-coherence-proof-reuse/commit/cb1de06b5b8273d493465ceef095937fd965bb73) (06:51:11 UTC) added the separate virtual-request wrapper over the actual physical weak-memory backend. Rather than introducing an ideal translation oracle, each of two PTE levels is fetched by real physical load issue/completion. An immutable protected page-table image is installed as initial physical payload; a read-only row invariant proves that actual returned PTEs match the reference translation. TLB slots carry ASID/VPN and leaf permissions, which are checked on every hit. A fault completes the virtual request without a data publication and changes privilege through the explicitly modeled trap interface.

Architectural restrictions chosen for this first version: four abstract line-address units per page, four entries per leaf, static PTEs, one virtual request/core, drained frontend before capture, trusted external mode/ASID switches. These keep translation and physical authority separable; they do not provide a full OS-facing ISA or dynamic revocation. No claim is made that the earlier integrated ROB/capacity and multi-TBE targets now support virtual addressing.

The first verifier invocation failed because the CLI variable p shadowed the virtual-page helper. After fixing that, the initialized trace failed to parse when regex substitution rewrote a bound lambda index. Removing that unnecessary substitution repaired the witness construction; see commits 96cc20f17bdf and [786058fb3f12](https://github.com/wachub/cache-coherence-proof-reuse/commit/786058fb3f12d99e80ef616715ea86348744c8c6) (06:53:58 UTC). These are tool construction errors, not protocol bugs. The repeated substitution problem supports the typed-term/alpha-renaming research direction (C09).

[CI 49738873868](https://github.com/wachub/cache-coherence-proof-reuse/actions/runs/49738873868) recorded all 210 expected virtual-memory SMT results and all 2,821 prior results by 06:54:55 UTC, plus 27 previous derived TBE conclusions. Initialized witnesses execute actual root, leaf and data coherence reads, then deny a write on a TLB hit, and deny a user read of a supervisor-only page. See [artifact 16970553971](https://github.com/wachub/cache-coherence-proof-reuse/actions/runs/49738873868/artifacts/16970553971) and [VIRTUAL_MEMORY_MMU.md](VIRTUAL_MEMORY_MMU.md). No new temporal theorem or integration proof claimed. The reusable insight (C13) is to distinguish translation authority, physical coherence authority and request identity, and use actual memory reads to supply the translation contract. Next: dynamic PTE update/shootdown with in-flight walks, full scheduler coverage, and a virtual-to-physical bridge into mini-ISA/ROB.

## Phase X — December 16 07:15–07:17 UTC: kernel-checked quantitative proof foundation

Research question: can the handwritten temporal lifting used after symbolic SMT induction be replaced with reusable kernel-checked theorems? The prior Starvation modules already mechanized conditional qualitative progress; the newer round/Need argument and quantitative stage composition were not fully mechanized. Implemented proofs/QuantitativeProgress.lean, starting at df0f7fb25294. The first independent Lean CI 49742019434 rechecked the three older modules but rejected the new scripts because by_contra was unavailable in core Lean. Replaced with explicit Classical.byContradiction in de0d481a18d8; CI 49742098972 passed. Extended the theorem to initialized state-machine contracts, actor-labelled projection with matching response soundness, and the phase-rank corollary in 68f8af87a9a0. Added pre-reset mark coverage and arbitrary-start partial-window bound in 84b4d3ddadcf.

Mathematical result: for persistent request with nonnegative rank <=B, no new Need at equal rank and selected discharge, complete windows of w ticks imply matching response at some offset k<(B+1)w; if next coverage boundary is within w ticks, arbitrary-start bound is w+(B+1)w. Thus the conditional pending bound with B=8N+7 is (8N+9)w, not a physical clock theorem. Stage response bounds add with explicit successor endpoints. Kernel-checked pointwise invariant transfer captures the earlier local-lemma/projection/frame method; projected_bounded_response explicitly requires abstract events to imply matching concrete response events. Negative control: a single always-scheduled actor with rank zero and persistent need demonstrates why selected discharge cannot be omitted.

Evidence: [CI 49742324585](https://github.com/wachub/cache-coherence-proof-reuse/actions/runs/49742324585) passed at tested commit 84b4d3ddadcf109af8235ea78fc114717e969cde. Lean 4.19.0, [artifact 16973116875](https://github.com/wachub/cache-coherence-proof-reuse/actions/runs/49742324585/artifacts/16973116875), 11 new principal declarations and 6 old declarations audited, only standard Lean axioms reported, no sorryAx. See [MATHEMATICAL_RIGOUR.md](MATHEMATICAL_RIGOUR.md). This changes proof infrastructure, not transition formulas; no new SMT full regression run. Concrete SMT-to-Lean bridge, finite-clock cardinality/totality, full architectural refinement and full integrated layer instantiation remain open. C01/C02/C09 upgraded in the contributions ledger. The result is a reusable conditional theorem, not a novelty or end-to-end correctness claim.

## Phase XI — December 16 07:29–07:31 UTC: SAT/SMT-first direction and complete normal-variant capacity audit

The user clarified that SAT/SMT is the accessible primary research method and Lean should remain supplementary unless a fundamental bottleneck is demonstrated. The policy is now explicit in AGENTS.md (fff709010b09). Prior generic Lean lemmas remain available without requiring concrete architecture migration. The immediate rigour improvement was an actual source-level coverage gap: parameterized_capacity.py previously selected the first mini-ISA variant of each physical action family. In f215dd98285c, the normal_cases() generator became the common catalogue for the actual ordinary transition union and its capacity, retained-plan and victim-stability checks. Every normal variant now has explicit per-variant evidence, including applicable waiting-issuer and directory obligations. The semantics of that union are unchanged; no general claim that the entire architecture's properties are all covered.

First regression 49744133156 stopped before capacity on an older local positive eviction witness returning UNKNOWN. The witness was supposed to show an idle directory with a shared copy and a queued write, not prove a universal fact. The repair in 5a16fb80b378 fixes all local arrays/scalars to a two-core state with core 0 shared and busy with a queued write, checks the same invariant and eviction relation, and leaves universal obligations unchanged. This illustrates constructive SAT witness design instead of asking quantified SMT model search to discover a witness. Not a proof of initialized reachability.

[CI 49744316493](https://github.com/wachub/cache-coherence-proof-reuse/actions/runs/49744316493) succeeded by 07:31:02 UTC, Z3 4.13.3.0, tested commit 5a16fb80b3786b70a97459b852c2c3fa91f0106e. 77 normal variants, 346 capacity checks (171 additional), 3,202 total expected SMT results plus 27 TBE derived conclusions. All previous targets also passed. No Lean changes. Research insight: shared transition/proof catalogues prevent an entire class of coverage omissions; explicit SAT witnesses make positive checks more robust without weakening universal checks. Link C09 and the engineering audit. Remaining: exhaustive full outer invariant/refinement coverage, constructive totality of combined schedulers, nested prelude audit and full VM/TBE integration. See MATHEMATICAL_RIGOUR.md.

## Phase XII — December 16 11:06–11:08 UTC: isolated quantitative-progress theory laboratory

The user requested a theory-only research episode: sharpen earlier mathematical ideas, make hypotheses and run small experiments without altering the main protocol. A new independent directory `research/obligation_debt/` and dedicated CI were created; no protocol, main verifier, existing workflow or Lean changes. The [detailed 4,214-word research note](../research/obligation_debt/RESEARCH_NOTE.md) contains proofs, counterexamples, evidence, prior-art overlap and next experiments. The initial script at 9d10ae1fcf60 (11:06:02 UTC) passed 63 expected SMT results in CI 49782013425. In that first stage, the primary rank and maximum remaining actor deadline were combined into a strict per-tick potential, controlled obligation creation was analyzed with a replenishment credit, and a two-actor migration lasso refuted replacing Need inclusion by cardinality nonincrease. A resource rewriting example yielded exactly synthesized least linear weights. These abstract examples do not constitute processor executions.

The first deadline theorem presupposes sliding service bounds, not merely complete aligned rounds. Arbitrary round permutations can separate two ticks of one actor by as many as 2W-1 ticks. This limitation led to the second development (6423df6bf193, 11:07:54 UTC): the exact round-mask potential W*r+R+W*z, where R counts remaining ticks in the current round and z marks whether any need is already visited. Four symbolic descent cases and two quantified mask implications establish strict per-tick decrease; 16 pairs of bounded prefix experiments confirm the predicted sharp boundary for arbitrary orders on small abstract instances. The earlier cyclic-deadline model had 15 such pairs. Joint scheduling realizability was added: the known pinwheel instance (2,3,7) is impossible despite total density below one, while (2,4,4) has a feasible period-four schedule.

[CI 49782336015](https://github.com/wachub/cache-coherence-proof-reuse/actions/runs/49782336015) tested commit 6423df6bf19341439d55fc9f1a1f755d9a109506, Z3 4.13.3.0; by 11:08:12.820 UTC all 109 expected answers passed (62 UNSAT, 47 SAT, zero UNKNOWN). [Artifact 16993101218](https://github.com/wachub/cache-coherence-proof-reuse/actions/runs/49782336015/artifacts/16993101218) stores formulas, results, SAT valuations and hashes. No inconclusive solver result occurred. The counterexamples are intentional SAT tests of weakened theories. The main 3,202-check regression was not rerun and is not combined with these counts.

New/expanded research candidates: C14 (deadline and exact round debt), C15 (bounded obligation churn with refill), C16 (migration counterexample and stable witness hypothesis), C17 (joint scheduler realizability), and extension of C03 (synthesized production weights). General mathematics is derived under explicit assumptions, with supporting SMT one-step checks; no claim of original priority or current protocol applicability. Relevant prior work includes timer/ranking approaches, stable schedulers, implicit rankings, multiset resource potentials and pinwheel scheduling. The next discriminating experiment is a separate dynamically dependent service allocator comparing certificate families, minimal bounds, solver cost and mutant rejection on the same transition relation. Keep this theory track isolated unless integration is explicitly requested.

## Phase XIII — December 16 19:20–19:21 UTC (December 17 IST): capacity-aware credit admission

User requested further deepening of the independent theory, promptly and without main-protocol changes. The question is how to bound entry to a finite credit pool rather than only an already admitted command. [Research note](../research/credit_admission/RESEARCH_NOTE.md) and [standalone experiments](../research/credit_admission/experiments.py) derive the FIFO admission recurrence B_i=max(B_(i-1),B_(i-T)+H)+A, with zero base for i<=0, and exact abstract bound H+kA+floor((k-1)/T)max(0,H-(T-1)A). T slots overlap lifetimes; H includes reservation through release; A is the persistent free-slot allocator bound. Counting initial and prior releases establishes the recurrence, and a cyclic allocation schedule with maximal delays realizes it. A bounded-bypass extension substitutes k=1+(K+1)q+c under per-request predecessor/credit conditions. Independent release deadlines are indispensable: a hold-and-wait cycle cannot be dismissed by substituting a circular H. A dependency-DAG contract is proposed, not verified on actual hardware.

[Successful isolated SMT run 49883320115](https://github.com/wachub/cache-coherence-proof-reuse/actions/runs/49883320115), job 153724501512, tested commit `f3f3c3c134c86d5bc54d4baf63fe0ccb0cd57d28`, source blob `ace333fb55e52d9034628b48ab54b31bda885212`, Z3 4.13.3.0. By 2026-12-16 19:21:37 UTC (December 17 IST), all 29 expected results passed: 16 UNSAT, 13 SAT, no UNKNOWN. Ten SAT/UNSAT horizon pairs covered capacities 1–4 and queue positions 1–6; four symbolic recurrence checks, two bypass checks and three mutant witnesses passed. [Evidence artifact 17039286507](https://github.com/wachub/cache-coherence-proof-reuse/actions/runs/49883320115/artifacts/17039286507). First run 49883055972 failed before solving because two symbolic identifiers were unquoted Python names; corrected at the tested commit. No main regression rerun.

All research changes isolated in research/credit_admission and its dedicated CI plus documentation; no main transition semantics, solver modules or Lean proofs changed. No novelty claim. C18 added to the idea ledger.

## Phase XIV — December 18 IST: cyclic credit dependencies and slack reachability

User requested another independent theory investigation. Following C18, [new research note](../research/slack_reachability/RESEARCH_NOTE.md) derives an exact drainage condition for a restricted cyclic credit-pool model: each holder owns one credit at its source and requires one temporary destination credit for atomic completion. Drainability iff every pool reaches a slack pool in the active holder graph, iff no closed saturated set exists. Each completion preserves reachability and cannot increase any slack distance. From a drainable state the only dangerous admissions consume the last free credit of a pool; checking post-admission reachability of that newly saturated pool alone is necessary and sufficient. The minimum number of useful completion events through a target i->j is 1+d(j), the shortest slack-path length plus one, with admissions disabled. A protected-path timed drainage interface is derived under persistent holder identity, atomic completion and independent bounded enabled service. A reachable two-pool starvation lasso preserves safe-state admission but repeatedly disables the target, so weak fairness does not suffice. No actual protocol behavior inferred.

Evidence: independent local Python 3.12.16 / libz3 4.13.3.0 experiment [source](../research/slack_reachability/experiments.py) and [results](../research/slack_reachability/results.json), source SHA-256 e5158accec8badad763d5332bebc03244eefddbd22c3853e328d8cc8b617d542; base commit `2d3fefff69265bed2ab52ee82900399a03611acf`. All 26 SMT checks passed with expected outcomes (18 UNSAT, 8 SAT; zero UNKNOWN) for fixed 2–4 pools with symbolic capacities/counts. Independent recursive finite exploration checked 2,134 count-matrix states, 1,613 completion transitions, 4,543 admissions including 1,804 rejected last-credit admissions, and 2,739 target minima. These counts are not the main regression; no main regression or remote CI run. Exact configuration list, query hashes, initialized lasso and assumptions are in the results/note. The two new candidates C19/C20 are conditional mathematics plus small independent tests. Banker-style deadlock avoidance is established; no novelty claim. Next: split the atomic completion into explicit acquire/release stages and determine when the abstraction remains valid, then address multi-credit demands and coordinated shield scheduling. All changes are isolated research documents and experiment files; no changes to main protocol/verifier or Lean.

## Phase XV — December 20 IST: targeted prior-art audit for bounded progress

User requested a CAV-oriented literature audit and repository documentation. See [Progress literature survey](PROGRESS_LITERATURE_SURVEY.md). Compared McMillan's parameterized relational rankings/stable schedulers (CAV 2024), LVR's automated rank synthesis (POPL 2024), Ditty's directory coherence latency theorem (DATE 2023), SYNTHIA's predictable snooping synthesis, Performal's conditional latency guarantees, prompt-liveness cutoffs, implicit rankings, FLASH and Synapse. These establish substantial overlap: neither parameterized liveness, linear SMT ranks, worst-case coherence latency nor automatic protocol generation alone is a new contribution. A promising but unverified direction is automatic extraction and cost-preserving composition of quantitative progress certificates across shared resources and scheduler contracts; see the C01/C02/C03/C12/C14–C20 novelty update in the candidate ledger. The note corrects the conversational shorthand: 8N+7 is the rank ceiling, 8N+9 the modeled grant bound, 8N+13 the documented issued-command round-length bound; see the precise existing proofs and limitations. Read repository documentation at base 19c86db5a9bd4cbf76756ac14e5d2de41d88f41e. Targeted literature review only, not exhaustive priority determination or fresh source/proof audit. No SMT, simulation or Lean run and no new proof claim; no implementation or historical snapshot changes.
