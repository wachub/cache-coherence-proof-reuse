# Research notebook: architectural and proof design lessons

**Purpose:** retain the reasoning behind the December 2026 symbolic architecture, not merely its final equations. This notebook is a reference for future extensions and for extracting formal-methods papers. Start with [VERIFICATION_TECHNIQUES.md](VERIFICATION_TECHNIQUES.md) for task routing; use [VERIFICATION_ENGINEERING.md](VERIFICATION_ENGINEERING.md) for implementation/audit recipes and [RESEARCH_EXTENSION_ROADMAP.md](RESEARCH_EXTENSION_ROADMAP.md) for future experiments.

## 1. Provenance and the active model

Recorded release: 357323be5c78586e3cfc6a4469623cbecf5f9c33, [full CI](https://github.com/wachub/cache-coherence-proof-reuse/actions/runs/49658594339), [query archive](https://github.com/wachub/cache-coherence-proof-reuse/actions/runs/49658594339/artifacts/16936290240). Z3 4.13.3.0, 2,551 expected answers, including intentional SAT controls. This notebook is a source/document review, not a new solver run.

The active model is the symbolic composition in tools/parameterized_capacity.py (full_initial(), transition()). The older experiment snapshots are separate implementations, not interchangeable aliases. The symbolic version-token translation was manually related to the original source; there is no certified compiler/source equivalence. The following is a dependency map, not a claim that every theorem on every layer was automatically re-established for the outermost relation.

| Layer | File in tools/ | New checks at recorded release | Main purpose |
|---|---|---:|---|
| Control | parameterized_progress.py | 196 | Abstract rank and actor obligations |
| Bridge | parameterized_bridge.py | 13 | Ownership/message/guard implications |
| Single line | parameterized_line.py | 26 | Version-token MESI/MOESI safety |
| Refinement | parameterized_refinement.py | 35 | Actor-labelled forward simulation |
| Composition | parameterized_multiline.py | 204 | Shared CPUs, arbitrary lines, clock |
| Hierarchy | parameterized_hierarchy.py | 224 | WB/WT version propagation |
| Memory order | parameterized_weak_memory.py | 271 | TSO/PSO buffers and reference values |
| Admission | parameterized_instruction.py | 358 | Persistent instruction identity |
| Eviction experiment | parameterized_eviction.py | 19 | Quiescent private eviction |
| ISA | parameterized_miniisa.py | 442 | Reference retirement, branch, traps |
| Eviction service | parameterized_eviction_service.py | 126 | Bounded directory-boundary eviction |
| ROB | parameterized_rob.py | 161 | Dependency-aware private candidates |
| Speculative backend | parameterized_speculative_backend.py | 301 | Actual speculative read misses |
| Capacity | parameterized_capacity.py | 175 | Slot reservation and auto-replacement |
| Total | | 2551 | Recorded expected results |

Parameters: N cores, L modeled addresses/lines, D shared backing cache levels, Q committed store buffer slots, K PSO bypass budget, R ROB entries, C direct-mapped private cache slots, G registers, P program length. Positive integer sizes except K>=0; Boolean protocol and memory-policy switches. These are mathematical integer/array models, not finite-bit-width RTL. Some queries deliberately use fixed sizes for SAT controls; arbitrary-size induction is a separate claim.

## 2. Central intuition: don't verify the cartesian product

A new architectural feature usually changes only a small set of state variables or local actions. Instead of building a new monolithic invariant and rank for every combination, identify three independent things:

* The safety ledger: who has permission, where the current data resides, which messages transfer obligations.
* The progress ledger: whose request is waiting, which actor owes service, how much work can still precede completion.
* The observation ledger: which events are architectural, which are internal, how an operation's identity survives buffering/speculation/replacement.

The ledgers need not use the same state representation. A projection can forget data or metadata for progress while preserving it for correctness. The key proof is that the projection of the *actual new transition* satisfies the appropriate old contract. Extending a state with observational ghost fields is much cheaper conceptually than changing a shared physical resource or scheduler.

An abstract correctness specification should constrain behavior, not accidentally demand physically unnecessary actions. Example: global visibility under coherence is not identical to physical DRAM writeback. An Owned cache can have the newest value while memory is stale. Treat coherence permission, data freshness, memory ordering and persistence as separate contracts.

## 3. Safety: permission and obligation accounting

### Transient states are part of the invariant

Stable modes alone are not sufficient to prove SWMR and data freshness. During recall, invalidation, grant and acknowledgement, permission/data may be in transit. The current line invariant includes directory owner/sharer consistency, wait/message correspondence, mode-specific version properties, active transaction and phase, pending representation, held grant and operation compatibility.

Read parameterized_line.py invariant(), rules() and parameterized_bridge.py inv(), goals(). Typical examples:
- M and E imply unique owner and no ordinary sharer; E implies backing version equals latest.
- MOESI O permits read-sharing but identifies the authoritative owner; read from O is permitted, write needs exclusive authority.
- If no owner, directory backing token equals latest. If owner and backing is stale, the newest data must be in the owner or its in-flight response.
- A sharer bit may remain set until the directory consumes an ack, although the local cache is already I.
- A grant in transit is not yet a readable/writable stable copy. Held grant is a separate post-delivery obligation.

**Reusable design heuristic:** model ownership transfer as conservation of a token or obligation, not as simultaneous changes to all parties. Write a ledger that accounts for intermediate states before attempting induction. A counterexample with two apparent owners may expose an invariant that forgot an in-flight handoff, not a bug in the stable protocol.

### Version and data are different dimensions

A version advances with every successful publication even if the payload is unchanged. CAS compares payload values, not version equality; ABA and repeated data values are legitimate. Old v1.5 used an immutable symbolic payload(version) and required payload(latest+1)=newval to complete a store. An initialized SAT trace with payload identically zero and requested value one showed permanent completion failure. This was a representation defect, not a hardware deadlock. Repair: mutable ghost map updated at publication. The later weak-memory model relates reference memory to payload(latest), with successful CAS and stores updating both and failed CAS preserving them.

General lesson: if an abstraction introduces a guard on a choice that the physical system should be able to make, prove constructive successor existence for *every* legal operand. Uninterpreted data can constrain progress accidentally.

## 4. Evolution of the progress proof — why each change mattered

### Four distinct questions

1. Deadlock freedom: some legal step is available (exclude fresh client issues and trivial idle if the intended statement is useful internal progress).
2. Service livelock freedom: a transaction cannot execute infinitely many useful service steps without finishing.
3. Starvation freedom: each persistent request eventually completes, even while other requests continue.
4. Quantitative waiting: a uniform finite bound in a named metric.

None follows automatically from the previous one. Weak fairness only serves continuously enabled actions. Strong fairness serves recurrently enabled actions. Neither rules out arbitrary finite stuttering, so neither alone gives a uniform elapsed bound.

### Failure 1: transactions finish but a queued request starves

The v1.5 reachable weak-fair lasso alternates competing ownership transactions while a queued request is never selected. Its start is enabled recurrently, not continuously. A transaction rank cannot detect this. Repair: per-line round-robin arbitration; preserve pending identity and use cyclic distance to the arbitration pointer. A new arrival cannot indefinitely move ahead of a persistent target. See LIVENESS_PROGRESS_ANALYSIS.md and FAIR_PROGRESS_V1_6.md.

### Failure 2: granted permission may be revoked before the CPU uses it

Fair directory selection does not force architectural completion if a granted cache loses its permission before its CPU is scheduled. The original starvation theorem needed strong completion fairness. Repair: receiver holds its grant acknowledgement until completing the protected Read/Store/CAS. Directory cannot start a competing transaction on that line until release; CPU has mandatory completion priority. This turns an intermittent opportunity into a persistent one. Other lines remain free to progress. See LOCAL_BOUNDED_ARBITRATION.md.

General pattern: **make the enabling condition stable until service**, rather than imposing stronger global fairness. This applies to locks, credits, network grants, DMA, and resource reservations.

### Failure 3: an event bound is not an elapsed bound

Old rank B(d+1)+R with B=9+4N gave H=(N+1)(9+4N) useful events. Conditional global-transition bound used service-window D, ask-window A and completion-opportunity K: K(A+DH+1). These letters were local to that historical model; don't confuse them with later hierarchy/ROB parameters. The fixed cyclic global scheduler was an intermediate realization. Local actors later allowed arbitrary ordering within a round. Round masks serialize proof traces, not a proposed chip-wide barrier.

The active clock includes N CPU, L directory, NL logical receiver and LD hierarchy-link actors. Each ticks once per complete round, with managed service mandatory when enabled. An arbitrary starting position can cost an additional partial round. Physical networks with finite shared lanes may require a different time bound.

### Failure 4: quadratic rank charged invalidations repeatedly

A request may wait behind O(N) transactions, but a shared copy cannot be invalidated repeatedly without being created again. The amortized potential uses:
    
    20(d+1) when queued, else 0
    + phase credit + 2*S + A

S is number of Shared copies, A unconsumed ack count. Phase credit is 0 idle, 12+4*recall_count+wb_count in revocation, 8 grant due, 4 grant ack. At most one recall and one owner response, so phase credit <=17. Potential <=23N+17. Invalidation consumes one net credit; directory starts spend queue credit; creation of shared copies is paid for by phase descent. Bound 23N+18 useful events in documented checked configurations. With prior service-window argument this gives a conservative 46N+41 modeled completion bound without the bulk change. Do not infer arbitrary-N concrete macro legality from these fixed-size checks alone.

General pattern: when a nested worst-case estimate multiplies two dimensions, ask whether it repeatedly charges the same resource. Account separately for creation and consumption, and charge creation to the event that makes it possible.

### Improvement: bulk acknowledgements and the rank/need theorem

Bulk ack clears all ready ack/wait/share bits in one abstract directory tick. The older concrete checker constructs disjoint single-ack patches and verifies legal sequential expansion. Parallel network lanes deliver independent obligations. With these assumptions, active stage lies in 1..7; idle is 0.

| Stage | Need |
|---:|---|
| 7 | Receiver lanes with invalidation or recall |
| 6,5 | Directory consumes ack/owner response classes |
| 4 | Directory generates grant |
| 3 | Grant receiver lane |
| 2 | Protected recipient CPU |
| 1 | Directory releases acknowledgement |
| 0 | Directory starts next queued request (if pending) |

For pending c, d is cyclic RR distance; rho=8(d+1)+stage when queued, else stage. Range [0,8N+7]. Stride 8 exceeds the maximum stage; a competing start can create new phase work while spending one or more RR credits. Not every step strictly reduces rank: delivering one of several messages may leave stage unchanged.

Reusable theorem schema for target q:
- While pending persists, rank is nonnegative, bounded and nonincreasing.
- Some actor is needed while pending.
- At equal rank, no new actor need arises.
- A selected needed actor discharges its need at equal rank.
- A complete round visits every relevant actor; departure is the target's defined completion/grant.

Assume a full pending round with equal endpoints. Rank stays constant. The invariant Seen(a) => not Need(a) holds after each tick. At the end all actors are seen, contradicting nonempty Need. Therefore each full pending round strictly decreases rank. With the initial partial round, 8N+9 to grant; ask and protected-completion allowances give 8N+13 after backend issue. See proofs/linear_round_lemma.smt2, parameterized_progress.py and parameterized_refinement.py.

**Research opportunity:** this proof form is independent of cache semantics. Generalize to weighted actors, service windows, changing obligation sets, credit replenishment and hierarchical composition. Mechanize finite-round and bounded-response lifting once. Don't label the simple induction itself novel before literature comparison.

## 5. Symbolic scale: from fixed counts to arbitrary counts

The move to quantified SMT arrays avoided enumerating core/line configurations. Prove at arbitrary bounded observed indices. Partition by equality with the affected index; use universal generalization in the mathematical lifting. Shared CPU projection is busy_on(line,core)=global_busy(core) AND target(core)=line. Project op to zero otherwise. Other-line directory/network activity frames a line; a CPU action on another line is still a CPU tick, so must satisfy the selected line's legal idle predicate.

A reusable three-layer verification architecture:
1. Abstract control overapproximation (arbitrary victim sets, abstract ask/complete choice).
2. Richer symbolic concrete invariant and bridge proving each needed guard exists.
3. Actor-labelled simulation proving same pending/rank/Need and actual actor identities.

When modifying the implementation, preserve the narrow projection when possible. But projection equality alone is not sufficient if the new guard disables the old required action. Prove enabledness/totality separately. The arbitrary-size translation proof is about the symbolic relation, not a proof that a source generator or circuit implements it.

Quantifiers over unbounded SMT arrays must explicitly restrict indices to valid domains. Canonical masks for unused values avoid accidental distinctions at out-of-domain indices. Minimum/maximum selection on a finite prefix sometimes needs a small independent induction lemma; avoid relying on quantified solver model construction to discover existence.

## 6. Memory hierarchy and weak ordering

Hierarchy invariant: for a line, v[0] is directory backing token and v[D] is memory; all nonnegative, nonincreasing with depth. WT-connected intervals have equal token values. Prove pairwise order/equality, not merely neighbor order, to avoid asking SMT to infer induction over a symbolic depth. A top update pushes through consecutive WT links; an independent WB-link tick pushes the upstream version down. Private WT strengthens the directory mem token to latest at successful writes. Progress projection erases that token, so this strengthening can reuse rank proof after invariant checks.

A stable top version propagates in <=D complete rounds (D+1 with boundary allowance). This does not force a dirty private owner to spontaneously write back. Generalize via a monotone propagation rank or prefix frontier; shared-capacity hierarchy will require location/ownership accounting as well as version order.

TSO/PSO is introduced at the architectural interface, not by changing SWMR. Store retires into buffer before global publication. TSO head only, PSO oldest per address; reads use youngest matching buffered store or coherent value. Full fence and CAS require buffer empty. This implements an operational fragment, with extra scheduling restrictions; not all allowed ISA executions need be generated.

For a tracked PSO store, position p and bypass count s give rho=(K+1)p+K-s, with 0<=rho<Q(K+1). An older removal lowers p and may reset s; a younger removal consumes bypass credit. Each other publication strictly decreases rho. TSO specializes K=0. Compaction preserves the identity and data of every nonselected store. Use this rank for any finite queue with bounded out-of-order service, not just stores.

## 7. Admission and speculation are progress problems too

An issued backend theorem leaves waiting before issue unaddressed. Persistent offer latches track exact kind/address/data/expected until acceptance. Monotonic ghost tickets follow the operation into store buffer or active command; completion labels name the original ticket. Mandatory ready acceptance; when blocked, force drains and forbid younger admissions that replenish the queue. At most Q drain episodes. With old backend C0=8N+13, A=(Q+1)(C0+2) from capture. A fence waits for publication, not DRAM. CAS termination doesn't imply lock acquisition success.

Mini-ISA uses in-order architecture, private candidates, actual branch resolution and precise synchronous trap entry. Speculative results never publish stores or commit faults. Authoritative retirement either accepts a matching candidate or takes the correct result without repeated replay. The ROB stores predicted PCs and monotonically increasing dynamic IDs; choose youngest older producer and require it computed. Shift suffix only if next PC agrees; trap/ERET/HALT flush, bad writer result invalidates younger computed bits. The current model can execute independent younger operations but still computes architectural results via authoritative path. It is not a fully optimized OoO datapath.

Actual speculative misses reuse the backend, but mark speculative occupancy separately in architectural projection. Keep actual busy for coherence. Result is written to the matching ROB ID only. One per head, no architectural offer, empty committed store buffer, one outstanding coherence command. This simplifies interference accounting; no fairness promised for optional speculative micro-ops or wrong-path execution. To make speculation less conservative, replace each restriction with a resource/credit/liveness theorem, not merely a relaxed guard.

## 8. Eviction and finite capacity

Quiescent eviction alone was insufficient for continuously loaded lines. The requested eviction service uses the next idle transaction boundary even with queued demand. Evict (write back if owner), then run original directory action on explicit intermediate state. Prove prelude invariant and unchanged progress projection; same abstract tick. Active phase rank <=7 yields residual release bound; documented allowance 12 rounds capture-to-service. With an occupied eviction latch, documented 26 external-presentation allowance. These depend on atomic macro and latch interface.

Capacity model chooses slot(a)=a mod C, tags map valid copies and outstanding target to a unique slot. Before issue, a conflicting valid victim triggers a persistent plan storing exact target, kind, queue/ROB slot and dependency witnesses. Block other work, force directory-boundary writeback/invalidation, prove victim remains invalid while waiting, then issue with reservation. Automatic prelude can remove multiple matching waiting copies in one directory tick. Separate proof of local slot safety from resource-level admission. A new finite resource can introduce a dependency cycle even when the old coherence state machine was deadlock free.

Recorded later allowance J=8N+29 for a dispatch/completion including replacement, A'=(Q+1)J, publication Q(K+1)(3J+6), with K=0 TSO. These are mathematical candidate liftings from local gates and inherited scheduling, not freshly machine-checked end-to-end temporal certificates. The integrated choice coverage and episode accounting must be audited (see engineering guide) before strong publication claims. A serialized round has N+L+NL+LD ticks; all quoted linear-N round bounds rely on dedicated service and atomic macros, not linear physical time.

## 9. Durable research heuristics

* Prefer an architecture that makes the proof obligation structural: RR rather than unbounded arbitration; held grant rather than strong fairness; persistent plan rather than repeated speculative admission; finite budget rather than hope of eventual service.
* Prove safety and progress on distinct but related abstractions. Don't discard pending identity, actor label or resource reservation in a progress projection.
* Use a narrow reference machine and explicitly label events. Distinguish store retirement, coherent publication, backing propagation and persistent writeback.
* Make every new optional activity pay a credit or show it cannot interfere with mandatory progress. A proof over enabled opportunities is weaker than a proof that those opportunities are scheduled and remain enabled.
* When introducing a new actor/resource, state whether the old bound metric changes. If a macro is decomposed into real messages, bound its microsteps and contention; do not preserve the old numerical coefficient by fiat.
* Preserve successful and failed proof attempts. A reachable counterexample or an improved ranking function may be more publishable than adding another opcode.

For implementation recipes and audit gaps, follow VERIFICATION_ENGINEERING.md. For concrete next features and research experiments, follow RESEARCH_EXTENSION_ROADMAP.md. These notes do not supersede the exact feature-level source and evidence.
