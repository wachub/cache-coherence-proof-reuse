# Research extension roadmap: architecture as a source of reusable proof problems

This is a set of proposed experiments, not implemented functionality or a literature novelty claim. Use [ARCHITECTURE_PROOF_NOTEBOOK.md](ARCHITECTURE_PROOF_NOTEBOOK.md) for the reasoning and [VERIFICATION_ENGINEERING.md](VERIFICATION_ENGINEERING.md) for exact proof/audit workflow. Extend the current symbolic model in small independently testable layers; preserve alternative architectures as comparison baselines.

## 1. Priorities and dependency ordering

Two streams can proceed independently: architectural breadth and general verification infrastructure. The goal is not to maximize the number of features or solver queries but to create recurring proof patterns and hard counterexamples from which research results can be extracted.

| Experiment | Existing technique to reuse | New difficulty | Deliverable |
|---|---|---|---|
| Set associative L1 | Resource reservation | Arbitrary ways, victim selection | Capacity/dirty writeback and policy certificate |
| Finite shared L2/LLC | Hierarchy invariant + eviction | Inclusion, dirty authority, child invalidations | Shared-capacity proof and revised progress |
| Multiple MSHRs | Persistent IDs + bounded interference | Concurrent commands, matching responses | Resource/transaction identity and request bound |
| Finite shared network | Rank/Need | Backpressure and dependency cycles | Service-window and deadlock certificate |
| Private cache trees | Per-line projection + contracts | Parent/child assume-guarantee compatibility | Arbitrary-topology composition |
| Real speculative cancellation | Authoritative validation | Late replies, ownership and reservation cleanup | Cancellation safety and bounded cleanup |
| Rename/LSQ and multi-issue | ROB producer identity | Resource lifetime, dependencies, memory replay | In-order reference refinement |
| MMU/TLB and interrupts | Version tokens + precise traps | Translation coherence, shootdown and fault ordering | Translation/data refinement |
| Prefetch, DMA, atomics | Bounded interference + tickets | New competitors and synchronization | Noninterference and service guarantees |

A reasonable sequence for architectural work is associativity -> multiple MSHRs -> finite queues/interconnect -> shared capacity and private hierarchies; cancellation and renaming can proceed in parallel with the appropriate interface. This is a suggestion, not a mandatory roadmap. Audit the active integrated transition coverage before depending on it for new liveness claims.

## 2. Architecture experiments and proof recipes

### A. Set-associative private cache and replacement synthesis

Parameters sets S>=1 and ways W>=1 (avoid naming collision with module W). Map a to set(a)=a mod S. Tags indexed by core,set,way. Maintain injective correspondence from live coherence copies and outstanding allocations to legal ways; no duplicate valid tags for one line. Reservation separates an old victim from new allocation; do not allow competing requests to claim same way. Generalize the direct-mapped plan to store chosen way, victim identity, dirty status and target. Evict through the same safe boundary mechanism only if its authority/frame proofs apply.

Begin with deterministic round-robin victim or FIFO. Add LRU using relative recency order rather than unbounded timestamps where possible; prove permutation/order invariant and victim eligibility. Random policy can be modeled nondeterministically for safety, but liveness requires all allowed choices satisfy admission contracts. Policy inputs should be independently configurable.

Experiments: same protocol, capacity and traffic with FIFO/RR/LRU; compare number of proof gates, time, worst-case waiting and observed misses on an explicitly defined synthetic trace. Show a bad replacement mutant losing dirty data or overwriting reserved way. Candidate research result: proof reuse across replacement policies with same permission and reservation contracts; no universal latency/throughput superiority is claimed.

### B. Finite shared cache levels

The existing hierarchy is a per-line resident version chain, so it cannot establish presence/absence, capacity, inclusivity or exclusivity. Add per-level valid/tag/dirty authority and explicit child summary. Choose non-inclusive/non-exclusive first if it simplifies authority; do not confuse absence of a backing cache copy with no coherent data anywhere. On inclusive parent eviction, children must lose permission or transfer dirty authority before parent slot reuse. Exclusive movement requires a unique authority transfer, not necessarily unique clean copies in the same abstract system.

Separate local contracts: parent grants, child revokes, child response and dirty writeback; proof of stable version storage plus handoff. Reuse pairwise WT-connected equality only where both levels hold a relevant valid version. New rank counts outstanding child responses, parent allocation wait and link credits. A directory should not wait for a child that is waiting for the same blocked parent resource. Reserve an escape/writeback slot or order acquisition to break cycle; prove it, rather than assuming infinite capacity. Depth D may now contribute to bounds. Compare inclusive, noninclusive, exclusive as different specifications, not identical correctness claims.

### C. Multiple outstanding coherence commands and MSHRs

Current global busy,target,op per core is single-command. Replace by bounded request table indexed by core,request-slot and ghost sequence ID; each pending/grant/ack/hold names request identity. Per-line projection selects the matching request(s); first restrict at most one outstanding same-line command/core or merge same-address reads, then explicitly support more. Responses carry transaction ID/epoch so a late reply cannot complete a recycled slot. Maintain resource occupancy, slot uniqueness and stable identity through cancellation/reuse. Separate architectural retirement order from backend completion order.

Protect grants until corresponding backend operation, not necessarily head retirement, if data is private; committed writes still obey TSO/PSO order. A spec read waiting for retirement must not hold a resource needed by older work forever. Allocate dedicated progress slot or reserve credit for oldest mandatory work; compare with shared fair allocation and derive service bound as function of number of MSHRs M, not just N. Per-line RR might become per-request RR; queue distance could scale NM. Use compositional rank of local transaction and admission queue. Try proving linearity in N at fixed M, and identify whether product dependence is necessary.

Positive trace: two independent misses from one core overlap and complete out of order, with same architecturally correct retirement. Mutants: mismatched response tag, reuse before late ack, full MSHR pool of younger speculation blocks head, two grants same target with inconsistent ownership. Do not claim old 8N+13 without re-deriving new actor/service contracts.

### D. Finite interconnect buffers and resource arbitration

Dedicated logical lanes are idealized, not physical links. Introduce finite queue capacity, channels, direction, routing, arbitration and credits. Model enqueue blocked by full downstream queue; include response/ack traffic and writeback; separate request and response virtual channels if needed. A progress proof needs actual bounded service, not assumption that an enabled sender can always enqueue.

Use wait-for graph: resource acquisition edge from held to awaited. First design a strict global resource order or acyclic channel dependency graph, prove progress at minimal/maximal outstanding dependency, then add bounded local RR service. For topology/routing that admits cycles, introduce an escape virtual channel with guaranteed capacity and route; prove reachability and arbitration. Compose service windows with the rank/Need theorem: if every relevant actor served in <=w ticks when its obligation is persistent, at most B windows for bounded rank; if blocked by credit, include downstream need in the obligation graph. Measure logical useful events, scheduler ticks, physical link cycles separately. Counterexample from request/response channel sharing may expose deadlock even though coherence alone is deadlock free.

Potential lower-bound experiment: a line with N-1 sharers and a single serial invalidation/ack channel necessarily needs many message events, under a specified protocol and resource model. Compare to parallel reduction macro. Do not claim matching lower bound without proving all allowed controllers in specified class satisfy it.

### E. Arbitrary private and shared cache trees

Move from resident shared depth to actual parent/child directory controllers. Each internal node is client upward and manager downward; define contract for authority, permission, latest version, invalidation completion, outstanding transactions, no spontaneous loss of a protected grant. Use tree-induction or assume/guarantee; avoid circular assumptions such as child progress relying on parent progress relying on child progress with no descending measure. Hierarchy topology is separate input from stable protocol and write/allocate policy.

Start two levels with arbitrary children and single shared root, then recursive tree with symbolic branching/depth. For topology-general bounds use path length, fanout, number of leaves, shared bottleneck and per-hop service window; do not assume L,D independence. A hierarchy generation DSL with typed client/manager interfaces is a plausible extension of prior modular controller-generation work; compare with Synapse, HieraGen and Hemiola before claiming novelty. The present model is not a tree implementation.

### F. Cancellation and more realistic speculation

Current speculative miss runs to completion before architectural head advances. To allow misprediction recovery with in-flight misses, decouple transaction identity from ROB entry lifetime. Tombstone/epoch tracks cancelled request; late response may update cache only if safe and must never write new ROB entry; must consume any required acknowledgement/release and return resources. A cancelled write cannot silently discard dirty authority. Start read-only cancellation; retain underlying coherence completion even if architectural consumer gone. Then consider permission prefetch/upgrade separately from publication. Never expose speculative store data. Keep demand progress protected by bounded speculation credit or reserved demand resources.

Compare: wait-to-complete, discard-result with drain, true cancellation handshake. Prove cancellation is bounded and no resource leak, old demand has guaranteed service, observed traces refine reference semantics. Quantify extra service costs; cancellation may decrease architectural delay but still consume network/slot resources. Wrong-path cache effects are allowed by functional model, so no side-channel security follows.

### G. Register renaming, LSQ, speculative forwarding and multi-issue

Current ROB executes dependency-aware candidates but authoritative path recomputes the architectural result. Introduce logical->physical register map, committed map, free list, producer tags, physical register readiness and checkpoint/rollback for branches. Invariant: architectural mapping values equal reference architectural registers; speculative map's newest writers match live ROB identity; no free tag is referenced by live producer or checkpoint. Reclaim safely after retirement or squash. Add parameterized issue width and port credits; nonconflicting independent updates may commute, while conflicting updates need ordering.

Load/store queue: store address/data private before retirement; loads forward from youngest older matching store; unresolved older addresses cause block or value speculation with validation/replay. To prove bounded progress, cap replay and fall back to an authoritative ordered request; hold or reserve needed resource. Need initialized litmus showing correct forwarding across dependent instructions and replay after late address conflict, plus mutant of stale forwarded result. A useful next refinement is actually retiring a validated result without reexecuting all operations, proving independent validation sufficient for reference result. If address/value speculation predicts wrong operand, validate dependency chain or squash. Existing mini-ISA arithmetic is unbounded integer; commercial ISA compliance requires a real external semantics and bit-vector correctness.

### H. Translation, exceptions and shared devices

MMU/TLB: parameterized address spaces, virtual->physical mappings, ASID, permissions, page-table walks, translation versions and shootdown. Track which translation authority is current; coherent data permission is about physical address, so synonyms/aliases must be handled. Shootdown is a distributed revocation/acknowledgement problem similar to coherence, with progress protection and stale translation checks. Page walk may itself require cache/MSHR resources; reserve resources or prove absence of cyclic waits.

Asynchronous interrupts: precise architectural boundary, committed stores may remain buffered depending on ISA; save/restore correct PC/privilege/context, handle nesting explicitly. Progress statement distinguishes retirement, exception/trap, interrupt and cancellation. An instruction preempted indefinitely cannot be guaranteed retirement without scheduling assumptions; bound interrupt interference or state conditional property.

DMA/I/O/coherent accelerators: separate participants with explicit permissions, atomic operations and ordering domains. Do not give CPU fairness by starving DMA or vice versa. Generalize RR/credit contracts per client category. Prefetch: mark optional requests, demand priority or budget, avoid evicting protected demand state, define cache pollution as performance not safety. Lock acquisition: CAS operation termination does not imply lock acquisition; add ticket/MCS-like fair lock protocol and verify owner release/environment assumptions separately.

## 3. Research methodology experiments

### Track 1: generalized progress-preserving composition

Extract typed objects (transition system, projection, actor set, observation event, persistent target, rank, Need, bound). Mechanize generic theorem: local nonincrease + equal-rank need discharge + finite actor coverage implies quantitative response. Then define composition with stuttering extension, weighted simulation, resource admission and bounded interference. Prove exact requirements for reuse across scheduler changes. Check multiple model families: cache, bounded queue/arbiter, DMA or lock. This is a stronger CAV candidate than counting supported features. The core induction may be elementary; novelty must come from useful generalization, automated certificate construction or empirical evaluation.

### Track 2: automatic proof obligation generation and selective rechecking

Use current Python modules as test corpus. Build typed schema DSL and dependency DAG; infer read/write sets, generate frame, reference, invariant, actor and progress checks. Template inference already exists historically for effect vocabulary. Reuse exact query cache for unchanged gates and lemma instantiation for changed structure. Add fail-closed coverage validation and machine-readable evidence. Compare monolithic induction, per-rule local induction, exact cache, dependency slicing, and abstract theorem application. Measure cold/warm/delta solving cost and agent effort; no speedup claim before experiment.

### Track 3: ranking and controller-policy synthesis

Search finite policy grammar rather than unrestricted distributed synthesis. Unknown choices: RR vs bounded priority; grant hold vs retry; ack processing budget; queue bypass; admission reservation; eviction choice; speculation quota. Given parameterized safety/progress properties, synthesize policy, invariant hints and rank coefficients (CEGIS over template parameters, SMT validation on symbolic sizes). Need explicit observability, local action domains, finite resources, and objective (e.g. minimum provable waiting bound). Candidate generation from finite instances is not universal proof; every accepted policy must discharge symbolic obligations. Distinguish deriving a controller from a designer-supplied atomic protocol from property-driven synthesis of unknown behavior. Compare to ProtoGen/SYNTHIA/Synapse and related synthesis tools using current literature, not cached assumptions.

### Track 4: proof-carrying architecture generator

Input topology, protocol, write/allocate/replacement policies, queue resources and desired properties. Output controller relation plus parameterized invariant, refinement map, rank/Need certificate, actor scheduling assumptions, evidence manifest. Generate only needed contracts; record unsupported combinations explicitly. Later emit gem5 or RTL and prove correspondence, rather than claiming abstract state machine is implementation. A proof of abstract semantics is distinct from hardware equivalence, performance or security.

## 4. Evaluation matrix and preservation discipline

For each extension record (i) baseline and new transition schema, (ii) resource/scheduling assumptions, (iii) all prior properties retained/changed/invalidated, (iv) new invariant and progress bound with units, (v) exact solver evidence, (vi) at least one positive initialized trace and negative mutant, (vii) cost and reuse, (viii) limitations. Keep comparisons controlled: changing arbitration and capacity at once confounds proof/performance interpretation. Use actual actor masks and full integrated coverage as release gate. Maintain alternative failed architecture variants to demonstrate why a proof-driven design choice matters.

Potential benchmark families: same-line ownership thrash, N sharers invalidation, different-line concurrency, repeated PSO bypass, full buffer plus fence, long branch speculation with dirty conflict, MSHR saturation, credit deadlock, hierarchy eviction cascade, TLB shootdown. Vary N,L,D,C,Q,R and new resource capacities; distinguish symbolic proof cost (one query family) from concrete simulation cost. Do not confuse theoretical upper bounds with typical latency. Research papers need a precise baseline and external comparison; verify latest related work when selecting a venue or claiming novelty.

**Build broadly, but store each lesson as a transferable contract and a reproducible experiment.** Update the technique library and catalog when new patterns become implemented, and keep proposals labelled as proposals.
