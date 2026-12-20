# Research contributions ledger — candidate theories, techniques and heuristics

Created 2026-12-16 as a retrospective extraction from the [chronological research record](RESEARCH_RECORD.md), the actual symbolic proof modules, and their recorded CI. This is the **idea-level research ledger**, complementary to the chronological notebook (when and why) and [technique library](VERIFICATION_TECHNIQUES.md) (how to reuse existing code). It is not a list of established novel results. Names below are local working names, not priority claims or names asserted to be new in the literature.

## Evidence and novelty discipline

For every entry, keep two independent statuses: **technical maturity** (observed, checked premises, derived theorem, mechanized theorem, conjecture, refuted) and **novelty assessment** (known background, specific candidate, unresolved prior art). A successful solver run establishes its exact queries, not originality. Generalizing a standard proof rule does not automatically make a paper. Record negative results and demote candidates when prior work subsumes them. Preserve dated revisions rather than silently editing the history of a conjecture. The initial triage below is a research judgment, not an exhaustive literature review.

Evidence baseline: [CI 49732754370](https://github.com/wachub/cache-coherence-proof-reuse/actions/runs/49732754370), tested d8681b8937892796ce77f0f1f7dd262c74f7c99e, 2,821 expected SMT results including intentional SAT cases, 27 separately derived line-induction conclusions. The integrated single-command architecture and the independent multi-TBE backend are distinct proof targets. Historical evidence remains scoped to its original model. No new solver run or theorem mechanization was performed for this ledger.

| ID | Candidate or technique | Technical maturity | Novelty triage |
|---|---|---|---|
| C01 | Rank–obligation bounded response | Local premises checked; trace lifting derived | General proof pattern candidate; elementary core induction, substantial related work |
| C02 | Quantitative actor-preserving composition | Several concrete projections checked; general calculus proposed | Strong candidate if generalized, automated and evaluated |
| C03 | Amortized coherence work accounting | Historical concrete gates and derived bound | Specific ranking candidate; amortized analysis established |
| C04 | Service-opportunity stabilization | Protected-grant design and counterexamples | Known reservation idea; formal transformation candidate |
| C05 | Rank-transparent architectural preludes | Local gates checked; integrated audit open | Specific modular extension method candidate |
| C06 | Persistent identity and bounded admission/bypass | Symbolic checks; temporal bounds derived | Useful general resource contract; novelty unresolved |
| C07 | Demand-safe speculative interference budgets | Restrictive concrete model; more general theorem proposed | Candidate when extended beyond simple credits |
| C08 | Constructive payload abstraction | Historical defect and repair observed | General verification heuristic; ghost state established |
| C09 | Proof decomposition that resolves UNKNOWN | Actual before/after CI evidence | Method/tool candidate; projection and slicing established |
| C10 | Three-ledger verification organization | Retrospective design heuristic | Useful intuition, not theorem |
| C11 | Credit-reserved multi-TBE refinement | Independent symbolic backend checks | Known CHI mechanism; formal resource/progress composition candidate |
| C12 | Joint synthesis of policies and certificates | Proposed | Research program, not implemented |

## C01 — Rank–obligation bounded response

**Origin:** December 15 19:45–19:54 UTC, commits e6f253d818ee and 9708161f39d6; symbolic control e778e8ea0e4b (20:00). See [LINEAR_BOUNDED_ARBITRATION.md](LINEAR_BOUNDED_ARBITRATION.md), [PARAMETERIZED_PROGRESS.md](PARAMETERIZED_PROGRESS.md), tools/parameterized_progress.py and proofs/linear_round_lemma.smt2.

**Problem:** a natural-number rank cannot strictly decrease for every useful message delivery when a phase requires an arbitrary number of independent deliveries. Forcing scalar strict descent can lead to a needlessly large bound or artificial serialization.

**Candidate general theorem.** Fix a persistent request q, a finite actor set A, integer rank r in [0,B], and Need(s,q) a subset of A. While the same q remains pending: (i) r never increases; (ii) Need is nonempty; (iii) at equal rank, Need(s') is a subset of Need(s); (iv) if selected actor a was needed and rank is equal, a is removed from Need. Every completed round visits all actors. A departure must denote the specified response event, not a lost request. Assume the system can continue taking legal ticks; do not derive total enabledness from rank alone.

Proof: suppose a complete pending round has no rank decrease. Every actor initially needed must have been removed by its tick and cannot reappear; no new need can appear. Thus Need is empty at the end, contradiction. At most B+1 complete rounds can elapse before a response (from arbitrary phase allow an initial partial round). Count completion successor explicitly to avoid boundary ambiguity. This is an elementary finite-set/rank argument, not an originality claim.

**Instantiation:** r=8(d+1)+p when queued, p otherwise; d cyclic distance, phase p in 0..7. r<=8N+7. Under dedicated actor visits and bulk ack, documented bound 8N+9 to grant and 8N+13 to command completion. The symbolic control checks and generic SMT lemmas support the argument; there is no independent full kernel temporal proof of the latest composition.

**Potential extension:** replace a complete round by a service window w in serialized ticks in which each relevant persistent actor receives its tick. Then the same argument gives at most (B+1)w ticks from a window boundary; add any initial partial-window allowance if the guarantee is only aligned. For unequal actor windows, use a certified common coverage window, not an unproved sum or max. For blocked actors, expand Need to include the downstream resource needed to enable them; prove a finite closure/dependency ranking. A budget permitting new needs at equal primary rank requires an extra well-founded measure or explicit bound on replenishment; the original theorem does not apply unchanged.

**Discriminating experiment:** mechanize this theorem, apply it to a bounded queue, DMA arbiter and an independently designed cache protocol, and compare proof obligations with relational/implicit rankings and conventional numeric ranks. Mutants: omit actor coverage, allow need recreation, suppress mandatory selected service, or allow disappearing request identity. A proof automation method producing local Need predicates and bounds is a stronger candidate than the elementary induction itself.

## C02 — Quantitative actor-preserving composition

**Origin:** actor-labelled refinement adb38df7cedd, multiline aedd98fcff86, December 15 20:05–20:32. [PARAMETERIZED_MULTILINE.md](PARAMETERIZED_MULTILINE.md), tools/parameterized_refinement.py, parameterized_multiline.py. Reappears in hierarchy, eviction, speculation and TBE extensions.

**Problem:** plain forward simulation transfers safety but allows infinite stuttering, suppressed required service or a changed time metric. A system can preserve all architectural observations and still starve.

**Candidate contract:** an implementation X projects to abstraction Y by pi. For each actual X step, prove a legal Y step (or explicitly legal idle for the same relevant actor), preservation of target identity and response observations, invariant bridge, constructive successor for required service, and coverage of Y's needed actors under X's schedule. For each extra microstep, prove a bounded-stutter/weighted simulation contract. Reuse Y's rank/Need by composition with pi when its premises actually transfer.

If every Y progress round has a concrete realization within W X ticks, and every pre-admission phase has an independent bound A, a response bound of A+W*B_Y may follow after defining the metrics and endpoints. A map that only states that X can simulate Y is insufficient; we need **all** allowed X executions to obey the coverage/weight guarantee. Circular resource assumptions require a descending dependency measure or separately proved closure. This formula is a proposed general interface, not a checked theorem for every composition.

**Evidence:** 35 symbolic line refinement checks, 204 multiline/clock checks; later hierarchy and TBE use actual rule projection and frame. Existing clock size changes from N+L+NL to N+L+NL+LD for hierarchy, and to L+2NL for the independent TBE model. Do not compare round counts as if these were identical physical clocks.

**Research target:** a calculus with typed event/actor interfaces, explicit weights and automatic generation of bridge/coverage VCs. Prove a composition theorem and a conservative rule for adding actors, changing arbitration and decomposing atomic macros. Test on non-cache systems. Related work already includes simulation, assume-guarantee, liveness ranking and quantitative refinement; the candidate distinction is reusable *explicit quantitative progress* contracts validated on configurable finite-resource systems. General theorem, tool and evaluation remain open.

## C03 — Amortized shared-copy and acknowledgement accounting

**Origin:** b80f5d65eb89, December 15 19:46:36 UTC. [LINEAR_BOUNDED_ARBITRATION.md](LINEAR_BOUNDED_ARBITRATION.md).

A naive waiting estimate multiplied O(N) competing transactions by O(N) invalidations per transaction. The same shared copy cannot be invalidated twice without recreation. Count creation as well as consumption: 20(d+1) queue credit when queued, plus phase credit P, 2S for shared copies and A for unconsumed acknowledgements. Phase credit <=17; S,A<=N, d<N. Hence potential <=23N+17 and documented at most 23N+18 useful service events including grant. Invalidation consumes net credit; phase or queue descent pays for new copies/obligations. Single-ack work bound is distinct from constant-tick bulk phase round bound. Prior local scheduler argument gives conservative 46N+41 round lengths for single-ack completion.

**General heuristic:** construct a resource-production ledger and search for nonnegative weights that pay for creation and consumption. For event e with resource-count change delta_e, impose w dot delta_e <=0 for interference, <=-1 for useful descent, and account for queue/phase resets. Symbolic parameter-dependent deltas may require template families rather than a simple linear program. A candidate inferred at small N is not an all-N certificate; verify actual symbolic transitions.

**Evidence boundary:** concrete variants and documented arithmetic; universal original-controller source correspondence, matching lower bound, shared physical network timing not proved. Related predictable-coherence research already derives worst-case bounds. A fair comparison must use the same contention model and time unit. Potential contribution: automatic synthesis of amortized potentials from guarded transition schemas and demonstration of bounds sharper than independent worst-case multiplication.

## C04 — Service-opportunity stabilization

**Origin:** November 5 weak-fair starvation witness 58dd612e9de5; November 6 RR repair 70875d4e5f4e; December 15 held-ack change 6909e4882ba6 (19:40:39). [LIVENESS_PROGRESS_ANALYSIS.md](LIVENESS_PROGRESS_ANALYSIS.md), [LOCAL_BOUNDED_ARBITRATION.md](LOCAL_BOUNDED_ARBITRATION.md).

A fair grant does not imply command completion: a competing grant may revoke permission before the CPU uses it. Holding acknowledgement until completion stabilizes the opportunity, and a mandatory local tick consumes it. A premature-release mutant and two-line initialized concurrent-protection witness distinguish mechanism from global serialization.

**Candidate transformation:** given a request and transient enabling resource, add a reservation owned by the request when the opportunity arises. Until matching completion/release, prohibit interfering revocation, preserve enabling conditions, and force service by the owner's next bounded tick. Prove authority safety, stable enabling, completion eligibility, bounded release and absence of cycles introduced by holding resources. It is unsound to simply reserve every resource: two requests can hold resources each needs to release the other. Strong fairness can be replaced only for the specific stabilized action with an appropriate weak/bounded actor assumption.

**General applications:** lock handoff, credits, DMA and cache victim reservations. Reservation/handshake is an established architectural idea; a formally justified general transformation with deadlock side conditions is a possible contribution, not the invention of reservations. Compare against CHI and conventional protected/atomic transactions. Evaluate waiting, throughput cost and concurrent progress versus retry-based mechanisms.

## C05 — Rank-transparent architectural preludes

**Origin:** 283734e75eb6 (December 15 21:51:21), then bfc27c168f5f (21:59:03). [MINIISA_SPECULATION_EVICTION.md](MINIISA_SPECULATION_EVICTION.md), [ROB_SPECULATION_CAPACITY.md](ROB_SPECULATION_CAPACITY.md).

Quiescent eviction may starve under continuous demand; service at the next idle transaction boundary. Writeback/invalidate before the original directory action in the same abstract tick. Let P(s,m) be the new prelude and T(m,s') the actual old action. Check invariant at m, unchanged progress projection pi(s)=pi(m), observation/frame constraints, and existence of a valid T successor for the chosen actor. Then P;T can reuse old abstract rank and Need without claiming that arbitrary inserted steps are free. If the prelude consumes separate physical cycles, bound that cost and revise time metric.

**Risk:** a prelude that preserves rank can disable the next required action or interact with another prelude; it can also starve a different resource if priority is uncontrolled. Nested explicit requested eviction and automatic replacement, full planned issue successor, and representative variants are current audit targets, not newly found bugs. Existing local checks do not close the full outer temporal proof.

**Candidate extension:** classify updates by projection support and guard effects, automatically infer legal insertion points and check compatibility of several preludes. Study eviction, prefetch cleanup and translation shootdown under same contract. Compare with standard stuttering/atomicity/refinement reasoning. The possible novelty is a practical progress-preserving extension generator with checked enabledness and cost, not the fact that unchanged rank stays unchanged.

## C06 — Persistent identity, admission and bounded bypass

**Origin:** December 15 weak-memory ce0a851c4a37, persistent instruction d7276e91b63c, later capacity e7da47abafd1. [HIERARCHY_WEAK_MEMORY.md](HIERARCHY_WEAK_MEMORY.md), [INSTRUCTION_STARVATION.md](INSTRUCTION_STARVATION.md).

A command-completion theorem is not a guarantee that a presented command enters the controller. A persistent offer freezes operands and receives a fresh ticket; it cannot be overwritten or bypassed by younger offers when ready. Forced drain reduces buffer occupancy while waiting. Captured-offer bound A=(Q+1)(C0+2), C0=8N+13. Publication is separate from store retirement. For PSO track a store at position p with skip count s, rank (K+1)p+K-s: older removal reduces p enough to pay for skip reset, younger removal spends skip credit; nonpublication preserves rank. At most Q(K+1) publications including target. TSO specializes K=0. CAS response is not eventual lock success.

**Potential generalization:** persistent identity through a chain of queues and resource transfers, with stage-specific finite interference budgets. For serial stages sum proven stage bounds; for repeated stages require finite episode count; for overlapping stages use dependency/cost analysis rather than blindly adding or multiplying. Per-stage progress must not rely circularly on another stage. General rank for bounded bypass is elementary and may be known; investigate a reusable end-to-end admission/response certificate generator.

**Experiment:** finite TBE allocation with persistent offered demand, fair credit arbitration, speculation quota, and exact generation identity. Prove a bounded waiting property for credit capture itself, not just the command after credit. Mutant: free slots exist recurrently but target is never selected. This is open for current multi-TBE backend.

## C07 — Bounded speculative interference and authoritative fallback

**Origin:** mini-ISA 7f9f839b159d, ROB 7f99772c1a9d, real miss f0547fbe2203, empty-buffer restriction 52c44cdcd05b (December 15 21:48–22:00). [ROB_SPECULATION_CAPACITY.md](ROB_SPECULATION_CAPACITY.md).

The architecture distinguishes actual backend occupancy from architectural busy. Private speculative result becomes visible only after authoritative validation; mismatch falls back instead of unbounded replay. One credit per architectural head and empty committed buffer prevent optional speculative misses from repeatedly consuming service before publication. Actual coherence busy remains in its progress invariant even when masked from architectural observation. No guarantee for wrong-path micro-ops; no timing noninterference or general cancellation.

**Candidate general principle:** optional work should have a separately verified interference budget whose replenishment requires mandatory progress. If each optional episode lasts <=S and at most k such episodes can delay a persistent mandatory operation, the extra cost is <=kS, subject to resource release, no nested unbudgeted delay, and base-bound assumptions. A credit counter alone does not establish that S is finite. Authoritative fallback needs a guaranteed path that does not depend on the same speculative failure repeating.

**Next experiment:** multi-MSHR demand escape resource, bounded cancellation cleanup and retirement validation that avoids full recomputation. Compare quotas versus reserved demand credits. Prove stable demand admission, exact late-response identities, and bounded architectural replay. The current conservative restrictions are not a general theorem for modern OoO execution.

## C08 — Constructive data abstraction

**Origin:** November 5 v1.5 six-step initialized SAT payload stall, November 6 mutable ghost map repair. [LIVENESS_PROGRESS_ANALYSIS.md](LIVENESS_PROGRESS_ANALYSIS.md), [FAIR_PROGRESS_V1_6.md](FAIR_PROGRESS_V1_6.md).

An immutable symbolic version-to-value map plus a completion guard requiring a chosen new operand can make legal stores permanently impossible. Repair with mutable ghost map updated at publication; old version values remain stable. Separate freshness token equality from actual payload equality; CAS compares payload. General heuristic: for every concrete legal input and abstract state satisfying the intended invariant, construct an admissible successor; data abstraction should not impose accidental restrictions. Not a new ghost-state theory. A general diagnostic tool distinguishing abstraction-induced deadlocks from protocol deadlocks would be an open research direction. Compare initialized witnesses before and after repair, including repeated values and ABA.

## C09 — Proof decomposition as a remedy for solver inconclusiveness

**Origin:** December 16 06:11 UTC, 7c6e249d16ae. [CHI_TBE_EXTENSION.md](CHI_TBE_EXTENSION.md).

This is the strongest observed workflow example so far. Original direct multi-TBE induction: 180/184 expected; UNKNOWN on start_rqR, bulk_ack, accept_wb_E, accept_wb_O. Two failed CI runs 49665364215 and 49665539177. New proof: recheck original line lemma in original vocabulary; fresh raw-guard and exact same-line projection gates; off-line frame gate. At arbitrary observed ell, substitute local theorem if ell=x, frame otherwise. The 27 global conclusions are separately recorded with explicit dependency IDs, not counted as solver UNSAT. New backend passed 207 checks and 27 derived conclusions; clock syntax fixed separately; final combined CI 49732754370 passed.

**General workflow:** derive a narrow interface lemma L in minimal vocabulary, prove actual extended transition supplies L's assumptions, then apply L to projected state. Avoid injecting unrelated quantified arrays, even if logically redundant. A sound automated tool must ensure free-variable substitution, complete frames, correct quantifier domains and exact theorem/query identity. A cache hit of an identical query is different from a derived result. Use the actual transition, not a hand-built approximation missing variants.

**Research opportunity:** dependency-directed decomposition/lemma instantiation that can recover from UNKNOWN. Compare monolithic verification, local slicing, incremental contexts, exact caching, and logical reuse. Replay the four original scripts and the full revised set on identical solver settings with repeated timings and check counts; log solver reasons. The existing observation is a successful rescue, not a controlled speedup benchmark. Prior work on modular verification and SMT slicing is extensive; novelty must be an algorithm or demonstrated advantage beyond standard case splitting.

## C10 — Three-ledger architecture reasoning

**Origin:** retrospective extraction December 15 22:19, dbbd0853b18e. [ARCHITECTURE_PROOF_NOTEBOOK.md](ARCHITECTURE_PROOF_NOTEBOOK.md).

Safety ledger: permission/authority and outstanding messages; progress ledger: persistent target, obligations, resource credits; observation ledger: architecture-visible events and identities. Their projections have different information requirements. A ghost identity may be dispensable for coherence safety but indispensable for response correctness. Data may be erased from control proof but not actual CAS comparison. This is a design heuristic, not yet a formal decomposition theorem. Candidate experiment: annotate state variables and actions by ledger, infer dependencies, and compare proof slicing coverage/cost. Never assume independence merely from category labels; actual transitions may couple all three.

## C11 — Credit-reserved multi-TBE resource refinement

**Origin:** December 15 22:38, 081f25a7eb07, final verified December 16 06:13. [CHI_TBE_EXTENSION.md](CHI_TBE_EXTENSION.md).

Finite slot states free/reserved/active; inverse address-to-slot and slot-to-address mapping; epoch tracks identity across reuse. Accepted credit binds real storage. Snoop actors need no demand slot. Existing line controller is preserved under exact projections. 207 TBE checks, 63 clock checks and 27 derived conclusions; initialized two-outstanding witness. Generation is a ghost, not actual transmitted response tag. Independent target only, no frontend/ordering/capacity integration or fair pre-credit guarantee.

Known CHI ideas are inspiration, not claimed inventions. Potential research: a compositional resource contract for progress when request, snoop, response and writeback resources have finite capacity. Need dependency ordering or escape resource theorem, full actor/port scheduling and actual tagged late replies. Prove that a full demand pool cannot block required response or snoop service through another shared buffer. The current dedicated lanes do not establish that stronger property. Compare to gem5 CHI transaction storage and credit/retry, and prior protocol synthesis frameworks.

## C12 — Joint synthesis of architecture policies and proof certificates

**Origin:** prospective direction recorded in December 15 research roadmap; not implemented. [RESEARCH_EXTENSION_ROADMAP.md](RESEARCH_EXTENSION_ROADMAP.md).

Inputs: topology, observability, finite resources, operations, policy grammar and safety/response goals. Unknown choices: arbitration, grant protection, credits, ack budget, bypass, escape resources and eviction. Search a finite grammar plus ranking templates; use counterexamples to refine, accept only after symbolic proof. Objective can minimize a certified bound subject to resource budgets, but optimizing a loose bound does not guarantee improved physical latency. Need separation between synthesis of unknown behavior and generation from designer-supplied stable protocol. Candidate research program combining C01–C11; no general decision procedure or synthesis success claimed.

## Initial literature anchors and novelty tests

A targeted literature check on 2026-12-16 establishes **overlap**, not a comprehensive novelty search. Do not claim first parameterized coherence proof, first liveness proof for hardware, first worst-case latency analysis, or first compositional verification. Start with:
- Choi, Chlipala and Vijayaraghavan, [Hemiola, CAV 2022](https://adam.chlipala.net/papers/HemiolaCAV22/): Coq DSL and serializability-based hierarchical coherence proof. Compare our progress-aware reuse, not generic hierarchy verification.
- McMillan, [Toward Liveness Proofs at Scale, CAV 2024](https://link.springer.com/chapter/10.1007/978-3-031-65627-9_13): relational rankings, stable schedulers and industrial CPU memory-subsystem case study. Especially relevant to C01/C02. Compare exact local proof premises, expressiveness, bounds and automation before asserting distinction.
- Lotan and Shoham, [Implicit Rankings for Verifying Liveness Properties in First-Order Logic, TACAS 2025](https://link.springer.com/chapter/10.1007/978-3-031-90643-5_20): first-order ranking reductions; compare automatic certificate generation and parameterized liveness.
- [Predictable Cache Coherence project, University of Waterloo](https://caesr.uwaterloo.ca/projects/predictable-cache-coherence/): SYNTHIA and Ditty, predictable synthesis and directory worst-case latency. Compare actual resource and arbitration assumptions, not coefficients across different time units.
- [gem5 Ruby CHI](https://www.gem5.org/documentation/general_docs/ruby/CHI/): transaction buffers, resource reservation and snoop handling; design reference for C11, not evidence of our novelty.

Next literature task: build a claim-by-claim matrix with precise theorem statements, assumptions, supported architectures, automation and evaluation; record any work that subsumes a candidate. Also examine bounded response, distributed termination/round complexity, amortized resource analysis, assume-guarantee progress, refinement under stutter, and proof-impact analysis outside hardware. Search dates and publication dates separately. Update this section when literature changes the claim.

## Working priority and publication gates

Prioritize C01+C02+C09 as a combined **quantitative proof reuse** investigation, supported by C03/C05/C06 as demanding instances. C11 is an important resource stress test, not a standalone novelty claim. C04/C07 may become general architectural transformations if their side conditions and costs are proved. C12 is longer-term. This ranking is retrospective and revisable, not a venue acceptance prediction.

Before calling a candidate a research contribution, require (1) exact formal problem and assumptions, (2) checked theorem or clearly scoped experiment, (3) independent comparison with relevant prior work, (4) meaningful baseline and negative controls, (5) reproducible code and evidence, and (6) explicit limitations. Prefer a narrow defensible result to a list of features.

## Append/update protocol

Use permanent ID, date UTC, source commit and notebook phase. Record the original observation, precise theorem/algorithm/heuristic, why old approach failed, proof sketch, hypotheses, checked vs derived evidence, known overlaps and unresolved novelty, counterexamples/negative controls, generalizations, and next discriminating experiment. If an idea is refuted or found in prior work, append that result; do not delete the record. Link related catalog strategy IDs for actual implementation. The chronological record should link any substantive new or changed candidate, and the ledger should link back to the dated episode.

## C13 — Translation-authority refinement through actual coherent reads (2026-12-16)

**Origin:** VM extension cb1de06b5b82, tested 786058fb3f12; [Phase IX](RESEARCH_RECORD.md), [VIRTUAL_MEMORY_MMU.md](VIRTUAL_MEMORY_MMU.md). **Technical maturity:** local symbolic safety/authorization premises and initialized traces checked, general temporal refinement and dynamic mapping theorem open. **Novelty:** standard MMU/TLB mechanisms and refinement are established; this is a candidate reusable contract, not a claim of originality.

Separate three authority/identity dimensions: (i) virtual translation and permissions indexed by ASID/VPN; (ii) physical coherence and versions indexed by physical address; (iii) persistent request ticket/opcode/VA. Define an authoritative translation function F(asid,vpn) from page-table image. Each valid TLB entry must equal F at its tagged key. A walk reads actual backend payload, with a read-only protected-prefix invariant connecting returned PTEs to F. Only after a successful check of R/W/X/U and physical bounds may a data operation issue; aliases that translate to one physical address use one coherence state. A fault must not dispatch a data write and must preserve request identity until response. For immutable tables these conditions avoid reproving physical coherence when translation is added.

**Evidence:** 210 expected SMT checks at CI 49738873868; initialized root/leaf read traces, TLB-hit denied write, user denied supervisor-only page. Full integrated processor, scheduler totality and temporal lifting not established. The immutable table assumption is strong: no dynamic page reuse or concurrent PTE changes are handled. The user/supervisor model and page geometry are intentionally abstract.

**Discriminating generalization:** make mappings mutable and assign translation epochs; prove that authorization remains valid through dispatch or that revocation waits for all prior-authorized operations to finish. Establish ordered PTE publication, shootdown, stale-walker suppression and safe physical frame reuse. Compare per-ASID epoch invalidation, targeted shootdown, and reference-count/pin mechanisms. Prove both safety and bounded cleanup using C01/C02/C04/C06. A translation-cache hit must not bypass protection after a mode change; a stale walker must not refill after revocation. A concrete late-refill mutant and alias/reuse witness should distinguish the approaches. Investigate relevant existing MMU/TLB coherence verification before any novelty claim. Repeated regex capture errors during trace construction also reinforce C09's typed term generation requirement.

## 2026-12-16 update — C01, C02 and C09: mechanized proof foundations

Technical maturity upgraded: [proofs/QuantitativeProgress.lean](../proofs/QuantitativeProgress.lean) passed Lean 4.19.0 kernel checking and axiom audit in [CI 49742324585](https://github.com/wachub/cache-coherence-proof-reuse/actions/runs/49742324585), tested 84b4d3ddadcf, artifact 16973116875. [Mathematical rigour record](MATHEMATICAL_RIGOUR.md) supplies exact statements, assumptions and mapping to concrete SMT obligation names. Chronological origin: Phase X in RESEARCH_RECORD.md. No claim of novel priority. No protocol code changes or additional SMT regression in this episode.

- C01: window_strict_descent, bounded_response, state_bounded_response, phase_rank_bound, partial_window_response and mark_implies_visited are now kernel-checked abstract theorems. Strict response endpoint k<budget avoids an off-by-one; initial partial-window delay explicitly accounted for. Conditional B=8N+7 yields (8N+9)w from arbitrary start if next full boundary is within w. The no-discharge counterexample shows why rank and actor coverage alone are inadequate. Remaining: actual finite-clock totality/cardinality and concrete SMT-to-Lean state interpretation.
- C02: projected_trace and projected_bounded_response preserve exact actor and tick metric and require matching response-event soundness. compose_response adds sequential budgets at successor-state handoff. General weighted/microstep refinement and cyclic resource dependency calculus remain proposals; actual full processor instantiation is not done.
- C09: indexed_invariant now has a reusable Lean proof of the pointwise local-step/off-index-frame rule. This is the mathematical rule behind the TBE UNKNOWN resolution; the actual SMT projection and local lemma certificates are not imported into Lean. Typed term translation and controlled proof-decomposition benchmarks are still required.

Next discriminating experiment: use a common typed transition representation to produce both Lean obligations and SMT queries, and explicitly instantiate the state-machine contract. Check clock cardinality and initialized scheduler totality rather than assuming infinite legal traces. Compare proof effort and trusted base with monolithic SMT and existing formal frameworks. Standard mathematical induction and forward simulation are background; novelty remains unresolved.

## 2026-12-16 update — isolated theory laboratory (C14–C17 and C03 extension)

Origin: Phase XII of [RESEARCH_RECORD.md](RESEARCH_RECORD.md), [theory note](../research/obligation_debt/RESEARCH_NOTE.md), independent [SMT source](../research/obligation_debt/experiments.py). CI 49782336015 at tested 6423df6bf19341439d55fc9f1a1f755d9a109506, Z3 4.13.3.0, 109 expected answers (62 UNSAT,47 SAT). No main protocol, verifier or Lean modifications. Technical maturity below distinguishes derived general statements from finite examples; novelty is preliminary.

### C14 — State-sensitive deadline and round-debt potentials

**Technical maturity:** conditional theorems with symbolic SMT one-step implications and small tightness experiments. **Novelty:** timer/ranking and bounded service are established; exact state-sensitive formulation and composition method are candidates, not priority claims.

Under nonnegative nonincreasing r, persistent request, nonempty Need, and noNew/discharge at constant r, let D=max remaining deadline of needed actors. If D in [1,W] and every surviving need at flat rank decreases its deadline by at least one, W*r+D strictly decreases per pending tick. Rank-dependent deadline ceilings W_h give prefix(r)+D, where prefix(r)=sum_{h<r} W_h. Quantified maximum witnesses avoid an explicit symbolic cardinality/sum. The bound W*r_initial+D_initial is tight for the singleton-need cyclic abstract contract. The sliding assumption is not interchangeable with arbitrary permutation rounds: the same actor's service gap can be 2W-1.

For the exact round mask, W actors, R=W-|Seen| and z=indicator(Need intersects Seen), the alternative W*r+R+W*z strictly decreases per pending tick. Proof splits rank equal/drop and round reset/no reset. At an equal-rank reset, surviving Need implies an already seen needed actor before the tick, so old z=1. At the aligned boundary the bound is (r+1)W; at arbitrary start it is state-dependent, charging an extra W only if z=1. Worst case for r<=B is (B+2)W-1. Thirty-one SAT/UNSAT horizon pairs across both abstract clocks support tightness; the general constructive argument is in the note. This is not a tighter proven bound for the current processor until exact mask-cardinality, actor mapping, all transitions and totality are established.

**Next test:** on a separate service allocator compare old rank–Need windows, local countdowns and exact mask debt under identical scheduler assumptions. Investigate whether phase-specific budget inference and existential max witnesses reduce solver effort. Compare against timers/rankings and stable-scheduler literature before any originality claim.

### C15 — Amortized obligation churn

**Technical maturity:** derived conditional theorem with symbolic SMT arithmetic and mutant; full independent application open. **Novelty:** standard amortized/lexicographic arguments; specific interface for architecture composition is a candidate.

Relax noNew at constant primary rank using c>=0 and c'<=c+K*(r-r') with K>=0, r'<=r. If both r and c stay constant, require the original Need/debt premises. If primary drops or credit is spent, allow controlled new Need or deadline renewal. F=(K+1)*r+c strictly decreases in the former two cases. The new potential W*F+D (or W*F+R+W*z for the exact round model) therefore strictly decreases per pending tick; bound W*((K+1)*r0+c0)+D0. Excess refill of K+1 for a unit rank drop can preserve F; the SAT mutant demonstrates why the premise matters. Does not establish actual finite retries or legal successors by itself. Hypothesis: synthesize a common minimal refill coefficient from guarded transition effects and use it to compose resource handoff, bounded replay and interference allowances. Preserve request-specific debt through handoffs.

### C16 — Obligation migration counterexample and stable witnesses

**Technical maturity:** explicit infinite 2-state lasso; persistent witness synthesis hypothesis open. **Novelty:** known-style fairness/justice counterexample; specific failure mechanism relevant to our framework.

With rank zero, actor order A,B,A,B,..., alternate Need={B},{A}. Cardinality stays one, selected-need discharge holds vacuously and actor coverage is bounded, yet no response. SMT finds the lasso; noNew rules it out. Interpreted as changing wait-for dependencies, each instantaneous graph can be acyclic while chosen actors are always blocked. This is not strong fairness of enabled service. Static common dependency order cannot exist for the two reversed edges. Hypothesis: infer a stable witness/subrank, permitting witness migration only via C15 credit. A per-state existential enabled actor is not a persistent progress witness over a whole plateau. Test against adversarial dynamic dependency systems and stable scheduler techniques.

### C03 extension — least weights for abstract production grammars

New experiment: Q->at most K S, S->A, A->empty yields necessary/sufficient strict unit-decrease inequalities w_A>=1, w_S-w_A>=1, w_Q-K*w_S>=1 and componentwise least weights (2K+1,2,1). SMT verifies minimality and actual symbolic count descent for K=0,1,2,4,8, plus symbolic K lower bound. Reintroducing S from A makes strict positive linear weights impossible. Branching four-type example has least weights (7,2,2,1). For a finite acyclic single-token production grammar with finite rules, recurrence w_i=1+max_m sum_j m_j*w_j in reverse topological order yields least weights and an exact worst-case useful-work bound when productions are freely applicable, no external arrivals and complete deletion is possible. This is established-style multiset analysis, not the actual cache potential or a new priority claim. Candidate direction: extract and solve guarded resource accounting constraints automatically, validate symbolic all-size effect premises, distinguish template failure from protocol failure.

### C17 — Joint realizability of heterogeneous service contracts

**Technical maturity:** known mathematical obstruction reproduced by SMT; demand-aware scheduling synthesis proposal open. **Novelty:** pinwheel scheduling is established; application to quantitative refinement/architectural contracts is the research question.

For single-actor-per-tick unconditional sliding deadlines W_a, load sum 1/W_a<=1 is necessary, not sufficient. (2,3,7) has density 41/42, yet every interior C forces A on both adjacent ticks and excludes B from a 3-window. Local UNSAT proves horizon-independent impossibility (known pinwheel obstruction). SMT finds period-four schedules for (2,4,4) and (2,4,5), period-three for (3,3,3). Failure of one candidate period is not global impossibility. Hence a collection of independent quantitative contracts may be inconsistent. Hypothesis: use scheduler games with environment-driven Need, deadline counters and actual enabled choices to synthesize a realizable arbitration policy and a certificate jointly (C12). Demand-conditional promises differ from unconditional pinwheel tasks; compare both. See research note for targeted prior-art links and experimental plan.

## C18 — Capacity-aware resource admission and noncircular lifetime contracts (2026-12-17 IST)

**Origin:** Phase XIII; [theory note](../research/credit_admission/RESEARCH_NOTE.md). **Maturity:** conditional theorem, constructive tightness example, symbolic recurrence checks and ten finite tightness experiments; actual resource-dependency integration open. **Novelty:** max-plus recurrence, queueing/response-time and credit scheduling are established areas; specific quantitative composition and automatic certificate extraction remain candidate directions, not originality claims.

For T interchangeable slots, each initially occupied slot released within H ticks and each admitted slot released within H ticks from its post-allocation state, a persistent FIFO target at position k is admitted within B_k=H+kA+floor((k-1)/T)max(0,H-(T-1)A). Here A is the worst allocator delay under persistent availability, no untracked consumers or overtaking, at most one grant/tick. Counting old releases gives the recurrence B_i=max(B_(i-1),B_(i-T)+H)+A. It is tight in the abstract model (maximal lifetime and allocator delays, cyclic slot assignment), not necessarily in the processor. Long-run per-admission bound tends to max(A,(H+A)/T), explaining the resource vs allocator bottleneck. C15 bounded churn applied to admissions gives at most (K+1)q+c+1 grants before/inclusive of target when predecessor count q never increases and younger grants spend credit c, replenished at most K per predecessor removed. Separate FIFO-removed lasso, release and service mutants demonstrate why resource conservation is insufficient.

[Successful isolated SMT run 49883320115](https://github.com/wachub/cache-coherence-proof-reuse/actions/runs/49883320115), job 153724501512, tested commit `f3f3c3c134c86d5bc54d4baf63fe0ccb0cd57d28`, source blob `ace333fb55e52d9034628b48ab54b31bda885212`, Z3 4.13.3.0. By 2026-12-16 19:21:37 UTC (December 17 IST), all 29 expected results passed: 16 UNSAT, 13 SAT, no UNKNOWN. Ten SAT/UNSAT horizon pairs covered capacities 1–4 and queue positions 1–6; four symbolic recurrence checks, two bypass checks and three mutant witnesses passed. [Evidence artifact 17039286507](https://github.com/wachub/cache-coherence-proof-reuse/actions/runs/49883320115/artifacts/17039286507). First run 49883055972 failed before solving because two symbolic identifiers were unquoted Python names; corrected at the tested commit. No main regression rerun.

Next: derive H from actual hold-and-wait dependencies using an acyclic service-class order or a separate well-founded escape certificate. Joint scheduler realization and invocation bounds remain premises. Compare independent two-pool model against exact longest response-free paths and cyclic dependency mutants. Keep experiments separate from the main protocol.

## C19 — Slack-reachability certificate and localized last-credit admission (2026-12-18 IST)

**Origin:** Phase XIV; [research note](../research/slack_reachability/RESEARCH_NOTE.md). **Maturity:** mathematical equivalence for arbitrary finite pool count under restricted atomic completion, SMT obligations for fixed n=2,3,4 with symbolic integer capacities/counts, independently searched small state graphs. **Novelty:** safe-state/Banker reasoning is established; specialized localized check and its quantitative certificate composition are candidates only.

Each holder i->j keeps one source credit and needs one temporary destination credit; whole completion atomically returns both. Define slack S from unowned capacities and d(i) shortest distance to S. Drainability with admissions disabled iff every node reaches S iff no nonempty saturated set is closed under outgoing holder edges. Equivalently each full node has a positive edge to a strictly smaller witness rank in [0,n-1]. Every enabled completion preserves reachability and all finite distances are nonincreasing: any path using the removed edge can be truncated at its newly slack source. From a drainable configuration, admitting a holder consuming a non-last slot is safe; consuming the last slot of v is safe iff v reaches surviving slack in the *post* graph including the new edge. This replaces a global check by a localized test of the only node losing slack. Cyclic dependencies may be safe; unrelated spare capacity is insufficient. Neither conclusion applies automatically when temporary credit acquisition and release are separate blocking phases.

## C20 — Exact target-work distance and starvation despite safe admission (2026-12-18 IST)

**Maturity:** conditional exact minimum-work theorem, checked finite targets, reachable adversarial lasso, protected-path timed theorem not experimentally checked under concurrent timed admissions. **Novelty:** graph distance and safe drainage are standard-style; the target-specific composition is a research candidate.

For an admitted target i->j in the C19 model, minimum useful completion count including target is 1+d(j) with admissions disabled. Backward traversal of a shortest path attains it; tracing first slack-producing completions backwards gives lower bound. A selected path's pools can be protected against new source admissions, leaving unrelated admissions subject to C19; their slack then never decreases. With persistent selected holder identity and independent continuously-enabled completion deadline W, process the original path backwards and then target, obtaining W*(1+d(j))<=nW. Shield manager selection, joint fairness and non-atomic refinement not proved. Counterexample: capacities (2,1), target A->B, rival B->A, repeat completion and re-admission of rival. Both states are drainable and admissions legal, but the target is only intermittently enabled; weak fairness permits starvation. Safe-state admission is structurally different from bounded starvation.

**Evidence for C19/C20:** [standalone source](../research/slack_reachability/experiments.py), [machine output](../research/slack_reachability/results.json), local Z3 4.13.3.0 / Python 3.12.16, 26 expected SMT outcomes (18 UNSAT, 8 SAT), zero UNKNOWN. Six finite capacity vectors, 2,134 states (894 drainable), 1,613 completion edges, 4,543 candidate admissions, 2,739 exact target checks. Source SHA-256 e5158accec8badad763d5332bebc03244eefddbd22c3853e328d8cc8b617d542. No main regression or CI rerun. Next discriminating experiment: explicit non-atomic credit holding, multiple-credit claims, compare static order / global reduction / localized guard; quantify admissions, certificates and solver-time tradeoffs. Prior-art links and exact assumptions in the note.

## 2026-12-20 update — quantitative progress prior-art comparison (C01/C02/C03/C12/C14–C20)

**Origin:** [Phase XV](RESEARCH_RECORD.md#phase-xv--december-20-ist-targeted-prior-art-audit-for-bounded-progress); [full claim-by-claim literature survey](PROGRESS_LITERATURE_SURVEY.md). **Technical maturity:** unchanged; documentation-only, no new solver run or general theorem established. **Novelty triage:** narrow claims to exact quantitative certificate synthesis, composition and evidence, not the already-established tasks of arbitrary-N liveness, SMT ranking inference, predictable cache protocol generation or worst-case latency analysis.

- **C01/C14/C16:** compare the local noNew/discharge/nonempty and bounded-window hypotheses with McMillan's relational rankings and stable schedulers (CAV 2024), and with implicit rankings (TACAS 2025). Ordinary fairness is not a finite bound. Explicit symbolic cost/deadline bounds and automatic extraction are possible distinctions, not established priority.
- **C02:** compare actor-preserving projection, service-window costs and response identity with bounded stuttering/promptness cutoff work (VMCAI 2020), Performal (PLDI 2023), and the architecture-specific bound in Ditty (DATE 2023). Prove actual realizability and cross-line resource composition rather than assuming the independent local contracts compose. A pure projection is not a quantitative proof.
- **C03/C12/C15:** LVR (POPL 2024) already infers linear ranking coefficients from bounds and transition deltas using SMT. SYNTHIA already automatically constructs predictable snooping coherence controllers. Seek a specific stronger inference/composition result for directory resource effects/churn, not generic coefficient solving or tool generation.
- **C17–C20:** compare against real-time scheduling, response-time analysis and resource admission/latency literature. Ditty accounts for writeback/eviction/queue interference; compare cost metrics and assumptions. Existing isolated resource experiments remain conditional, not a fully integrated shared-resource proof.

**Next discriminating experiment:** select one comparable abstract directory path (e.g. Ditty-like) and one independent request-progress problem (e.g. Apple's public generic memory model or an arbiter). Implement baseline rank verification and candidate inference on the same transition/event-cost semantics, assess parametric bounds, annotations, solver effort and counterexample/UNKNOWN behavior. Include actual shared resources, exact small-instance bounds and mutant starvation cycles. Report unsupported scope, no unsupported "first" claim. Existing evidence and stable candidate IDs remain unchanged.

## 2026-12-20 follow-up — adversarial novelty triage

**Origin:** [Phase XVI](RESEARCH_RECORD.md#phase-xvi--december-20-ist-stronger-compositional-quantitative-progress-prior-art-audit); [expanded audit](COMPOSITIONAL_PROGRESS_NOVELTY_AUDIT.md), content commit `b9fb9a6ebaaef8001b3057dc0d01e4215157603a`. **Maturity:** prior checks unchanged; no new formal result or experiment; candidate theorem requirements, not an established contribution.

- C01/C14/C16: invisible-ranking and invisible-invariant bounded response work (VMCAI 2004/FORTE 2006) directly anticipates parametric round-bounded verification. CAV 2024 stable schedulers already prove qualitative persistence of helpfulness. A numeric O(N) rank and symbolic UNSAT checks do not establish originality. Test finite-service strengthening, rank/obligation extraction and monitor baseline on identical semantics.
- C02/C03/C12/C15: Coachman (FMCAD 2018/FMSD 2021) is particularly close: quantitative rely-guarantee, thread-specific and total bounds, automatic parameterized composition. Their bounded lock-free application does not itself imply every request completes; test whether request monitoring and their effect logic already suffice. Standard amortized analysis, budget equations, small-gain/acyclic closure and real-time service calculus are known background, not novelty. Seek transition-derived contracts for actual contended directory components, independently justified bounded service, noncircular closure and cost-preserving request refinement. TaDA Live and liveness-preserving refinement are additional direct methodological comparison points.
- C17–C20: place admission and slack experiments in the standard scheduling/network and obligation-bound literature; a safe admission invariant must be coupled to bounded per-target service. Test finite-prefix budget closure against initialized starvation and deadlock controls, exact finite-state delay and continued unrelated traffic.
- All IDs: Froleyks et al. CAV 2026 establishes independent SAT-based hardware liveness certificates. Specify certificate generation, model correspondence, trusted checker, symbolic parameters, request/clock units and any completeness fragment. Do not claim independent certificate verification from raw logs.

**Decision criteria:** the proposed CAV paper should deliver a proved common-resource local-to-global theorem, meaningful automatic extraction and independent checking, measured comparison versus existing close approaches, and independent benchmark portability (Apple Ivy reduced faithful queue path first; Ditty on matched assumptions). MSI/MESI/MOESI from one generator are controlled variants, not independent protocols. Do not claim priority; further citation chasing and replication required. If existing methods directly solve these benchmarks without the proposed extension, demote the contribution or rescope as a problem-specific case study. See audit for explicit failure modes, prefix-count equations and Apple artifact reproduction gates.
