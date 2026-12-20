# Compositional Certificates for Parameterized Bounded Progress in Cache Coherence Protocols

**Status:** WORK IN PROGRESS — research specification and literature synthesis, not a completed paper, submitted manuscript, novelty claim, or new verification result.

**Target:** possible next CAV submission (CAV 2027, tentative; the 2026 conference has already taken place). Research note dated 2026-12-20 IST. SAT/SMT first; the existing Lean foundation is supplementary. Keep the implementation unchanged while investigating the mathematical composition problem.

This paper-facing note consolidates the targeted [progress literature survey](PROGRESS_LITERATURE_SURVEY.md), the more stringent [adversarial novelty audit](COMPOSITIONAL_PROGRESS_NOVELTY_AUDIT.md), and the later survey comparing EPFL's composable coherence proofs, CXL, predictable coherence and general temporal verification. The adversarial audit's exclusions and go/no-go tests take precedence over any optimistic preliminary assessment. See the [candidate ledger](RESEARCH_CONTRIBUTIONS.md) and [chronological record](RESEARCH_RECORD.md).

## 1. Working abstract (prospective, not a report of completed results)

Parameterized cache-coherence controllers must preserve coherence while ensuring that every outstanding request progresses despite concurrent traffic. Verifying an isolated controller's liveness does not establish bounded response for a composed system with shared admission, buffering and arbitration resources. We investigate a certificate calculus that represents request-specific invariants, progress obligations, finite resource budgets, environment service requirements and the cost of refinement. The proposed method aims to derive a symbolic completion bound from locally discharged obligations and sound compatibility/closure rules, and to reuse certificates across coherent controller variants. The intended evaluation compares compositional checking against monitor-based bounded-response verification, existing quantitative rely-guarantee/resource-bound analysis, and analytical predictable-coherence results, including independent models and counterexamples. No claim of a completed general calculus or first solution is made.

## 2. Research question, and what is NOT new

Can a checker derive, rather than simply assume, conservative **per-request** bounds for all legal processor counts N, line counts L and modeled capacities Q from parameterized locally proved component contracts, with a justified cost metric and noncircular service closure? Can it reuse unaffected certificates when the protocol, arbiter, network or resource capacities change?

Parameterized coherence verification, compositional proof, qualitative response, ranking functions, SMT-based rank inference, finite SAT-checkable temporal certificates, round-counting bounded response, time-compositional real-time analysis and quantitative rely-guarantee all have substantial prior art. Combining familiar ingredients alone is not a paper contribution. The hypothesis to test is whether the proposed contract language and extraction/checking method yield a genuinely reusable local-to-global theorem or measurable advantage for shared-resource **request-identity-preserving** response. Demote/rescope if existing techniques already suffice on matched benchmarks.

### Required semantic distinctions

| Property | Meaning in a fixed transition/cost model |
|---|---|
| System-wide deadlock freedom | Some relevant progress transition remains possible (not merely unrelated new requests). |
| Eventual response | Each persistent issued request eventually receives its own matching completion, under stated fairness. |
| Bounded response | Each request completes within a finite symbolic bound valid for every admissible execution of each legal parameter instance. |
| Compositional bounded response | A proof methodology deriving the same guarantee from reusable local proofs plus justified compatibility, cost, and interference obligations. |

Ordinary weak/strong fairness does not give a uniform finite delay. Do not equate progress of some request with progress of a particular request; or useful service steps, modeled rounds, serialized actor ticks, and physical cycles.

## 3. Directed related-work survey

The following is a reading and comparison map, not an exhaustive novelty search. Original publications and preprints are linked. See the two earlier repository audits for deeper source-specific analysis and adjacent literature; reproduce the strongest competitors before asserting novelty.

### 3.1 Closest foundational and contemporary verification work

| Reference | Relevant result and required comparison |
|---|---|
| K. L. McMillan, [Circular Compositional Reasoning about Liveness](https://doi.org/10.1007/3-540-48153-2_30), CHARME 1999 | Sound compositional proof rules for circular liveness arguments. Noncircular discharge cannot be claimed as new in general. |
| K. L. McMillan, [Parameterized Verification of the FLASH Cache Coherence Protocol by Compositional Model Checking](https://mcmil.net/pubs/CHARME01.pdf), CHARME 2001 | Safety AND liveness for arbitrary N using compositional symbolic model checking. Directly rules out a first-parameterized-compositional-liveness claim. Compare assumptions, localized lemmas and explicit costs. |
| K. Baukus, Y. Lakhnech, K. Stahl, [Parameterized Verification of a Cache Coherence Protocol: Safety and Liveness](https://www.academia.edu/58876925/Parameterized_Verification_of_a_Cache_Coherence_Protocol_Safety_and_Liveness), VMCAI 2002 | German coherence: WS1S abstraction and ranking predicates plus fairness for eventual shared/exclusive grants. Contrast explicit bounded service and cost, rather than claiming ranking predicates on sharer/acknowledgement sets are new. |
| Chou, Mannava, Park, [A Simple Method for Parameterized Verification of Cache Coherence Protocols](https://www.cs.utexas.edu/~hunt/FMCAD/2004/accepted/3.html), FMCAD 2004 | Parameterized safety by abstraction plus compositional reasoning; German and FLASH. |
| Fang, McMillan, Pnueli, Zuck, [Liveness by Invisible Invariants](https://opendl.ifip-tc6.org/db/conf/forte/forte2006/FangMPZ06.pdf), FORTE 2006 | Especially close: uniform bounded response in process rounds, including bounds linear in N, via monitored safety and a small-model result. Compare matched round semantics, monitor baseline, inference effort; a rank ceiling linear in N is not itself novel. |
| O'Leary, Talupur, Tuttle, [Protocol Verification Using Flows: An Industrial Experience](https://www.markrtuttle.com/data/papers/oleary-talupur-tuttle-fmcad09.pdf), FMCAD 2009 | Flow-derived invariants and industrial parameterized safety; compare automatic structural extraction. |
| Bingham et al., [Parameterized Verification of Deadlock Freedom in Symmetric Cache Coherence Protocols](https://www.cs.utexas.edu/~hunt/FMCAD/FMCAD11/papers/11.pdf), FMCAD 2011; Sethi, Talupur, Malik, [Using Flow Specifications of Parameterized Cache Coherence Protocols for Verifying Deadlock Freedom](https://arxiv.org/abs/1407.7468), 2014 | Distinguish system-wide/quiescent deadlock from individual bounded completion. Use flow/enabledness invariants as a baseline. |
| [Neo: Verifiable Hierarchical Protocols with Network Invariants on Parametric Systems](https://people.ee.duke.edu/~sorin/papers/fmcad16_neo.pdf), FMCAD 2016; [Architecting Hierarchical Coherence Protocols for Push-button Parametric Verification](https://people.ee.duke.edu/~sorin/papers/micro17_neo.pdf), MICRO 2017 | Reusable safety components connected in arbitrary tree hierarchies. Parameterized structural composition is already known. |
| Choi et al., [Kami](https://adam.chlipala.net/papers/KamiICFP17/KamiICFP17.pdf), ICFP 2017; Choi, Chlipala, Arvind, [Hemiola](https://adam.chlipala.net/papers/HemiolaCAV22/HemiolaCAV22.pdf), CAV 2022 | Modular parameterized hardware verification and structural serializability for hierarchical MSI/MESI. Progress is not obtained merely by safety/refinement or serializing completed transactions. |
| Verbeek, Yaghini, Eghbal, Bagherzadeh, [A Compositional Approach for Verifying Protocols Running on On-Chip Networks](https://doi.org/10.1109/TC.2017.2786723), IEEE TC 2018 | Protocol/network composition and cross-layer deadlock: verify against the actual interaction; local deadlock freedom is not compositional by default. |
| Pani, Weissenbacher, Zuleger, [Rely-guarantee bound analysis of parameterized concurrent shared-memory programs](https://doi.org/10.1007/s10703-021-00370-8), FMCAD 2018 / FMSD 2021 (Coachman) | Direct competitor: thread-modular parameterized effect budgets and quantitative relies/guarantees. Assess request-bounded prefix accounting and thread-specific effects; do not assert generic compositional resource-bound novelty. |
| K. L. McMillan, [Toward Liveness Proofs at Scale](https://doi.org/10.1007/978-3-031-65627-9_13), CAV 2024 | Relational rankings, SMT/EPR reasoning and a generic industrial Apple memory subsystem with unbounded cores/controllers. Deliberately avoids demanding modular decomposition. Compare qualitative source model and a separately justified bounded-service variant; test reuse and cost. [Artifact](https://zenodo.org/records/10946709). |
| Camaioni, Herklotz, Yu, Bourgeat, [Towards Composable Proofs of Cache Coherence Protocols](https://vca.epfl.ch/papers/cpp26_tcp.pdf), CPP 2026 | EPFL decomposes MSI into MI + SI, combines local invariants, and formally extends correctness to multiple lines in Lean 4. Section 6 explicitly excludes liveness from the formal proofs and evaluates it through randomized Bluespec tests. Relevant opportunity: composition of progress, not another safety-only decomposition. [Artifact](https://doi.org/10.5281/zenodo.17805558). |
| Froleyks et al., [Liveness Proofs for Hardware Model Checking](https://doi.org/10.1007/978-3-032-32537-2_1), CAV 2026 | Independently SAT-checkable propositional liveness certificates. Certificate checking itself is known; compare against symbolic parameter domains, identity, cost and local reuse. |

### 3.2 SMT/temporal proof methods

- Yao, Tao, Gu, Nieh, [Mostly Automated Verification of Liveness Properties for Distributed Protocols with Ranking Functions](https://popl24.sigplan.org/details/POPL-2024-popl-research-papers/37/Mostly-Automated-Verification-of-Liveness-Properties-for-Distributed-Protocols-with-R), POPL 2024 (LVR): rank synthesis and invariant/deadlock checks.
- Hong and Lin, [Regular Abstractions for Array Systems](https://popl24.sigplan.org/details/POPL-2024-popl-research-papers/24/Regular-Abstractions-for-Array-Systems), POPL 2024: safety/liveness in parameterized arrays.
- Lotan and Shoham, [Implicit Rankings for Verifying Liveness Properties in First-Order Logic](https://arxiv.org/abs/2412.13996), TACAS 2025: quantifier-based rank constructors approximate set cardinalities and unbounded sums; compare against explicit bounded counting and symbolic index abstraction.
- Lotan, Elad, Padon, Shoham, [Verifying First-Order Temporal Properties of Infinite-State Systems via Timers and Rankings](https://arxiv.org/abs/2601.13325), TACAS 2026: general temporal proof using timers/rankings.
- Bargmann and Wehrheim, [Towards Proving Liveness on Weak Memory](https://arxiv.org/abs/2602.19609), FM 2026: memory fairness and rankings for concurrent programs, including ticket-lock starvation freedom. Not a proof of our coherence backend or its quantitative response.
- [Vigil: Scalable Deductive Liveness Verification for RTL](https://arxiv.org/abs/2612.16181), December 2026 preprint: activated bit-vector ranks and single-step SMT temporal certificates over elaborated RTL. Treat as recent preprint, not peer-reviewed or evidence of a uniform arbitrary-parameter response theorem.
- [Efficient Multi-modal Verification of Distributed Protocols](https://arxiv.org/abs/2612.22330), December 2026 preprint: temporal proof mode in Veil; SMT with interactive fallback. Track as adjacent tooling, not as a mandate to replace the project's SMT-first workflow.

### 3.3 Quantitative predictable cache coherence (essential comparator, not merely related architecture)

- Hassan, Kaushik, Patel, [Predictable Cache Coherence for Multi-Core Real-Time Systems](https://caesr.uwaterloo.ca/assets/pdfs/hassan_17_pmsi.pdf), 2017: arbitration and coherence interference yield worst-case memory latency formulas (PMSI).
- [HourGlass](https://arxiv.org/abs/1706.07568), 2017: predictable time-based coherence for critical-core memory requests.
- Kaushik and Patel, [SYNTHIA](https://caesr.uwaterloo.ca/assets/pdfs/kaushik_21_synthia_date.pdf), DATE 2021: automated predictable-protocol generation.
- Hassan, [DISCO: Time-Compositional Cache Coherence for Multi-Core Real-Time Embedded Systems](https://www.ece.mcmaster.ca/faculty/hassan/assets/publications/disco_TC_2022.pdf), IEEE TC 2023: separates interference due to coherence from arbitration, supporting predictable arbiters. Direct overlap with composition of latency budgets; compare translation from the actual transition relation, restrictions, cost metrics, and scope of reusable checking, rather than asserting separation of arbitration/cost is novel.
- Wu et al., Ditty (DATE 2023): directory-based predictable coherence; use the verified paper link and detailed latency comparison in [the original survey](PROGRESS_LITERATURE_SURVEY.md), not unmatched physical-cycle versus round comparisons.

### 3.4 Contemporary architecture benchmarks

- Tan, Donaldson, Wickerson, [Formalising CXL Cache Coherence](https://johnwickerson.github.io/papers/cxl_cache_ASPLOS25.pdf), ASPLOS 2025: mechanized SWMR coherence property of a model with two devices and one location. Section 8 explicitly excludes deadlock and liveness. This identifies motivation for a progress method, not evidence that no other CXL progress work exists.
- [SYNAPSE: Decoupling Protocol, Topology, and Policy for Automated Synthesis of Coherence Controllers](https://anatolelefort.net/papers/synapse-micro26.pdf), MICRO 2026: controller synthesis across topology/protocol/policy. Section VI-D validates deadlock using finite Murphi models; complex instances restrict each model to a single fully represented cluster and at most three cores. Litmus-test validation is not an arbitrary-N, full-memory-model proof. Compare their validation objective, not all their architectural features.
- [ProtoGen](https://doi.org/10.1109/ISCA.2018.00030), ISCA 2018: automatic non-atomic directory transactions with safety/deadlock model checking. A promising source of independently generated controllers; avoid claiming our three variants are independent implementations.

## 4. Existing evidence: anchor the paper in exact scope

[PARAMETERIZED_PROGRESS.md](PARAMETERIZED_PROGRESS.md) and [PARAMETERIZED_MULTILINE.md](PARAMETERIZED_MULTILINE.md) record:

- Symbolic positive N and L; no enumeration-based cutoff. Z3 4.13.3.0 expected outcomes: 474 total (472 UNSAT and two SAT initialization witnesses) in five layers, plus separate generic round lemmas. Independent CI reproduction: [49640618421](https://github.com/wachub/cache-coherence-proof-reuse/actions/runs/49640618421), tested commit 28612b7934fa59e33fec6dabaf31482349ff25c9. Historical evidence only; not a fresh execution in this note.
- Rank ceiling 8N+7; pending coherence grant within 8N+9 modeled round lengths; issued architectural command within 8N+13 modeled round lengths. One busy command/core, dedicated per-line directory and per-line/core logical receiver lanes, bounded actor clock, bulk acknowledgements in a directory tick. The bound excludes pre-issue waiting.
- A global round contains N+L+NL actors. The serialized actor-tick bound is (8N+13)(N+L+NL), so the line independence of the round count is NOT independence of serialized work, elapsed physical time or shared-link contention.
- Actor-preserving projection, off-line framing, source-schema argument and round proof are not a machine-checked refinement of the entire Python backend/ISA/payload/RTL. The later integrated and separate CHI-TBE/virtual-memory tracks have their own exact documented scopes. Do not assume their proofs compose.
- [C01/C02/C03](RESEARCH_CONTRIBUTIONS.md), [C14–C20](RESEARCH_CONTRIBUTIONS.md), [QUANTITATIVE proof foundation](MATHEMATICAL_RIGOUR.md) and isolated research/credit_admission, research/slack_reachability experiments provide candidate techniques, conditional results and negative controls. No fresh main proof, simulation, or CI evidence is claimed.

## 5. Proposed calculus and mathematical proof obligations (WIP)

For every admissible parameter valuation theta = (N,L,Q,...) define the closed finite-instance transition semantics and explicit event/cost metric. For each persistent request identity q (e.g., core, line, operation and nonreused transaction generation), distinguish issue/admission/grant/completion/legitimate cancellation. The target property is completion of that same q by a symbolic budget T(theta), in every admissible run. Dead-end pending states must be rejected; cancellation counts only when expressly allowed and specified separately.

A candidate component certificate is C_i = (I_i,A_i,G_i,rho_i,B_i), enriched with typed local transition alphabet, shared interface roles, request-identity mapping, nonnegative costs, parameter domains and source correspondence. I_i is an inductive invariant; A_i/G_i are resource/service relies and guarantees; rho_i is a bounded natural-number potential for the designated pending identity; B_i is its symbolic ceiling over legal initial/pending configurations.

**Elementary conditional lemma (not a new composition theorem).** Let Phi_q = sum_i w_i rho_{i,q} for positive integer weights. Suppose that at issue Phi_q <= B(theta); Phi_q stays nonnegative and does not increase on pending-to-pending steps; and for every block of K(theta) modeled rounds after issue in which the request remains pending throughout, some step strictly decreases Phi_q. If admissible executions continue while pending, these premises guarantee matching completion within at most K(theta)(B(theta)+1) rounds (allow explicit endpoint and partial-round conventions). Indeed B+1 successive complete pending blocks would force at least B+1 strict natural-number decreases from an initial bound B. This is elementary ranking reasoning; the research is deriving the block progress premise, the initial bound and identity/cost correspondence locally, avoiding a global liveness assumption.

### Local-to-global proof obligations to develop and check

1. **Initialization and compatibility:** each I_i initialized; shared state representations and relies agree. Preserve them for every allowed transition and parameter valuation.
2. **Frame/interference:** every actual event affects only declared owners/participants. For involved participants check weighted total nonincrease or amortized debt transfer including any new obligations. For nonparticipants check frames. Do not erase an actual needed actor or adversarial stutter.
3. **Identity/completion:** projection preserves a unique request, its admission/issue point and matching grant/response/completion. Preserve across retry, forwarding and eviction. Require all allowed concrete executions to simulate, not just existence of a favorable successor.
4. **Service:** bound waiting of a persistent eligible request using independently justified finite admission, arbiter, buffering and credit assumptions. If eligibility can be withdrawn, separately bound disable/re-enable and prove reservation or a dependency discharge.
5. **Closure:** shared-service relies must follow from actual guarantees; no circular assumptions with no witness of progress. Seek an acyclic dependency ranking or quantified resource-debt/fixed-point rule with explicit feasibility guards. Determine whether existing rely-guarantee or obligation layering already proves the same result.
6. **Costs:** distinguish logical rounds, useful service events, serialized ticks, and hardware cycles; bound concrete stutter per abstract progress event, and charge pre-admission and partial-round overhead. Check a proposed affine/polynomial bound over unbounded symbolic parameters rather than only small instances.
7. **Checker/automation:** emit machine-readable certificates with model/source hashes, local obligations and all assumptions, solver settings, SAT witnesses, UNSAT results, and independently checkable lifting conditions. UNKNOWN/timeouts fail the gate; a log alone is not a proof artifact for arbitrary source semantics. Compare candidate inference to established methods.

SMT obligation schema: prove each implication by asking whether its antecedent and the negation of its conclusion are satisfiable. Verify bounded indices and nonvacuity with legal initialized witnesses. Extracting a convenient rank manually is not enough to claim automated certificate generation.

### Mandatory negative controls and limitations

- Two separately live components wait on resources held by the other: local liveness does not imply global liveness absent closed service assumptions.
- Safe admission / reachable slack does not ensure a chosen request progresses if competitors remove eligibility repeatedly. Use the existing initialized C18–C20 resource controls.
- A continuously pending request can see arbitrarily long finite wait under qualitative fairness; reject purported uniform bounds.
- If L requests occupy a single FIFO, a one-completion-per-round server requires at least L rounds to finish the last request. An L-independent bound must account for outstanding/admitted population and parallelism. Derive a condition, not a universal assertion.
- A response belonging to another identity, unbounded retry or erased stutter must not count as completion; add mutants for changed ticket/epoch, incorrect actor, lost credit and queue bypass.

## 6. Planned evaluation and discriminating experiments

| Stage | Deliverable / acceptance criterion |
|---|---|
| 0 | Reproduce exact existing N,L checks at recorded source blobs, and separate current CI status; inventory the assumptions in the modeled clock, initialization and transition families. |
| 1 | Isolated resource experiment with two or more lines, finite shared credits/buffers, continued arrivals and explicit arbitration. Exhaust small configurations to measure exact worst-case target delay, produce initialized mutants, then lift local obligations symbolically. No main protocol modification. |
| 2 | Prove a reusable shared-resource composition rule with finite service/cost closure; demonstrate why simple summing of local ranks or isolated per-line bounds fails. Compare to an equivalent bounded-response monitor and Coachman-style quantitative rely-guarantee; if they suffice without extension, record that. |
| 3 | Check candidate certificate reuse across MSI/MESI/MOESI variants and arbiter/resource changes. Quantify reused/fresh obligations, independent checking times, solver UNKNOWN, source/assumption deltas and bound quality. Three generator variants are controlled variants, not three independent protocols. |
| 4 | Port to an independent source-faithful benchmark, first reduced Apple generic memory reordering queue (qualitative original vs separately justified bounded variant); then a comparable predictable directory protocol such as Ditty or a distinct generated controller. |
| 5 | Evaluate monolithic vs compositional proof effort/runtime on matched semantics and bounds. Include initialized counterexamples, fairness assumptions, finite-instance oracle and proof-checker overhead. |

Suggested paper sections: problem and cost model; related work and invalid composition examples; certificate language and checker; sound local-to-global bounded-response theorem; parameterized extraction/refinement; evaluation; scope and limitations. Do not write results in the past tense until supported.

## 7. Go/no-go gates for paper submission

- [ ] Reproduce source-specific results and distinguish mathematical lifting from solver results.
- [ ] State and prove the local-to-global theorem with noncircular bounded service, cost, persistent identity and parameter conditions.
- [ ] Demonstrate genuine extraction/reuse rather than simply rechecking a monolithic global invariant under a local label.
- [ ] Directly compare FORTE 2006 bounded rounds, Coachman quantitative rely-guarantee, McMillan CAV 2024 relational ranks, CAV 2026 hardware proof certificates, DISCO/Ditty timing analysis and EPFL CPP 2026 safety decomposition.
- [ ] Show an independent benchmark and negative controls, provide reproducibility artifacts and disclose incompleteness/assumptions.
- [ ] Confirm submission year and deadline from the official CFP; do not imply a submission has occurred.

**Current research decision:** proceed with isolated theorem/proof-certificate investigation; retain the title provisionally. Novelty remains open and requires discriminating comparisons. No new proof result or implementation change is represented by this WIP.


## 2026-12-20 follow-up — C21 conditional mathematical composition

See [target-sliced deadline and credit certificates](../research/target_sliced_progress/RESEARCH_NOTE.md) for precise definitions, proofs, initialized counterexample and standalone experiments. This follow-up supersedes the preceding note's statement that no new mathematical result is yet recorded, **only for the abstract conditional certificate**. It is not a new proof of the actual cache model.

Candidate theorem: charge every exception to local countdown (including migrating/newly useful actors) to actual target-prefix event counts x; prove credit balances z=b+Ax−x≥0 inductively, and find λ≥g+Aᵀλ. Then D+λᵀz decreases at least once per continuing tick and the bound is floor(D_initial+λᵀb). Target slicing permits noncontractive SCCs outside the ancestors of charged events; exactness is only for the real count abstraction. Independent research-only run: 14 expected UNSAT, 8 expected SAT, zero UNKNOWN; 250/250 exact toy checks and initialized lossless-cycle mutant. See [C21](RESEARCH_CONTRIBUTIONS.md#c21--target-sliced-deadlinecredit-composition-2026-12-20-ist). Main outstanding work: actual clock/coverage, request identity and source-derived local service and budget contracts, symbolic extraction, close prior-art comparisons and independent benchmark. Mathematical building blocks are established-style; paper novelty remains open.


## 2026-12-20 follow-up — C22 source extraction and certificate repair

[Executable prototype, mathematical proof, experimental evidence](../research/source_progress_extraction/RESEARCH_NOTE.md). Source-derived N=4 candidate phase graph with fully symbolic-N verifier recovers historical 8Q+h; two credit rows, normalized dual (8,1), actual shared clock refresh charge M=N+L+NL. Fresh original line/bridge/multiline gates (265 expected final outcomes, two initial UNKNOWN retried), two initialized version-token witnesses (MESI/MOESI) and state-dependent grant bound D_initial+M(8Q_initial+h_initial). Worst-case comparable to prior hand rank, not a new hardware latency guarantee. **Policy-change result:** isolated single-ack change invalidates original certificate; symbolic resource-mask search rejects iv and ak alone and discovers iv OR ak; repairs the budget with normalized dual (H+N+1,1,1), rechecks 48 obligations and original policy. This is a control-level variant, not a modified source refinement. Certificate-only replay and tamper rejection provided. Internal rank-baseline timing shows no speedup. Remaining CAV gates: independently sourced benchmark, source-faithful changed-policy refinement/actual shared resource arbitration, reduced human features and comparison to closest existing quantitative methods. Do not claim novelty or generalization to full integrated processor. See [C22](RESEARCH_CONTRIBUTIONS.md#c22--source-derived-certificate-synthesis-and-policy-repair-2026-12-20-ist).


## 2026-12-20 follow-up — C23 mathematical resource composition

[Phase-selective service composition theorem and source specialization](../research/phase_service_composition/RESEARCH_NOTE.md). Make theorem central, not extractor: local flat residence from actor-specific service windows w_p, weighted phase graph plus charged reset budgets and target-sliced λ dual yields floor(C(p_initial)+λᵀb); independently discharged hierarchical persistent-child RR multiplies local invocation gaps. Actual isolated version-token shared-role wrapper W_D=3L,W_N=3LN,W_C=3N; source-checked Q-reset graph and active-terminal cut give N(5W_D+2W_N+W_C)+(3W_D+2W_N), compared with (8N+5)W_max under identical schedule/cut, e.g. 426 vs 888 abstract ticks for N=4,L=2. Final 199 expected checks, finite clock recurrence tests and initialized source lasso when receiver child's pointer frozen. Source bridge gate evidence reused only at exact C22 hashes; original source/controller/scheduler unchanged. No physical cycles, externally validated superiority or publication novelty claim. Remaining key gap: actual credit/backpressure eligibility-debt composition and independent benchmark; compare close related work under matched assumptions. See [C23](RESEARCH_CONTRIBUTIONS.md#c23--phase-selective-composition-with-hierarchical-service-2026-12-20-ist).


## 2026-12-20 follow-up — C24 external benchmark

[External-source experiment, theorem, reproduction and measured evidence](../research/german_benchmark/RESEARCH_NOTE.md). Parsed all 12 guarded rules from pinned German control-only Murphi blob ef760c46592324d5d31e7095159c24fcf4c4ac9a, sharing restricted guard/assignment AST between execution and SMT. Hand-supplied local per-cache two-counter work certificate; isolated D/R/C scheduler with bounded RR service, not original unconstrained semantics. 64 symbolic counterexample obligations UNSAT (Z3 4.13.3.0, 0.942s); derived matching grant-send bound for all N>=1, B=(N+1)[3(2N+1)+6N²]+3N. Exact initialized finite oracle: N=2/3/4 maxima 43/82/133 vs B 123/309/627, 1,946/31,116/469,464 reachable states, 0.086/0.886/18.527s. N=5 state cap (800,001 discovered), B=1113 still covered. Stronger matched uniform-active bound at N=4=1032, 39.2% reduction; not superiority to published tools. Frozen receiver pointer yields reachable pending cycle. No main controller edits or integrated CI rerun; source correspondence of restricted adapter and proof temporal lifting trusted, manual templates; exact exploration vs sufficient certificate is not like-for-like precision. See C24 note for limitations and next experiments.

[Detailed reproduction and limitations](../research/german_benchmark/RESEARCH_NOTE.md). This is the first external-source evidence, not yet a publication-grade suite or independent quantitative verification-tool comparison.


## 2026-12-20 follow-up — C25 operational consolidation

C25 consolidates C22/C23/C24 into [agent-facing bounded-progress design gate](../research/agent_progress/README.md) (`design.py`, `report.json` schema coherence-design-gate/v1). Rebuild every obligation from proposed source transitions; reuse only byte-identical SMT contexts with conclusive UNSAT in the same process/version, then force a full replay of a selected proposal. Inputs specify N/L, deadline (at selected N), and external one-outstanding-invalidation objective. In-memory external German SendInv guard proposal (serial vs original parallel vs disabled) preserves other rules/scheduler. At N=3: exact maxima 82/100/pending cycle, observed peak logical invalidations 3/1/0, 31,116/20,013/5,076 reachable states; serial satisfies cap and B=309<=400; 63/77 exact-goal reuse, 14 fresh, all 77 UNSAT on replay. Parallel violates cap, disabled fails active-enabledness with reachable nonresponse cycle. Project mode rechecks C22 105 and C23 196 gates (298 UNSAT +3 expected SAT), uses pinned 265 source premises without rerun; at N=3,L=2 common-round 362 and isolated shared-role 279 ticks are distinct schedules. Fresh-process replay 77 UNSAT; tampered AST digest rejected, deadline 308 rejected, 1ms 40 UNKNOWN/37 UNSAT yields inconclusive. Unit tests pass. No main controller or original proof edits. Existing local invariant/weights and candidate vocabulary supplied; no general synthesis, physical buffer/timing, independent proof-object replay, integrated CI, or published-tool novelty claim.
The CAV deliverable should center on the source-to-certificate, compositional bound, proof-impact and proposal/replay workflow with matched external evaluation, rather than adding processor features. Restrict research claims to demonstrated workflows and explicitly separate logical resource occupancy from physical implementation. [C25 artifact](../research/agent_progress/README.md).
