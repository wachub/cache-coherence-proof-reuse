# Literature survey: parameterized progress and bounded response for cache coherence

**Date:** 2026-12-20 (IST); latest update 2026-12-31 (IST)  
**Purpose:** targeted prior-art audit for a possible CAV 2027 submission.  
**Scope:** qualitative and quantitative progress for distributed coherence controllers, SMT-based verification and synthesis, resource interference, and quantitative composition. This is a working research note, not an exhaustive systematic review or a claim of priority. No new protocol implementation, SMT query or experiment was executed for this note. The repository descriptions below are based on existing documentation and recorded evidence, not a fresh independent source/proof audit.

See the [chronological record](RESEARCH_RECORD.md), [candidate ledger](RESEARCH_CONTRIBUTIONS.md), [verification techniques](VERIFICATION_TECHNIQUES.md), and [mathematical proof foundation](MATHEMATICAL_RIGOUR.md). SAT/SMT remains the primary method.

**Current proof status and 2026 competitors:** see [§10](#10-post-hemiola-compositional-verification-and-the-frozen-c26c28-result-31-december-2026) for the C26–C28 bounded-progress result and the CPP/PLDI 2026 comparison. Sections 1–9 retain their historical assessment dates; §10 is the current comparison.

## 1. Conclusion and novelty boundary

Two mature communities overlap our project:

- Formal methods: parameterized liveness, relational and implicit rankings, automated template synthesis, fairness and quantitative temporal logic.
- Real-time architecture: predictable coherence, resource-aware request-latency bounds and controller generation from protocol specifications.

Neither arbitrary-N liveness, deterministic request-latency bounds, configurable protocol synthesis, nor linear ranking-function synthesis using SMT is new in isolation. A more defensible candidate is **automatically constructing and checking quantitative progress certificates that compose across concrete protocol components, arbitration and shared resources with explicit cost semantics**. Whether this is novel and practical is open. No universal claim about the absence of competing work is intended.

## 2. Claim-by-claim comparison

| Work | Venue/year | Main result relevant here | Quantitative progress and size | Comparison target |
|---|---|---|---|---|
| McMillan, Toward Liveness Proofs at Scale | CAV 2024 | Relational-ranking proof rule and industrial memory-system case study | Eventual response under justice; parameterized core/controller model | C01/C02/C14/C16: stable scheduler, relational ranking, scalable verification and automation |
| Wu et al., Ditty | DATE 2023 | Predictable directory-based coherence | Explicit worst-case request latency as function of N and architectural service costs | C02/C03/C18–C20: directory/interconnect/resource latency under matched assumptions |
| Yao et al., LVR | POPL 2024 | Mostly automated SMT-based ranking inference | Symbolic bounds on variables and transition deltas; liveness proofs | C01/C03/C12/C14/C15: compare template inference, user effort and quantitative interpretation |
| Kaushik & Patel, SYNTHIA | DATE 2021; TCAD 2022 | Automated predictable, high-performance snooping protocol generation | Worst-case predictability in real-time bus-based mechanisms; MSI/MESI/MOESI | C03/C12: generation vs proof; bus vs directory |
| Zhang et al., Performal | PLDI 2023 | Symbolic latency verification for distributed applications | Bound on latency if a response occurs, independent liveness proof required | C02/C06/C18: quantitative stage and environment contracts |
| Jacobs et al., Promptness and Bounded Fairness | VMCAI 2020 | Cutoffs for Prompt-LTL under bounded fairness | Parameterized quantitative specifications; guarded and token-passing classes | C01/C02/C14/C17: bounded stuttering, cutoffs and scheduling assumptions |
| Lotan & Shoham, Implicit Rankings | TACAS 2025 | First-order construction of implicit rankings for liveness | SMT reasoning about reductions of well-founded rankings, including set counts | C01/C03/C16: compare quantified ranking predicates and solver tractability |
| McMillan, FLASH verification | CHARME 2001 | Symbolic compositional checking of coherence and liveness | Arbitrary processor count; numerical response bound not established in reviewed paper | Parameterized coherence/liveness is longstanding prior art |
| Synapse | MICRO 2026 | Modular cache controller synthesis with separate protocol, topology and policy | Reported deadlock validation on finite Murphi models; not arbitrary-N bounded response | C02/C12: distinguish proof guarantees from breadth of implementation |

Qualify all negative comparisons: the result may not be present in the cited paper; that is not a proof that the authors or subsequent literature never addressed it.

## 3. Principal competing work

### 3.1 Kenneth L. McMillan — Toward Liveness Proofs at Scale (CAV 2024)

- [Paper](https://link.springer.com/chapter/10.1007/978-3-031-65627-9_13)
- [Artifact](https://zenodo.org/records/10946709)
- [Apple Generic Memory Model and proofs](https://github.com/kenmcmil/ivy/tree/master/doc/examples/apple)

The relational-ranking method encodes decreases and conservation using predicates over elements, reducing the resulting reasoning to first-order obligations rather than relying on arithmetic cardinalities or unrestricted quantifier/arithmetic combinations. The case study models a memory subsystem with unbounded numbers of cores and controllers, queues and reordered requests. Its end-to-end liveness proof uses 14 justice assumptions and a lexicographic relational ranking.

Stable schedulers designate a helpful justice condition and ensure its designation persists until it can reduce the rank. This is directly relevant to our Need stability/discharge condition and to the C16 moving-obligation counterexample. The proof establishes eventual response with the stated justice assumptions, rather than presenting a numerical worst-case delay for the memory-system case study. Automated synthesis of relational rankings, including template-based CEGIS, is identified as future work in the paper.

**Novelty test:** make the rank/Need versus relational-ranking correspondence precise. Show which proof obligations follow by specialization and whether we provide an additional quantitative bounded-coverage, cost-preserving composition or automated extraction result. Try the public Apple model (or a faithful reduced subproblem) as an independent benchmark. A manually selected bounded integer rank plus a fairness assumption is insufficient novelty.

### 3.2 Zhuanhao Wu, Marat Bekmyrza, Nachiket Kapre, Hiren Patel — Ditty: Directory-based Cache Coherence for Multicore Safety-critical Systems (DATE 2023)

- [Paper](https://caesr.uwaterloo.ca/assets/pdfs/wu_23_ditty_date.pdf)
- [DOI](https://doi.org/10.23919/DATE56975.2023.10136986)

A predictable directory-based system is the closest architectural counterexample to any claim that bounded request latency in directory coherence is new. The analysis accounts for demand and write-back queues, dirty evictions, sharing and invalidation, forwarding, interconnect and memory latency. Theorem V.4 gives, in its original units/assumptions:

$$
\begin{aligned}
WCL &= 2(L_{L2}+L_{\rm data}) + WCL_{\rm inter}+WCL_{\rm Dir},\\
WCL_{\rm inter} &= (2N-1)L_{\rm Dir}+(N-1)WCL_{\rm Dir}.
\end{aligned}
$$

Here N counts cores, L_Dir and L_L2 are architectural service costs, L_data is a data-transfer bound, and WCL_Dir includes the relevant directory transaction cost. See the paper for the full definitions and worst-case assumptions (including a predictable interconnect, finite request buffering and one outstanding demand per core). Do not compare this directly against abstract round counts. A possible distinction would be extracting and checking such parametric bounds from transition rules with reusable component contracts instead of redoing an architecture-specific case analysis by hand.

**Novelty test:** model a tightly scoped Ditty-like request path under matching queue/arbitration/service assumptions and see whether the method recovers a sound parametric bound. Count assumptions, manual annotations and proof cost. Preserve finite-slot admission and eviction effects, not only the per-line controller.

### 3.3 Jianan Yao, Runzhou Tao, Ronghui Gu, Jason Nieh — Mostly Automated Verification of Liveness Properties for Distributed Protocols with Ranking Functions (POPL 2024)

- [Paper](https://www.cs.columbia.edu/~rgu/publications/popl24-yao.pdf)
- [DOI](https://doi.org/10.1145/3632877)

LVR chooses integer variables, including counts derived from relations, infers conservative lower and upper bounds, analyzes abstract per-transition deltas, and solves constraints for ranking-function coefficients. It uses SMT and invariant verification, with user input when inferred bounds or templates are inadequate. Its treatment of fairness uses scheduling assumptions, including abstract scheduling-delay bounds in examples.

**Novelty test:** distinguish checking a hand-designed rank from synthesizing one; compare LVR's integer variable/count/delta templates directly with C03 production-grammar weights, C14 debt potentials and C15 churn credit. Measure inferred rank/Need predicates, symbolic domain-size ceilings, cost bounds, proof-checking automation and annotation effort. Neither calling Z3 nor solving coefficient inequalities is itself new.

### 3.4 Anirudh M. Kaushik, Hiren Patel — SYNTHIA (DATE 2021; extended TCAD 2022)

- [DATE paper](https://past.date-conference.com/proceedings-archive/2021/pdf/1080.pdf)
- [DOI](https://doi.org/10.23919/DATE51398.2021.9474238)
- [Code](https://github.com/caesr-waterloo/Synthia)
- [Project overview and extended paper](https://caesr.uwaterloo.ca/projects/predictable-cache-coherence/)

SYNTHIA generates predictable and performant snooping bus-based coherence controllers from simpler stable-state specifications. Its refinement adds transient states and transitions for shared-bus access and competing requests. MSI, MESI and MOESI are evaluated. Predictability (worst-case latency) is part of its design goal, not just a deadlock check. This line also includes Hassan, Kaushik and Patel's [Predictable Cache Coherence for Multi-core Real-Time Systems (RTAS 2017)](https://www.ece.mcmaster.ca/faculty/hassan/assets/publications/hassan_17_pmsi.pdf), which derives worst-case latency for PMSI and reports quadratic coherence interference scaling.

**Novelty test:** distinguish the protocol-generation step from a reusable proof of bounded response that applies to directory-based systems, multiple independent request classes and shared resources. Avoid claims of first predictable coherence synthesis; compare the actual model and the guarantee.

### 3.5 Tony Nuda Zhang, Upamanyu Sharma, Manos Kapritsos — Performal: Formal Verification of Latency Properties for Distributed Systems (PLDI 2023)

- [Paper](https://web.eecs.umich.edu/~manosk/assets/papers/performal-pldi23.pdf)
- [DOI](https://doi.org/10.1145/3591235)
- [Artifact](https://zenodo.org/records/7812387)

The methodology verifies symbolic timestamped latency bounds on distributed implementations (distributed lock, ZooKeeper, MultiPaxos). It explicitly distinguishes a safety bound conditional on a response being produced from liveness requiring the response ever to occur. Symbolic environment costs are separated from protocol invariants. Automatic derivation of latency invariants is discussed as future work.

**Novelty test:** compare its per-phase symbolic latency invariants with C02's actor-preserving projections and response-event mapping. A combined guarantee of matching completion plus bounded cost requires both proof obligations; a conditional bound alone is easier and is not the goal.

### 3.6 Swen Jacobs, Mouhammad Sakr, Martin Zimmermann — Promptness and Bounded Fairness in Concurrent and Parameterized Systems (VMCAI 2020)

- [Paper](https://arxiv.org/abs/1911.03122)

Prompt-LTL extends LTL with an eventuality subject to a parametric bound. The paper extends cutoff methods to guarded and token-passing systems by relating bounded fairness and bounded stutter equivalence. Ordinary stutter equivalence alone does not preserve quantitative promptness. System class, local/global fairness interpretation and quantifier order over parameters/bounds matter.

**Novelty test:** show whether our actor projections are instances of bounded stuttering, or yield a distinct explicit cost-transformation theorem for shared resources. Prove any proposed cutoff for an exact protocol class, not for unrestricted distributed controllers. A cutoff for satisfaction of a promptness specification is distinct from closed-form inference of a bound in N and L.

### 3.7 Raz Lotan, Sharon Shoham — Implicit Rankings for Verifying Liveness Properties in First-Order Logic (TACAS 2025)

- [Paper](https://arxiv.org/abs/2412.13996)

Implicit rankings use first-order formulas describing conservation and reduction of an underlying ranking without explicitly computing it. Constructors allow quantified reasoning analogous to cardinalities and unbounded sums; examples include self-stabilizing distributed protocols. This competes with any claim that our quantified array/clause representation alone is a new SMT liveness technique.

**Novelty test:** compare decidable/solver-friendly syntactic classes, overhead of integer cardinalities, completeness limits, and ability to certify finite quantitative ceilings and cost transfer.

### 3.8 Kenneth L. McMillan — Parameterized Verification of the FLASH Cache Coherence Protocol by Compositional Model Checking (CHARME 2001)

- [Paper](https://mcmil.net/pubs/CHARME01.pdf)

Using symbolic SMV, the paper reports coherence and liveness verification for arbitrary N processors of the Stanford FLASH model. The detailed liveness proof is omitted for space; the paper reports that it was substantially simpler than its coherence proof. Thus the original article is insufficient for a fine-grained comparison of its progress proof assumptions. It does establish that arbitrary-core cache coherence liveness is a longstanding goal with earlier successful work.

Additional earlier work:

- B. Bingham, J. Bingham and M. Greenstreet, [Parameterized Verification of Deadlock Freedom in Symmetric Cache Coherence Protocols (FMCAD 2011)](https://www.cs.utexas.edu/~hunt/fmcad/FMCAD11/papers/11.pdf): mixed over-/under-approximation, showing that each reachable state can reach a quiescent state; German and FLASH case studies. Existential drainage does not guarantee all executions complete each request.
- D. Sethi, M. Talupur, S. Malik, [Using Flow Specifications of Parameterized Cache Coherence Protocols for Verifying Deadlock Freedom (2014 preprint)](https://arxiv.org/abs/1407.7468): flow-derived invariants for system-wide deadlock freedom for unbounded agents.
- Martin, Hill, Wood, [Token Coherence: Decoupling Performance and Correctness (ISCA 2003)](https://ctho.org/toread/forclass/18-742/5/martin03token.pdf): persistent requests and fair activation provide starvation freedom separate from speculative transient performance requests.

### 3.9 Synapse — Decoupling Protocol, Topology, and Policy for Automated Synthesis of Coherence Controllers (MICRO 2026)

- [Paper](https://anatolelefort.net/papers/synapse-micro26.pdf)

The work synthesizes cache controller FSMs for configurable hierarchies and generates gem5 controllers. In its liveness-validation section (§VI, p.8 in the PDF), the reported check is absence of reachable states without state-changing successors; for complex models, it explores variants with one fully represented cluster and at most three cores. This is not a proof of individual bounded response for arbitrary N. Its memory-consistency claims also need to be interpreted in terms of its stated model and litmus-test evaluation, not a blanket full-ISA refinement theorem.

A comparison should emphasize the difference between actual generation capability/architectural realism and strength of verification; ours does not win the former merely because a narrower abstract controller has a stronger formal guarantee.

Adjacent synthesis/verification references:

- Oswald, Nagarajan, Sorin, [ProtoGen (ISCA 2018)](https://ieeexplore.ieee.org/abstract/document/8416832): non-atomic directory controller generation from atomic specifications, with Murphi safety and deadlock checks.
- Choi, Chlipala, Arvind, [Hemiola (CAV 2022)](https://adam.chlipala.net/papers/HemiolaCAV22/): DSL, serializability-by-construction, hierarchical MSI and MESI and invariant proof simplification. The paper reports FPGA tandem safety/liveness testing; do not infer a formal numerical latency proof from serializability.
- [Modular Deductive Verification of Multiprocessor Hardware Designs (CAV 2015)](https://adam.chlipala.net/papers/BlueCAV15/): mechanized arbitrary cache hierarchy and speculative multicore sequential-consistency verification.

## 4. Progress semantics: do not conflate the goals

Fix a persistent request identifier r (not merely the core ID) and an admitted request event and matching completion event. Define idle and terminating executions consistently.

| Property | Meaning |
|---|---|
| No terminal system-wide deadlock | Every relevant reachable unfinished state admits a transition. Fresh unrelated issues must not make this check vacuous. |
| Drainability | From every relevant state, some path drains outstanding work when new admissions are disabled. This is existential. |
| System-wide progress | Some outstanding request eventually completes under the specified execution/scheduling assumptions. |
| Individual starvation freedom | Every admitted request eventually has its matching completion on the allowed traces. |
| Bounded overtaking | At most B competing events occur before a tracked request completes; this alone does not exclude an infinite zero-cost stall. |
| Bounded response | Every tracked request completes within B steps/time units, under explicit scheduler/service assumptions. |

For a single tracked request, starvation freedom is expressed by $G(req(r) \rightarrow F done(r))$. A quantitative version is $G(req(r) \rightarrow F_{\le B(N,L)} done(r))$. The response must be that of the same request/generation; define the endpoint and admission-to-completion scope. Ordinary weak/strong fairness does not supply a uniform finite delay. The environment may impose a bounded coverage or continuously-enabled service contract, which itself must be realizable. Independent bounds may be inconsistent (C17). Event counts, serial actor ticks, parallel rounds and physical cycles are different units.

## 5. Existing repository guarantees (corrected against the local documentation)

Do not quote the earlier conversational "8N+7 waiting bound" as a completion theorem. The [parameterized progress note](PARAMETERIZED_PROGRESS.md) reports

$$
\rho_c=8(d+1)+p \text{ if queued, otherwise }p,\qquad
0\le d\le N-1,\quad 0\le p\le 7.
$$

Thus **8N+7 is the rank ceiling**, **8N+9 is the documented pending-to-grant round-length bound**, and **8N+13 is the documented issued-command completion round-length bound**. These apply to the symbolic version-token controller under the bounded-round architecture with per-line directory and network actors, a shared CPU per core, one issued backend command per core and bulk acknowledgment in a directory tick. The [multi-line note](PARAMETERIZED_MULTILINE.md) reports a serialized actor-tick bound of $(8N+13)(N+L+NL)$ for that particular actor set; independence of L in round units does not mean independence in elapsed hardware time.

Recorded evidence: 269 UNSAT and one expected SAT symbolic parameterized-progress checks; 203 UNSAT and one expected SAT multi-line/actor-clock checks; independent CI at [49640618421](https://github.com/wachub/cache-coherence-proof-reuse/actions/runs/49640618421). The symbolic N,L are not a finite enumeration. The original source-generator correspondence is handwritten. The [mathematical rigor note](MATHEMATICAL_RIGOUR.md) records supplementary kernel-checked generic quantitative contracts and their explicit premises, not a mechanized bridge for the entire concrete processor. The latest documented full regression at tested commit 5a16fb80b3786b70a97459b852c2c3fa91f0106e ([CI 49744316493](https://github.com/wachub/cache-coherence-proof-reuse/actions/runs/49744316493)) records 3,202 expected SMT answers and 27 separately derived TBE conclusions; the multi-TBE and virtual-memory extensions are distinct proof targets. These results must not be conflated with the more general future research goals.

## 6. Candidate proof technique and gaps

For a distinguished persistent request, a possible numeric template is a weighted potential on interfering requests, invalidation obligations, data-transfer obligations and remaining protocol stages. Given a nonnegative integer cost on a transition, check while pending:

$$
0\le \Phi_r(s)\le B(N,L),\quad
\Phi_r(s')+c_r(s,s')\le \Phi_r(s).
$$

Telescoping bounds accumulated cost of a pending prefix. It does not alone prove completion: prove legal successor existence, persistence absent a matching response, and impossibility of infinite zero-cost postponement (or derive a positive-cost decrease within a bounded window). Account separately for the final response transition when the decrease inequality only covers pending-to-pending transitions. This is standard potential reasoning; novelty cannot rest on the elementary inequality.

The existing rank–Need theorem C01, exact-window/deadline refinements C14, bounded churn C15 and witness-stability obstruction C16 offer more specific directions. Compare them with relational and implicit rankings instead of asserting their independence from established proof methods. For C02, a concrete-to-abstract projection must preserve the actual actor, target identity, matching response and cost/coverage under all legal execution choices. An ordinary forward simulation can allow unbounded stuttering. Resource contracts must not be circular; local progress on separate lines does not imply joint bounded progress when message queues, credits, finite cache capacity or directory structures are shared. C18–C20 isolate some restricted resource models; their experiments do not prove the integrated controller.

## 7. CAV-oriented evaluation plan (proposed, not performed)

Possible working title: **Compositional Certificates for Parameterized Bounded Progress in Cache Coherence Protocols**.

A discriminating evaluation would include:

1. State the protocol class, admitted-request identity, fairness and event-cost model. Separate safety, progress, bound inference, scheduler feasibility and refinement. Audit actual transition/variant coverage.
2. Compare C01/C14/C15 against McMillan's stable-scheduler rules, LVR-style integer template inference and implicit rankings on identical small and symbolic instances. Record user annotations, solver times, UNKNOWN, bound tightness and cases of inapplicability; distinguish manual certificates from automatic synthesis.
3. Test a reduced but faithful real-time directory pathway inspired by Ditty and a non-cache benchmark (e.g. a bounded request arbiter or public Apple memory-model component), to demonstrate that the calculus is not tailored to one protocol.
4. Compare dedicated versus shared resource actors with explicit finite credit/queue capacities; derive service-window or step-cost bounds rather than presuming them. Handle simultaneous pending requests and address cross-line interference and circular dependencies. Use C18 admission/lifetime and C19–C20 drainage/target-progress tests as starting points, not automatic proof transfer.
5. For finite instances, independently compute exact worst-case response-free path lengths where appropriate, detect infinite response-free cycles/deadlocks, and compare to symbolic certificates. Report same metric for all methods. Check initialized positive witnesses and mutants: loss of coverage, disappearing request identity, missing discharge, obligation churn, starvation by reordering and resource cycles. SAT is a witness, UNSAT is scoped to the formula and its assumptions, UNKNOWN is a gap.
6. Generalize only after a discriminating result: e.g. quantified component contracts whose actual-transition VCs can be generated automatically, with a sound cost-preserving composition rule and demonstrable reduction in annotation/proof work or improvement in bound expressiveness.

Prioritize C02 and quantitative certificate extraction/composition rather than new processor features for the CAV deadline. Neither this survey nor the existing recorded checks establish acceptance-level novelty. Before submitting, obtain a claim-specific broader search (especially quantitative refinement, amortized resource analysis, parametric timed verification, scheduler/arbiter synthesis and deterministic response-time analysis) and compare precise theorems from the closest references.

## 8. Search provenance and limitations

Targeted public literature search conducted 2026-12-20, emphasizing primary author PDFs, official proceedings, abstracts and stated theorem/validation sections. Search terms included "cache coherence parameterized liveness", "predictable directory coherence worst-case latency", "bounded fairness prompt-LTL", "automatic ranking synthesis distributed protocols", and "formal verification latency properties". Citations link to publicly available sources. This is neither a systematic database review nor a line-by-line verification of all cited proofs. In particular, the FLASH liveness proof is not printed in the reviewed article, and no unsupported claim about later work or a universal absence of competing methods should be made.

No protocol source, existing proof formulas, historical experiments or Lean files changed. No new solver results are claimed by this documentation-only update.

## Follow-up: stronger adversarial novelty audit (2026-12-20)

See [Compositional certificates for parameterized bounded progress: adversarial prior-art audit and CAV research specification](COMPOSITIONAL_PROGRESS_NOVELTY_AUDIT.md). It adds especially close competitors Fang et al. (FORTE 2006, automatically verified uniform round-bounded response), Pani et al. (FMCAD 2018/FMSD 2021, quantitative rely-guarantee resource bounds for parameterized concurrency), and Froleyks et al. (CAV 2026, SAT-checkable hardware liveness certificates). These narrow the tentative contribution further. The follow-up specifies a conditional quantitative composition target, independent certificate-checking requirements, matched baseline/mutation evaluation, and an Apple Ivy reproduction plan. No new proof or implementation is asserted.


## 9. Tool-level competitor audit: automated coherence generation, parameterized proof, and progress (2026-12-22 IST)

This dated extension preserves the 2026-12-20 survey and adversarial audit. It asks a different question: **which publicly documented tool comes closest to the implemented agent-facing design gate and the intended rapid protocol-design workflow?** New results found in this search materially weaken any broad priority claim. In particular, InVeil now reports agent-assisted parameterized safety and liveness proofs of FLASH; vCXLGen synthesizes hierarchical coherent systems and performs compositional extended-liveness checks. Neither result should be dismissed as merely toy safety checking.

### 9.1 Define the comparison before ranking

The comparisons below distinguish six independently important axes:

1. Controller construction: checking a supplied design, completing a sketch, generating transient FSMs, or generating an architecture and executable controller.
2. State-space scope: one fixed finite instance, small-instance testing plus a separately proved abstraction theorem, or symbolic proof for a parameterized family.
3. Property scope: invariant safety; no terminal deadlock; existential recoverability AG EF p; universal eventual response AG(request -> AF matching-response) under explicitly stated fairness; and universal bounded response under explicitly stated service assumptions. These are not interchangeable. AG EF p alone allows an execution that forever avoids p. Weak fairness alone need not give any uniform tick bound. Even a finite fair machine can postpone a response for arbitrarily many ticks.
4. Endpoint and clock: permission reachability, request retirement (possibly rejection), matching data/grant send, matching receipt, instruction completion, and physical cycles are different endpoints; logical atomic transitions, service rounds, scheduler ticks and timed hardware cycles are different clocks.
5. Automation and trust: model extraction/translation, invariant/rank discovery, user annotations, proof construction and checking, timeout behavior, independent checker and actual source-to-RTL refinement. Solver success is not automatically an independently checkable proof of all these layers.
6. Design feedback: counterexamples, candidate or sketch search, resource constraints, numerical deadline gate, proof reuse after an edit, and an executable machine-readable interface. An exact-context cache is a useful baseline, not a novel proof-composition theorem.

**Current project reference (C25, not the aspirational end-to-end chip flow).** The implemented external benchmark parses the pinned, control-only German Murphi source's 12 rules into a restricted guard/update representation shared by finite exploration and SMT. A manually supplied local work certificate and a separate bounded D/R/C service scheduler establish matching grant-*send* within B(N)=6N^3+12N^2+12N+3 ticks for arbitrary N>=1. Original unfair/unconstrained Murphi semantics are not claimed. The design gate evaluates supplied parallel, serial, and disabled SendInv policies, with a supplied rank and resource-cap template, not arbitrary protocol synthesis. At N=3, the exact finite delay/peak inflight logical invalidations are 82/3 and 100/1 for parallel and serial; disabled permits pending nonresponse. Both valid policies have B(3)=309, and the serial choice passes a deadline of 400 and resource cap 1. In the serial rerun 63/77 SMT contexts were identical and reused, 14 were solved afresh, and forced replay established all 77 again; one measured differential time 0.287s vs full 1.080s is not a general speedup claim. See [C25 interface and limitations](../research/agent_progress/README.md) and [C24 external benchmark](../research/german_benchmark/RESEARCH_NOTE.md). The separate project MESI/MOESI model has additional N,L-symbolic safety/service results (including version-token modeled-round bounds); do not transfer these to an independently sourced design without a proof. No proven source-to-RTL compilation, electrical/timing signoff, arbitrary synthesis or universal completeness is claimed.

### 9.2 Closest tools, ordered by task rather than a misleading single score

| Closest for | Tool / reference | Actual strength | Missing or different in the cited evidence |
|---|---|---|---|
| Agentic parameterized safety + qualitative progress on a genuine cache protocol | **InVeil**, Feng et al., December 2026 preprint | SMT-assisted Lean development; FLASH safety and weak-fair liveness proofs; human-readable proof artifacts | No reported uniform numerical request deadline, resource-constrained guard selection, or hardware synthesis for FLASH |
| Hierarchical coherence generation + compositional progress checking | **vCXLGen**, ASPLOS 2026 | Generates CXL-attached coherent systems; compositional extended-liveness checking; architecture-scale evidence | Extended liveness is AG EF permission, not inevitable matching response or an N-parametric numeric deadline |
| Repair/completion of the same German protocol family | **Alur et al., Automatic Completion of Distributed Protocols with Symmetry**, CAV 2015 | SMT counterexample-guided completion of unknown guards/updates with fair liveness and concrete model checking | Proof scope finite instance(s); symmetry/generalizable grammar does not prove arbitrary N; no quantitative certificate |
| More recent sketch synthesis with liveness | **Scythe**, FMCAD 2024; interpretation-reduction follow-up TACAS 2025 | Finite-model synthesis/pruning and liveness checking, separate parameterized safety proofs on examples | TLAPS proofs explicitly do not cover liveness in FMCAD paper; no reported all-N timed bound |
| Parameterized coherence safety on the *same public German source family* | **AutoCMP**, OOPSLA 2024; paraVerifier, ATVA 2015 | Abstraction + generated Isabelle proof; broad cache suite including actual FLASH; automatable invariant generation | Safety, not bounded request progress; AutoCMP inputs include auxiliary invariants and strengthening |
| Industrial-scale unbounded qualitative progress | **Ivy** (CAV 2020, McMillan CAV 2024), **LVR** (POPL 2024) | Expressive first-order temporal proof and automation; complex memory model in Ivy | Different model/annotation assumptions; no matched numerical deadline and guard-search comparison |
| Protocol-to-hardware route with parameterized safety | **Hemiola**, CAV 2022 | Arbitrary-tree safety reasoning in Coq; multi-line Kami -> Bluespec -> FPGA, actual tandem liveness tests | No formal arbitrary-size numerical liveness theorem in the reported results; pipeline verification left open |
| Coherence FSM/architecture synthesis at practical scale | **ProtoGen, HieraGen, HeteroGen, Synapse, ShimGen** | Stable protocols -> transient controllers, hierarchy, heterogeneous systems, consistency testing | Reported checks differ; finite deadlock/simulation/litmus or qualitative guarantees do not establish all-N bounded response |
| Quantitative parameterized temporal proof | **Fang et al.**, FORTE 2006; **Coachman**, FMCAD 2018 / FMSD 2021; implicit rankings, promptness, LVR-related methods | Uniform round bounds via monitor/invariant or quantitative rely-guarantee composition; direct prior art against generic certificate novelty | Need matched source, scheduler, endpoint and annotation comparison; not evidence that they cannot express our property |
| Architectural worst-case latency | **Ditty et al.**, DATE 2023 and other predictable-coherence analyses | Concrete latency reasoning under controlled architectures, potentially much more hardware faithful | Match service assumptions, clock and architectural features before comparing numbers |
| General circuit-level proof | **Froleyks et al.**, CAV 2026, SAT/SMT model checkers and commercial coherence formal products | Hardware liveness/certificate mechanisms or industrial deployment | No evidence from reviewed public descriptions that they automatically provide *this combination* at source-protocol family level; do not infer absence or compare finite hardware with an arbitrary-size theorem |

#### A. InVeil — the closest new agentic verification competitor (high priority)

Feng et al., *Efficient Multi-modal Verification of Distributed Protocols*, arXiv:2612.22330v1 (14 December 2026, preprint; peer-review status not established). [Full text](https://arxiv.org/html/2612.22330v1), [project](https://verse-lab.org/InVeil/), [repository](https://github.com/verse-lab/InVeil). Related peer-reviewed foundation: [Veil: CAV 2025](https://link.springer.com/chapter/10.1007/978-3-031-98682-6_2). This is an especially material omission from the earlier survey.

- Approach: agents construct abstract models, infer invariants, select proof premises and formulate intermediate goals; SMT and Lean proof automation support deductive reasoning; temporal logic and liveness via Lentil. Its actual artifact is much stronger evidence than a generic agent paper about invariants.
- The published FLASH case in the authors' comparison includes **seven safety tasks and eight liveness tasks**: ReqProgress, DirProgress, UniProgress, InvProgress, RpProgress, WbProgress, ShWbProgress, NakcProgress. Authors report 2h57m and $14.66 API cost for their FLASH run versus 5h02m and $45.91 in their TLAPS-based agent comparison. Across their suite 92/95 tasks proved and three violations reported; among matched successes the authors report about 2.5x speed and 45% cost reduction. These are their experimental results, not independently reproduced here.
- Source audit, not merely abstract: [FLASH temporal proof module](https://github.com/verse-lab/InVeil/blob/main/results/TLAPS-Bench/proofs/flash-cache-coherence/Liveness.lean), fetched blob 4a5683b024766de5e5a5f7cd0779a5c5394152c2; corresponding upstream original-model artifact blob 15a7a00d344b36c13d3b395af9b217450bd6b1a0. The declarations near lines 110–115 embed the abstract node type by injection into a finite index range: arbitrary finite population rather than only three named caches. Lines ~790–811 define fairness and temporal progress, including ReqProgress (outstanding processor command eventually returns to NONE) and DirProgress (pending directory operation eventually ceases to be pending). Groups of relevant per-node and global actions are weakly fair, and the proof uses leads-to decomposition, with temporal theorem discharge near line 1226. The module includes veil.smt.trust false. This inspection establishes that named temporal proof code exists; the build and kernel replay were not independently run.
- **Endpoint matters:** clearing a processor command can include a negative acknowledgement in this model. It is not necessarily eventual *successful* grant for that original request, or a request-specific receive/retire bound. The artifact proves qualitative properties under its fairness hypotheses, not a numeric maximum delay independent of schedule. This is a distinction, not a claim that their result is weaker on every dimension or that timed monitors cannot be expressed in Lean.
- Translation limitation: the paper's §6.1 checks TLA+ -> Veil model correspondence via counts of states by bounded depth and review of unreachable actions. Finite agreement is useful validation, not a general source-language equivalence proof. Our manually restricted Murphi adapter likewise does not establish general source refinement.
- Closest experiment: replay their FLASH proofs, record exact fairness/endpoint, add an explicit bounded-service scheduler and obligation monitor to the same model, attempt a numerical progress proof with Veil/Lean/SMT vs our certificate extraction. Separately compare automated proof repair across identical model mutations and measure user annotations, solver time, agent cost, and independent replay. If Lean can discharge the same quantitative monitor, that is a meaningful baseline, not grounds to discount it. Their richer synthesis-free proof scope may exceed ours substantially.
- Consequence: do **not** claim first AI/agent-assisted parameterized proof of liveness in cache coherence, or that other tools omit liveness. InVeil is the closest overall overlap to the verification half of the intended agent workflow.

#### B. vCXLGen — closest contemporary architecture generator with compositional progress

Lefort et al., *vCXLGen: Automated Synthesis and Verification of CXL Bridges for Heterogeneous Architectures* (ASPLOS 2026). [Author full paper](https://dse.in.tum.de/wp-content/uploads/2026/03/vcxlgen_asplos_preprint.pdf), [implementation](https://github.com/TUM-DSE/vCXLGen), [archived artifact](https://doi.org/10.5281/zenodo.17939343). The earlier survey covered other generators but missed this architecture-specific compositional tool.

- It generates heterogeneous CXL-attached cache-coherent systems and separates real local-protocol clusters from abstract global-protocol equivalents. Its checking strategy supports reuse of the abstraction/equivalence work across clusters/configurations. §8.3 checks behavior correspondence in both directions and then checks a system containing one detailed local cluster with other clusters represented by equivalent abstract CXL caches.
- §8.1's extended liveness checks for every reachable configuration and each relevant cache/address/permission that a path exists to attaining that permission (AG EF). This is stronger than merely requiring some outgoing transition. It is not universal fair response for each issued transaction (AG AF), not progress of a tagged in-flight request, and not a uniform response-time bound.
- Table 3 and §9.4 contain small concrete controller configurations and much larger composition gains, rather than a cutoff theorem for arbitrary N and L. A reported two 3-cache-cluster instance can be handled with the compositional method under 60 GB while the monolithic baseline exceeded 1.8 TB; the paper's estimated runtime savings for extended liveness are not a fully timed monolithic comparison. This is considerable architecture-scale evidence. It is not comparable to our three-cache German model's 0.287s/1.080s rerun, and neither figure should be presented as defeating the other.
- Closest experiment: import one small exported controller configuration, preserve its actual queues and architectural choices, reproduce the published extended-liveness predicate, then compare existential permission reachability, fair universal response, and our bounded response on the same model and service contract. A single shared example and documented translation is a better first target than reproducing the entire expensive suite.
- Consequence: no claim of first compositional cache-coherence generation/verification. The remaining question is whether cost-preserving progress certificates can be layered onto such synthesis interfaces.

#### C. Same-family protocol completion: Alur et al. and Scythe

Alur et al., *Automatic Completion of Distributed Protocols with Symmetry*, CAV 2015. [Full paper](https://arxiv.org/pdf/1505.04409), especially §§5.3–5.4 and Table 1.

- Input partial specifications (unknown guard/update functions) plus properties and fairness; completion via SMT synthesis constrained by symmetry and model-checking counterexamples, including fair liveness failures. Actual German/MSI family includes cache-to-cache transfers, silent eviction and writeback extensions.
- The extended German experiments recover five protocol corner cases; instances with 2/4/5 unknown transitions (16/28/34 unknown functions) report 217/419/525 iterations, 298/1545/3410 seconds in that historical setup. Those numbers are illustrative of a real sketch-search workload, not directly comparable to testing three supplied guards.
- The symmetry-constrained synthesized functions may generalize, but the finite-state model checking done in the completion loop does not itself prove arbitrary N. No uniform per-request quantitative bound is reported. Their search machinery is stronger than C25's hand-enumerated design choices.
- Adjacent precursor: Alur et al., [Synthesis of Distributed Protocols from Scenarios and Specifications, HVC 2014](https://users.ics.aalto.fi/stavros/papers/hvc2014.pdf), finite scenario/property-driven synthesis including shared-memory VI and other distributed protocols.

Egolf, Schultz and Tripakis, *Efficient Synthesis of Symbolic Distributed Protocols by Sketching*, FMCAD 2024 (Scythe). [Full paper](https://arxiv.org/pdf/2405.07807), evaluation and related work; follow-up Egolf/Tripakis, [TACAS 2025](https://link.springer.com/chapter/10.1007/978-3-031-90653-4_8), [artifact](https://github.com/egolf-cs/tacas25).

- Grammar-driven candidate generation and model-checking counterexamples prune failures of safety, deadlock freedom and liveness. Interpretation reduction in the subsequent work improves enumeration. Finite model checking plus separate TLAPS proof can increase confidence.
- The FMCAD paper explicitly states that its TLAPS proofs did not address liveness. Its finite checking also documents counterexamples appearing only when increasing process population, an important warning for extrapolation from small German instances. This is not evidence that TLA+ could not express the parameterized deadline.
- Comparison plan: offer the same grammar of SendInv guard alternatives, identical initial and transition semantics, identical resource cap, and a request-tagged bounded monitor under the same bounded scheduler. Measure search attempts, counterexample quality, solver/model-checker overhead, annotation cost and acceptance accuracy. Then extend grammar beyond three preselected policies to separate real synthesis from mere candidate validation.
- Earlier real protocol sketching: Udupa et al., [TRANSIT: Specifying Protocols with Concolic Snippets, PLDI 2013](https://viterbi-web.usc.edu/~jdeshmuk/Papers/pldi13.pdf). SMT synthesis of guards/updates from executions and manual additions of snippets in response to counterexamples; actual SGI Origin non-blocking MESI example and GEMS simulation. No all-size numerical deadline established by the reported experiments.

#### D. AutoCMP — indispensable source-matched parameterized safety baseline

Li, Zhan and Pang, *Mechanizing the CMP Abstraction for Parameterized Verification* (AutoCMP, OOPSLA 2024), DOI [10.1145/3649858](https://doi.org/10.1145/3649858), [author manuscript](https://orbilu.uni.lu/bitstream/10993/60830/1/OOPSLA24.pdf), [code](https://github.com/forSubmission238/autoCMP). This matters especially because the C24 external German model was sourced from this repository.

- The method automates abstraction and generation of an Isabelle-checked parameterized safety argument given the configured auxiliary invariants and rule-strengthening inputs. See §7.2/Table 2 for actual scale: German 12 rules, 3 auxiliary invariants, 1,826 generated proof lines, Isabelle proof time 43.69s and model-checking time 0.01s; FLASH 40 rules, 36 auxiliary invariants, 6,497 proof lines, 1,565.56s theorem proving and 8.41s model checking; MESI 4 rules and 6 auxiliary invariants. It also reports detecting errors in earlier manual FLASH proofs.
- This is already substantial arbitrary-population formal verification of nontrivial cache protocols. It does not establish a tagged request liveness or deadline theorem in the cited evaluation. Conversely, our C24 64 UNSAT progress obligations do not replace their independently checked safety proof, and our restricted schedule differs from the original unconstrained rule model.
- Predecessor Li et al., [paraVerifier, ATVA 2015](https://satoss.uni.lu/members/jun/papers/ATVA15a.pdf), [invFinder/proofGen](https://lcs.ios.ac.cn/~lyj238/invFinder.html) automatically discovers invariants from small instances and generates Isabelle proof arguments for parameterized model checking. Related [PVCoherence, HPCA 2014](https://people.ee.duke.edu/~sorin/papers/hpca14_pvcoherence.pdf) designs for automated parameterized coherence verification. These are safety/abstraction comparators rather than demonstrated numeric-response tools. [PaMC](https://lcs.ios.ac.cn/~lvyi/PaMC/index.html) is an industrial coherence-verification line and should be considered in a deeper source/artifact audit.
- First comparison should literally pin the same model revision/rule mapping, report each tool's accepted source subset and assumptions, and reproduce the safety proof plus a scheduler-refinement argument for the bounded-response model. Track whether auxiliary invariant/rank inputs depend on protocol edits. The original source model, the scheduled model, and any optimized candidate must be identified separately. This is stronger than adding more unrelated internal protocol variants.

#### E. Coherence controller/architecture generators: don't confuse scale with proof scope

| Tool | Source and inspected evidence | Consequence |
|---|---|---|
| HieraGen, ISCA 2020 | [Paper](https://people.ee.duke.edu/~sorin/papers/isca20_hieragen.pdf), [code](https://github.com/Errare-humanum-est/HieraGen). Generates hierarchy from stable-state protocol FSMs and checks coherence/deadlock with Murphi. | Real architecture generation, but finite checks do not imply uniform response over all populations. |
| HeteroGen, HPCA 2022 | [Paper](https://users.cs.utah.edu/~vijay/papers/hpca22.pdf). Synthesizes heterogeneous mixed-consistency protocols; litmus model checking and finite deadlock experiments with two addresses and one to three caches per cluster. | Relevant to executable protocol output and consistency; no arbitrary-size bound demonstrated. Hash-based state reduction and finite scope must remain explicit. |
| Synapse, MICRO 2026 | [Code/paper links](https://github.com/TUM-DSE/Synapse). §VI-D checking includes bounded finite deadlock checks with small cores/one fully modeled cluster; litmus validation and larger gem5 performance simulation. | Many-core generated systems are not a proof of many-core universal progress. No claimed general RTL backend in the reviewed description. Already surveyed; strengthened distinction here. |
| ShimGen (2026 preprint) | [Paper](https://arxiv.org/abs/2608.05965). Generic shim transaction API for connecting coherence protocols, including non-SWMR designs and scoped/lazy invalidation, and AMD APU case study finding a compound-consistency error in a hand design. | Strong modular generation comparator, not reported all-size quantitative liveness; publication status beyond preprint not relied on. |
| Formalising CXL Cache Coherence, ASPLOS 2025 (Tan, Donaldson, Wickerson) | [Paper](https://arxiv.org/abs/2410.15908), [Isabelle development](https://github.com/ChengsongTan/CXLcacheFormalisation). Formalizes actual CXL.cache standard behavior; SWMR result (Theorem 6.2) and specification findings. | Important real-standard safety benchmark; neither coverage of source-level RTL refinement nor arbitrary-size numerical progress is inferred. |
| QCMBR / FAVA, FMCAD 2025 student forum / ISCA 2026 tutorial | [FAVA](https://fava.stanford.edu/), [student forum](https://fmcad.org/FMCAD25/student_forum/). Advertised verified specification synthesis from Murphi. | Watchlist, not treated as mature or independently assessed competition: at the time of search full public code/paper availability was unclear. |
| Jasper cache-coherence proving | [Cadence technical white paper](https://www5.cadence.com/rs/070-BII-206/images/Jasper_Cache_Coherent_Protocols_WP_FINAL.pdf). Commercial specialized formal workflow. | Industry comparison is public-feature-only; proprietary capabilities are not exhaustively knowable. Do not claim absence of industrial tools. |

**Hemiola (CAV 2022) is the closest existing route from a proved high-level cache protocol to actual hardware.** [Published paper, §§5–7](https://link.springer.com/chapter/10.1007/978-3-031-13188-2_16), [author project/paper](https://adam.chlipala.net/papers/HemiolaCAV22/). Hemiola's Coq DSL proves structural serializability and safety for arbitrary tree topologies, including hierarchical noninclusive MSI/MESI. Its compiler turns a single-line protocol into a multi-line Kami implementation with MSHRs; the Kami toolchain emits Bluespec for FPGA synthesis. The paper evaluates two- and three-level four-L1 noninclusive MESI on a Virtex-7 FPGA, including over one billion random test requests per protocol with a reference memory/tandem safety and liveness checking. Those tests are empirical liveness validation, not a theorem of universally bounded per-request delay. The paper identifies controller pipeline verification as future work; do not infer complete verified lowering or physical timing signoff. This is particularly relevant to our long-term protocol-to-chip goal and is further ahead on hardware implementation than C25. A later integration experiment could apply a bounded-service progress certificate to its protocol layer, but the first paper should compare protocol-level semantics, not attempt a new RTL backend. Blue and ProtoGen also remain relevant. The new hierarchy generators make "we generate an entire cache controller" insufficient as a novelty statement.

#### F. More general temporal automation and proof reuse

- [Ivy, CAV 2020, McMillan and Padon](https://pmc.ncbi.nlm.nih.gov/articles/PMC7363183/): first-order temporal proof via liveness-to-safety and abstraction of unbounded systems, not simply small explicit-state search. McMillan's Apple generic memory model (CAV 2024) remains the best previously surveyed industrial-style complex-memory benchmark. Check exact progress endpoint and fairness; add a bounded monitor under matched service constraints before comparing tools. Do not claim an unlimited bound from qualitative liveness.
- LVR (POPL 2024), already covered in §2, has an [archived evaluation artifact](https://zenodo.org/records/10039066); a useful automatic liveness-to-safety baseline rather than an assumed inability to prove quantitative properties. The artifact has not been run in this audit.
- [IC3PO](https://arxiv.org/abs/2103.14831), [implementation](https://github.com/aman-goel/ic3po), exploits symmetry and quantification to generate parameterized inductive invariants; [DistAI, OSDI 2021](https://www.usenix.org/conference/osdi21/presentation/yao) learns and validates inductive invariants from sampled states. For automated rank/certificate extraction these are credible invariant-inference building blocks, not reported quantitative liveness engines.
- [Interactive Safety Verification of Distributed Protocols by Inductive Proof Decomposition, NFM 2026](https://www.microsoft.com/en-us/research/publication/scalable-interpretable-distributed-protocol-verification-by-inductive-proof-slicing/): proof graphs, slices, local inference and failure localization are particularly relevant to proof-impact analysis and maintainability. Does not establish bounded per-request response in its cited safety setting. Exact formula caching in C25 is much simpler than semantic proof dependency reuse.
- [Parameterized Distributed Synthesis for Fault Tolerance using Counter Abstraction, SRDS 2021](https://cse.msu.edu/tart/publication/parameterized-distributed-synthesis-fault-tolerance-using-counter-abstraction/index.html): parameterized distributed synthesis with counter abstraction and safety/liveness contracts in fault-tolerant examples. This is prior art against broad claims about parameterized synthesis with liveness even outside cache coherence.
- [IMITATOR](https://www.imitator.fr/): parametric timed-automata verification is a useful deadline-analysis baseline for explicitly timed finite designs. A parameter for timing constants is not automatically an unbounded number of caches or lines. Consider a monitor translation for one finite scheduler instance.
- The earlier [adversarial novelty audit](COMPOSITIONAL_PROGRESS_NOVELTY_AUDIT.md) remains decisive for the quantitative contribution: Fang et al. already verify uniform round-bounded response by monitor/invariant reasoning; Coachman already composes quantitative concurrent resource bounds using rely-guarantee; the cited promptness/implicit ranking/latency analyses and Froleyks' SAT-checkable hardware certificates all constrain claims. Coachman's effect summaries/annotations are not presumed fully automated. This audit has not demonstrated that our rank/service templates outperform any of these methods.

### 9.3 Revised gap: what is supported, what is still unproven

The most plausible **intersection** of differentiators is a repeatable, source-level, SMT-first design gate that, under explicit realizable scheduling/resource contracts, takes candidate coherence controller edits and rejects incorrect or too-slow ones, proves a **symbolic all-N (and where applicable N,L) numerical matching-response bound**, checks simultaneous resource objectives, and regenerates/validates proof obligations without requiring a full re-proof of byte-identical theorem contexts.

This is a research hypothesis about the combination, not a first-ever claim. The surveyed works cover many parts independently, and several overlap substantially: InVeil (agentic parameterized progress), vCXLGen (synthesis and compositional coherence verification), Alur/Scythe (search and fair liveness), AutoCMP (same-source parameterized proof), Fang/Coachman (quantitative proofs and composition). There may be commercially deployed or less visible tools that compose these capabilities. Lack of a reported feature in the inspected paper is not proof that it cannot be added.

Current implementation evidence supports only a restricted design gate on a hand-chosen vocabulary, with supplied progress templates, constrained service semantics and a trusted temporal lifting argument. The paper's practical and technical gaps are therefore:

- **Automatic extraction:** which rank/service obligations really follow from the source and which require supplied invariants, work functions or role classifications? Report an annotation manifest. Add automatic or semi-automatic inference of the local work templates, not just checking an already guessed certificate.
- **Soundness and transfer:** formally relate each source model and scheduler/monitor, distinguish grant send from receipt and successful retirement, show reachable enabling persistence, and ensure logical resource and service assumptions are implementable. Check nonblocking/NAK behavior by request identity rather than busy-bit clearance alone.
- **Independent verification:** emit source/AST/semantic contract digest, checked proof obligations, and a replay procedure that does not trust the search process. Replayed SMT UNSAT is not a standalone kernel-checkable proof of the adapter, composition theorem or RTL. Compare explicit certificates and proof consumers (including Lean/Isabelle) rather than dismissing them.
- **True synthesis/repair:** move from the supplied alternatives to meaningful unknown guard/update fragments and candidate search. Test edits breaking ordering, starvation, bounded service, response identity, and resource caps, with successful and deliberately impossible objectives. Preserve explicit UNKNOWN/inconclusive policy.
- **Generalization:** exercise multiple distinct independently authored protocols, not only parameter variants. The current external German proof is meaningful but cannot validate full multi-address/multi-level MESI/MOESI, FLASH, CXL or physical deadline claims.
- **Quantitative value:** compare certified upper bound against the same semantic baseline (uniform-service bound, published-style monitor/rely-guarantee encoding, and exact finite delay), include tightness ratio, changes in service contract, and a demonstrable resource-vs-latency tradeoff. Report finite lasso witnesses only for models where their fairness and scheduler assumptions hold. No times from the papers above should be normalized into a claimed speedup without controlled reruns.
- **Actual chip path:** generator integration and refinement to RTL are valuable downstream, not required for the proposed protocol-level tool paper, and not delivered by the current proof. Unbounded symbolic protocol proof does not automatically imply synthesized hardware clock timing or physical signoff.

### 9.4 Reproducible related-work evaluation plan (ordered, no feature expansion)

| Priority | Shared model and reference | Matched experiments to perform | Acceptance evidence |
|---|---|---|---|
| P0 | Pinned existing German source, AutoCMP | Confirm source SHA/rules; reproduce original parameterized safety; document added service semantics and scheduler projection/refinement; recheck matching request identity and cap. | Proven distinction between original safety and constrained bounded progress, annotation/translation manifest. |
| P1 | Same German scheduled variants, Fang-style bounded monitor; Alur/Scythe-style CEGIS | Common candidate grammar, fairness and clocks. Finite oracle for existential recoverability vs universal fair response vs deadline. Compare monitor proof, rank certificate, and variant rejection; include invalid deadline and UNKNOWN. | Reproducible results and accepted/rejected variants identical or discrepancies explained; symbolic bound and measured finite tightness. |
| P2 | InVeil FLASH source and proven obligations | Replay upstream safety/liveness; separate NAK/retirement from actual success; introduce explicit bounded service only as a named model refinement; attempt same tagged response bounds through both certificate and Lean/SMT monitor proof. | Upstream replay status, precise fairness, source correspondence, manual proof/agent effort, symbolic bounds or explicit failure. |
| P3 | vCXLGen one exported small hierarchical controller | Run published finite extended-liveness predicate on original model; tag requests and compare fair universal response; quantify service under isolated bounded schedule; try guard edit/resource objective. | Both original and new guarantees reported on identified source, support for compositional extraction rather than only internal templates. |
| P4 | McMillan Apple/Ivy; LVR; Coachman; Ditty | Choose a shared reduced model and precisely match property, scheduler and elapsed-time unit; re-express quantitative proof rather than assuming absent functionality. | Closest-theorem analysis and at least one controlled external quantitative baseline; explicitly list unsupported scope. |

For each row, record source revision, license, tool revision, model semantics and supported subset, enabled action/fairness contract, exact endpoint, size domain, bound unit, all manual annotations and prompts, proof-checker/trust chain, wall time/memory and machine, external API cost if any, candidate count, accepted properties, resource bound, finite exact vs symbolic sufficient bound, and failure/UNKNOWN counts. No equal footing means no comparative speedup or expressiveness claim. Original author numbers may be retained in the literature table with scope and hardware caveat.

For CAV tool-paper framing, see the official [CAV 2027 call](https://conferences.i-cav.org/2027/cfp/): tool papers describe a new tool or new version with broad utility, and need not present novel research, but the current call expects citations to refereed work supporting correctness and utility. Artifact submission and successful artifact evaluation are mandatory unless an explicit exemption is granted. This expectation matters for a first paper: tool-track eligibility/fit should not be presumed simply because the work is implemented. A regular paper supported by a new result may be a better fit if the necessary refereed basis is not established. Deadlines and exemptions should be checked directly in the call. The strongest submission will demonstrate a new capability/use case compared to nearest tools, not merely many UNSAT queries or the absence of a particular comparator metric. Candidate positioning: *a protocol design gate for resource-constrained, parameterized bounded progress*, not *the first verified complete cache protocol*.

### 9.5 Research/search provenance, status and maintenance

- Date: 22 December 2026 (IST). Broader queries covered combinations of cache/coherence synthesis, protocol completion, hierarchical compositional liveness, FLASH liveness, parameterized cache verification, formal protocol agents, quantitative progress/reliance, CXL and industrial verification. Searched academic papers, proceedings, author PDFs, archives and public code, including new December 2026 work. Important gaps versus the prior survey were recent agentic proof systems, vCXLGen, same-source parameterized safety proof and protocol sketch synthesis, plus tool-level proof transfer and synthesis-vs-verification distinctions.
- Evidence levels: InVeil FLASH Lean source declarations independently fetched/inspected, paper + code for the primary comparator; AutoCMP paper/Table 2, shared source provenance recorded by C24; vCXLGen §§8–9 and artifact record; Alur/Scythe paper evaluations, publications and artifacts; architecture generators' reported validation sections; more peripheral tool claims based on cited abstracts/project pages where noted. This is targeted source-backed literature research, not exhaustive bibliometrics or replication.
- All new benchmark numbers above are author-reported unless explicitly attributed to C24/C25's existing reproduction. No new solver runs, external tool builds, proof replay, or experiments were performed in this literature-only update. No changes to models, scheduler, proof formulas, or verification implementation. Extend this section after matched artifact runs with exact source revisions, outcomes and any contradictions, rather than deleting inconvenient prior art.

## 10. Post-Hemiola compositional verification and the frozen C26–C28 result (31 December 2026)

This dated revision supersedes the older statements about the maturity of our proof in §§1–9, but retains those sections as historical research notes. It adds two especially relevant 2026 papers and compares their actual proof scopes, not their titles. The proof evidence for this comparison is pinned to [the frozen proof revision](https://github.com/wachub/cache-coherence-proof-reuse/blob/3f94860eecb2577645654b9204a5e3bb015dd5b9/docs/FROZEN_BOUNDED_PROGRESS.md), rather than assuming that every branch already incorporates C26–C28. No new proof or tool execution is claimed in this literature update.

### 10.1 Direct methodological follow-on: compositional MI/SI proofs (CPP 2026)

Martina Camaioni, Yann Herklotz, Tz-Ching Yu and Thomas Bourgeat, **Towards Composable Proofs of Cache Coherence Protocols**, CPP 2026. [DOI: 10.1145/3779031.3779106](https://doi.org/10.1145/3779031.3779106); [author manuscript](https://vca.epfl.ch/papers/cpp26_tcp.pdf); [Lean artifact, deposited December 2025](https://zenodo.org/records/17805558). This is independent follow-on research that explicitly compares against Hemiola, not a new version of Hemiola.

- The important improvement is proof decomposition: prove the MI and SI subprotocols refine a sequential specification separately (single-line MI in Theorem 3.2; analogous SI), and prove the composed MSI refines an appropriately relaxed MI+SI model (Theorem 4.1). Theorem 4.2 establishes refinement of the combined model from the two subprotocol refinements. Composition tracks which relaxed world is active and permits switching; it is not an unrestricted parallel-composition theorem for arbitrary protocols.
- Their Lean 4 proofs use local invariants, with abstract nondeterminism hiding internal coordination. Section 7 contrasts this with Hemiola's roughly fifty nonlocal trace invariants (their count/characterization, not a normalized verification-effort metric). The paper reports concise local child–parent and memory invariants. This is substantial prior art against claiming that local compositional invariant proof or scalable MSI safety is itself novel.
- Section 5 develops a second composition layer for multiple lines: MIdup refines a duplicated sequential model (Theorem 5.1), MImult refines MIdup (Theorem 5.2), and ordered observations yield sequential specification refinement. Crucial scope restriction: the demonstrated mechanically verified multi-line result is for **MI**, with equal parent and child capacities in the reported development (§6.1), not general multi-line MSI/MESI/MOESI with arbitrary cache capacity relationships. The single-line MSI proof is parameterized in the number of children; do not confuse this single-parent setting with Hemiola's arbitrary tree of caches.
- The authors report 9,228 Lean lines excluding blank lines/comments and a manual translation to synthesizable Bluespec (approximately three person-days); a hardware evaluation uses two 64 KiB L1s and one 64 KiB L2. Single-flight and multiple-flight testing are useful implementation evidence, not mechanically verified compiler correspondence. The hardware test configuration is not the cardinality of the parameterized proof.
- **Progress boundary:** §6 explicitly excludes liveness from the formal proof; MESI/MOESI extensions are future work in §8. Neither absence of a formal liveness proof nor empirical hardware success establishes a bug. No parametric worst-case retirement/response time theorem is given by the stated safety refinements.

Comparison: EPFL's external trace refinement and kernel-checked decomposition are stronger than our integrated invariant induction in those respective dimensions. Our C28 result answers a different question: a finite deadline for head retirement or trap and for admitted-store publication on all legal initialized maximal traces of a frozen operational controller. A matching liveness experiment on the EPFL MI/MSI model, with an explicit scheduler and queue semantics, would be much more persuasive than comparing invariant counts.

### 10.2 New heterogeneous-coherence foundation (PLDI 2026)

Zhang, Goens, Sorin and Nagarajan, **A Formally Verified Foundation for Compositional Heterogeneous Coherence**, PLDI 2026. [DOI: 10.1145/3808350](https://doi.org/10.1145/3808350); [author manuscript](https://goens.org/publications/pldi26.pdf).

- Theorem 6.1 is a reusable Lean theorem lifting heterogeneous SWMR (single-writer/multiple-reader) and RCC (relaxed consistency coherence) cluster abstractions coupled through a SWMR interconnect into a compound memory-consistency model. Synchronous propagation and the abstraction/event-ordering axioms matter. The result concerns the supported multi-copy-atomic models; it is not unrestricted non-MCA, global RC, or nested intra-cluster scope support.
- The paper reports a roughly 26,000-line Lean development (§6.5). Its case studies (§7) use finite Murphi checks for the abstract axioms on CXL.cache (a subset, three caches/one address) and RCC-O (two caches/two addresses), fourteen axioms each. The mapping between Murphi and Lean abstractions is manual. The generic theorem is mechanized; concrete-model checking and the correspondence interface are a separate trust boundary. A fixed-size case check is not itself a parameterized concrete implementation proof; nor should those finite checks be mistaken for the scope of the generic theorem.
- **Progress boundary:** §3.2 explicitly focuses on safety, excluding deadlock-freedom and liveness. It does not supply a bound on architectural instruction completion. The important comparison is its genuinely reusable kernel-checked composition theorem, not a contest between raw numbers of solver obligations.

Comparison: this work is strong prior art for mechanized protocol/consistency composition and heterogeneous abstractions. C26–C28 do not establish such general heterogeneous trace refinement. Conversely, the new heterogeneous foundation does not establish our particular end-to-end quantitative progress property. The paper is also a useful example of explicitly declaring the trusted source-to-abstraction interface instead of treating a generic theorem as proof of arbitrary implementations.

### 10.3 Evidence-aligned comparison after C26–C28

| Work | Parameterization and architecture | Mechanized or checked guarantee | Progress scope and proof boundary |
|---|---|---|---|
| Hemiola (CAV 2022; see §9) | Parameterized tree-shaped cache hierarchy, hierarchical MSI/MESI examples | Coq DSL/rule discipline and serializability/trace safety; one-line formal model | No end-to-end formal liveness or parametric latency result; empirical generated hardware is distinct from verified translation |
| Camaioni et al. (CPP 2026) | Single-parent, parameterized single-line MSI; multi-line MI with the stated cache-capacity restriction | Lean sequential trace refinement via MI/SI and line decomposition | Liveness outside the formal proof |
| Zhang et al. (PLDI 2026) | Generic heterogeneous SWMR/RCC cluster abstraction, finite CXL.cache/RCC-O case checks | Lean compound-consistency theorem conditional on abstraction axioms; Murphi finite premise checks and manual bridge | Explicitly no deadlock-freedom or liveness |
| McMillan (CAV 2024) | Parameterized industrial memory-system liveness case study | Relational-ranking liveness proof under stated justice assumptions | Eventual response; not the same quantified deadline theorem |
| Ditty (DATE 2023) | Predictable real-time directory protocol | Analytic worst-case coherence-request latency under explicit service assumptions | Strong quantitative competitor; request latency and architecture/service model differ |
| Performal (PLDI 2023) | Symbolic latency reasoning for distributed programs | Symbolic bound conditional on the existence of a response | Independent termination/liveness premise required |
| This repository, C26–C28 | Frozen integrated version-token architecture, symbolic core/line/backing-level/buffer/capacity and other legal dimensions | Source-bound invariant induction, constructive successor coverage, SMT-checked rank/interval and closure premises with mathematical trace composition | Uniform bounded architectural-head response; admitted-store publication; no separate external fairness oracle; no independent kernel-checked complete theorem or physical cycle bound |

**Exact current project result.** C26 establishes the integrated invariant (11 families, 87 labelled cases, with decomposition and recorded solver evidence). C27 supplies a legal successor for each admissible unseen actor, including legal idle ticks, closing the constructive no-stuck-state argument for initialized invariant states; a successor theorem alone is not starvation freedom. C28 composes bounded rounds, interval lemmas and response measures into the following source-bound result for the unchanged frozen model:

- Let N be the number of cores, L the number of lines, D the number of shared backing levels, Q the store-buffer capacity and K the PSO bypass cap, using the exact parameter definitions and admissibility constraints of the frozen proof. Define T = N + L + NL + LD, B = 8N + 13, H = (Q+3)B + 17Q + 75, U = 24N + 110 and V = Q(K+1)U.
- From a nonhalted observation, the architectural head retires or synchronously traps within H·T abstract actor ticks on every maximal legal initialized execution. An accepted live store achieves coherent publication for its own ticket/address/payload within V·T ticks, with the stated guarantee surviving halt. The enqueue-capable head bound is (H+V)·T.
- The internal scheduler's bounded-round mask and the actual legal step relation are part of the frozen design; the proof does not quantify over arbitrary replacement schedulers or unbounded adversarial environment delays. There is no separate external fairness oracle. The bounds count abstract actor ticks, not RTL cycles, nanoseconds or fabric service times.
- C28 records 2,492 primary proof obligations (2,475 directly UNSAT and 17 discharged by explicit decomposition), 29 resolution/bridge checks and 19 scalar/ghost induction checks with Z3 4.13.3.0; no uncovered response premise is reported. These are recorded results, not new runs in this note. The finite and temporal assembly is mathematical; the generic Lean library does not independently recheck every SMT premise or yield a complete kernel-checked end-to-end theorem.
- The model includes finite direct-mapped L1s, version-token data, resident shared backing levels, single outstanding command/core, speculative reads and operational TSO/PSO behavior subject to the frozen constraints. It is not a verified arbitrary cache tree, unrestricted speculative stores, speculative execution generally, a full end-to-end ISA trace-refinement proof, RTL timing proof, or proof of all the historical fixed-core controllers. Separate VM/TBE and historical experiments must not be merged into this theorem by implication.

For definitions, admissible parameter domains, exact endpoints, proof obligations, and reproduction commands, use the [pinned bounded-progress proof](https://github.com/wachub/cache-coherence-proof-reuse/blob/3f94860eecb2577645654b9204a5e3bb015dd5b9/docs/FROZEN_BOUNDED_PROGRESS.md). No cross-paper solver-count comparison is meaningful without comparable proof decomposition, semantics and task.

### 10.4 Revised novelty test and experimental implications

The new papers further reduce the plausibility of claiming novelty for compositional safety, locally reasoned invariants, arbitrary-core proofs, or mechanized memory consistency alone. They also show that published proof methodologies can be evaluated at a sharply defined abstraction boundary. The defensible candidate remains **source-linked, actor-labelled quantitative progress certificate checking and composition for a resource-bounded parameterized architecture, including constructive scheduler progress and a precise architectural response endpoint**. C26–C28 now provide a substantial witness of that capability, but neither the number of solver obligations nor the existence of one frozen model establishes general certificate discovery, superior automation or first-in-literature status.

For a concrete evaluation without modifying the frozen architecture:

1. Match one independently authored MI/MSI or German directory model to an explicitly declared bounded-round scheduler, preserve its external safety observations, and compare both the exact property and all additional assumptions. EPFL's artifact is now a high-priority safety comparator. Prove/check the original source-to-scheduled-model correspondence or state it as a limitation; do not count the added scheduler as an achievement of the external protocol.
2. Compare against the existing C24/C25 reproduction, qualitative relational ranks (McMillan/Coachman/LVR), quantitative coherence request bounds (Ditty), and response-latency checks (Performal) with identical cost units and endpoints where possible. Record models, parameters, proof annotations, translation work, solver time, failures and bound looseness. No superiority claim follows from an unmatched case study.
3. Use small-instance exact worst-case exploration and injected genuine blocked-service/starvation defects to validate the reported certificates. Report whether the safety comparators detect the defect, whether a liveness-only result passes, and whether the quantitative check rejects it. Keep the arbitrary-N theorem distinct from empirical bounded instances.
4. Treat independent replay/kernel checking, reusable composition across independently authored models, and proof/certificate extraction beyond hand-specified invariants as open validation tasks, not completed CAV contributions. PLDI 2026 is an instructive standard for a generic mechanized composition theorem with an explicit implementation-interface trust boundary.

**Search and evidence status:** primary papers, theorem statements, limitation sections, and the CPP artifact record were consulted on 31 December 2026 (IST). Published evaluations are author-reported; neither artifact has been built here. This is an additive targeted update, not an exhaustive systematic survey or a claim that no other prior work proves bounded progress. Frozen source, scheduler, proof formulas, and existing results have not been modified.
