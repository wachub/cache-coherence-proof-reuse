# Literature survey: parameterized progress and bounded response for cache coherence

**Date:** 2026-12-20 (IST)  
**Purpose:** targeted prior-art audit for a possible CAV 2027 submission.  
**Scope:** qualitative and quantitative progress for distributed coherence controllers, SMT-based verification and synthesis, resource interference, and quantitative composition. This is a working research note, not an exhaustive systematic review or a claim of priority. No new protocol implementation, SMT query or experiment was executed for this note. The repository descriptions below are based on existing documentation and recorded evidence, not a fresh independent source/proof audit.

See the [chronological record](RESEARCH_RECORD.md), [candidate ledger](RESEARCH_CONTRIBUTIONS.md), [verification techniques](VERIFICATION_TECHNIQUES.md), and [mathematical proof foundation](MATHEMATICAL_RIGOUR.md). SAT/SMT remains the primary method.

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
