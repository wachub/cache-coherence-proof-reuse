# Phase-selective composition of bounded progress through hierarchical service contracts

**Date:** 2026-12-20 IST  
**Candidate C23:** phase-selective latency composition with reset budgets and hierarchical arbitration.  
**Source baseline:** bfc63d104ceab13bda3cd25e9a76673db1675378.  
**Status:** mathematical composition theorems, symbolic source-contract and scheduler-wrapper checks, and initialized source traces. The actual main controller, its original scheduler and proof code are unchanged. The new wrapper is a separate research schedule over the existing symbolic version-token source.  
**Paper:** [CAV WIP](../../docs/CAV_BOUNDED_PROGRESS_WIP.md); builds on [C21](../target_sliced_progress/RESEARCH_NOTE.md) and [C22](../source_progress_extraction/RESEARCH_NOTE.md).

## 1. Problem: asynchronous local service, not a global round

Previously the source progress proof linked all logical actors to one complete round or charged a common-clock reset. That is a useful special case but does not give the desired mathematical interface to differently scheduled shared resources. We want to combine local bounded service of directory, network and CPU actors even when their windows are unequal, overlap, begin at arbitrary times and do not form a common global round.

The contribution here is a weighted phase/event composition theorem: local protocol/dependency contracts determine which service windows matter in each phase; local arbitration proofs discharge those windows; cumulative budgets pay for phase restarts. The method does not assume global response in an arbitration rely. The ingredients are established finite-path, amortized and round-robin arguments; novelty relative to quantitative rely-guarantee and predictable coherence work remains to be established.

## 2. Interface and finite-block service lemma

Fix legal parameters and an accepted target request q. Consider unit elapsed ticks, including idle ticks and unrelated work. Pending identity persists until the matching response. No finite maximal pending execution is allowed. Every pending state carries a finite phase p in a finite, parameter-dependent phase set P (a phase can be a tuple of local control states). Let Need(s) be a finite nonempty subset of the actor universe. The specification must prove coverage; a deadlocked state with no useful actor does not satisfy it.

An elapsed-tick service contract S(a,W_a) says: if an actor a is needed at the start of each of W_a consecutive pending ticks and the target has not responded earlier, at least one of those ticks selects a. Here W_a≥1 is an integer, and service selection is an actual actor-labelled transition. The start of the interval can be any tick. This is not a consequence of qualitative fairness; it needs a separate scheduler/service proof, or an explicit undischarged rely assumption. In an enabled-skipping architecture, need must imply scheduler eligibility throughout such an interval. In a fixed slot schedule all actors can act or legally idle; selection itself is guaranteed.

Distinguish three types of boundary transitions while q is pending:

- response (the actual matching event);
- normal phase edge p→p' without charged events;
- charged boundary (an actual prefix event increment Δx≠0, possibly staying in the same phase).

All other transitions are *flat* (same phase, no charge, no response). On flat transitions require Need(s')⊆Need(s), and if the selected actor was needed, it is absent from Need(s'). These are source-specific one-step facts, not a global progress assumption. For each p, let K_p contain every actor that can be needed at phase p. Put w_p=max_{a∈K_p} W_a. It suffices to supply any valid upper bound w_p. Uniform actor windows are not required.

**Lemma 1 (phase-local residence).** Every maximal flat block, including its following boundary tick, ends within w_p ticks after the block starts. The block may start at any pending state in phase p, rather than at a scheduler round boundary.

**Proof.** Suppose the first w_p ticks are flat and the target is still pending. By coverage choose a needed actor in the last state. By no-new-Need that identity was needed in every earlier state in the block. Its service contract forces selection within the first W_a≤w_p ticks; selected discharge and no-new-Need imply it cannot be needed in the last state. Contradiction. Totality ensures there is a next tick until the response, and a shorter block has already reached a boundary. ∎

The lemma does not assert that all actors globally run within w_p; only actors that can be needed at that phase are relevant, and disappearance of a need without selection is permitted. The clock is elapsed time, not event count. A protocol that changes useful actors indefinitely at a flat phase violates the no-new-Need premise; this cannot be silently handled by fairness.

## 3. Phase-selective composition theorem

Let G be a finite graph of allowed normal (uncharged) phase edges. Suppose a nonnegative phase cost C:P→ℝ satisfies

    C(p) ≥ w_p
    C(p) ≥ w_p + C(p')       for every normal edge p→p'.

For an acyclic graph, compute the minimal such cost by weighted longest path:

    C(p) = w_p + max({ C(p') : p→p' } ∪ {0}).

When G contains a positive-cost directed cycle, these inequalities cannot hold on that graph. This rejects an abstraction, not necessarily the source: refine phases or charge the cycle's actual reset events.

Let x∈ℕ^m count cumulative charged events since observation, x_initial=0. A locally justified prefix ledger obeys z=b+Ax−x≥0, b≥0, A≥0. Choose g≥0 such that for every charged boundary from p to p' the actual event increment Δx≥0 obeys

    w_p + C(p') − C(p) ≤ gᵀΔx.

Thus an event pays for the extra weighted residence/debt, including the boundary tick. For a single event e on that edge, a sufficient fixed coefficient is max(0,w_p+C(p')−C(p)). Simultaneous events may pay jointly. Off-phase activity that does not incur new relevant need or a phase reset can remain uncharged; its elapsed ticks still count toward the service windows. Assume λ≥0 with λ≥g+Aᵀλ (C21's dual).

**Theorem 2 (weighted phase and budget composition).** Under the above interfaces, the target responds within

    B = floor(C(p_initial) + λᵀ b)

ticks. This holds for arbitrary parameters provided every local contract and cost/dual inequality is symbolic in them; the method does not require a bound on all system activity.

**Proof.** At a block start let F=C(p)+λᵀz. If the next boundary is normal, Lemma 1 gives elapsed cost t≤w_p≤C(p)−C(p'); ledger unchanged (Δx=0), so t+F'≤F. On a charged boundary the ledger increment yields λᵀz'≤λᵀz−gᵀΔx, and the charged edge inequality gives t+F'≤F. If it responds, t≤w_p≤C(p)≤F. The initial potential is C(p_initial)+λᵀb. All nonterminal blocks have positive integer length, and F≥1 at every pending block start. Hence infinitely many nonterminal blocks contradict telescoping; a never-ending single block contradicts Lemma 1, and a finite terminal pending execution contradicts totality. The finite elapsed response time is at most the initial potential and is integer, giving the stated floor. ∎

A valid dual may be obtained by target slicing (C21); the new local charges depend on *edge-specific latency*, not a common largest deadline. Theorem 2 differs from C22's one-tick common-clock potential in that no globally synchronized visit masks or per-tick shared countdown are used. Standard weighted path/credit algebra is not claimed as new mathematics in isolation. The research opportunity is the interface/validated decomposition into coherence phases and source-derived service contracts. A weighted bound can be reconstructed after a resource-policy modification without re-proving unchanged coherence phase contracts if their actor/identity/cost correspondence is re-established.

## 4. Service composition theorem for shared arbitration

Consider a tree of shared arbitration resources with finite nonempty child sets. A root invocation occurs within every W_root consecutive ticks while the relevant leaf remains eligible. A node invoked once chooses one eligible child by cyclic minimum distance from its local pointer and advances the pointer to the position after the chosen child; it may idle only if no child is eligible. A child is eligible whenever it has an eligible descendant. An invocation descends atomically to a leaf service; additional queued/pipelined latencies would need separate contracts. All local pointers are valid initially and preserved. For fixed-slot policies treat all children/leaves as eligible (a leaf may select a legal idle). Suppose the target leaf is continuously eligible; other eligibility can change arbitrarily.

**Lemma 3 (persistent-child progress).** A node with m children selects a continuously eligible child within at most m invocations of that node. If it chooses another child, the chosen cyclic distance is strictly less than the target distance (unique order); advancing past that competitor strictly reduces the target distance. Initial distance is ≤m−1. No idle is allowed while the target is eligible. Thus in at most m invocations it selects the target, regardless of newly eligible competitors. The local distance inequality is checked symbolically in the experiment.

**Theorem 4 (hierarchical service composition).** For a leaf a with root-to-leaf internal fanouts m_1,...,m_d, its persistent-eligibility service window is

    W_a = W_root · ∏_{j=1}^d m_j.

Proof by induction on tree depth: a continuously eligible leaf keeps every ancestor child on its path eligible. Root opportunities arrive in at most W_root ticks; Lemma 3 ensures a selection of the first path child within m_1 opportunities, hence m_1 W_root ticks. Apply the same argument to the next node's now-bounded invocations and continue down the path. The interval starts at an arbitrary tick with the required persistence, not at a global cycle boundary. ∎

A service contract obtained from Theorem 4 implies S(a,W_a) when Need implies persistent eligibility. The multiplication is of locally justified invocation gaps; circular arbitration assumptions are not discharged by it. The scheduler theorem assumes a fixed finite tree and advancement despite intervening traffic. Retrying a failed leaf without advancing, blocking invocations, dynamic ownership or independently queued links require proof of progress or a budget for the extra stalls. A bare fairness assumption or nominal throughput does not establish these bounds.

## 5. Actual source specialization: unequal directory/network/CPU windows

Use unchanged symbolic version-token multiline source tools/parameterized_multiline.py (global_rule) and its C22 actor-labelled bridge to parameterized_progress.py. In the research wrapper, a single root role pointer rotates directory/network/CPU. The directory pointer rotates L lines, the receiver branch rotates L lines and on each visited line advances its own core pointer among N receiver actors, and the CPU pointer rotates N shared CPUs. A selected actor executes a legal existing source rule or legal source idle. Thus a single source transition is serialized per wrapper tick. All actors are fixed-slot eligible; the source choice-totality conditions (plus existing constructive guarded assignments and explicit actor frames) prove the selected slot can take a legal transition. The new wrapper changes scheduling only inside the research experiment, not the original model. The source controller still uses bulk acknowledgement macros and version tokens; no RTL, link latency or physical cycles are claimed.

Theorem 4 supplies local windows:

    W_D = 3L,   W_N = 3LN,   W_C = 3N.

For this specific wrapper we also SMT-prove exact countdown/refresh for arbitrary observed leaf. If d_r is cyclic distance of the root role, d_l line distance, d_c that line's receiver pointer distance, then the network deadline is 1+d_r+3(d_l+L d_c); analogous directory/CPU formulas omit the extra dimension. It is in [1,W_N], is 1 exactly on selection, decreases by one otherwise, and resets to W_N on selection. These properties are checked on actual pointer assignments with symbolic N,L. The original direct array/nonlinear range query returned UNKNOWN (12s); split into local root/line/core distance range and scalar multiplication/addition obligations, all UNSAT. The direct unknown remains recorded in initial_attempt.json; the proof uses the decomposed gates, not an assumption or retry with smaller N.

Source phase contract: Q is existing RR queue credit (0 if not queued, otherwise 1+cyclic distance); stage labels are 0..7, all 16 control transition families checked. At equal Q, phase changes only along C22's discovered edges (now explicitly verified for symbolic N):

    7→6, 7→5, 6→5, 5→4, 4→3, 3→2, 2→1, 1→0.

Only directory actors can be needed in phases 0,1,4,5,6; only receiver actors in 7,3; only CPU in 2. Coverage, no-new-Need and selected discharge at unchanged Q and phase, matching departure, Q nonincrease and Q-drop edges 0→4 or 0→7 all freshly checked. Set charge event to a strict Q drop. Since Q'≤Q and each charged drop is at least 1, z=Q_initial−x≥Q≥0, with initial b=Q_initial and A=0. The charged event may start a new transaction, so C(0)=W_D and new cost ≤C_max=C(7). Weighted longest path gives

    C_max = 5 W_D + 2 W_N + W_C.

Use g=λ=C_max. Theorem 2 yields the request bound

    B ≤ Q_initial C_max + C(p_initial).

This is a local-to-global compositional theorem on actual symbolic source control under a separately discharged shared-role scheduler. The source clock from C22 is not reused; the phase/identity/refinement/totality facts are applicable because the wrapper is a restriction of actual source transitions, with fresh actor-schedule coverage/bridge checks. C22's exact source hashes and 265 source gate outcomes were verified against the archived manifest; its clock-specific old-round conclusions are not imported into this scheduler proof. No full integrated processor or new CI run is asserted.

### Terminal-specific refinement (one fewer competitor traversal)

At Q=0, a pending target is active and its source phase is 3..7; this is freshly checked for arbitrary N. It never becomes queued before the matching grant, by Q nonincrease. Restrict the active phase graph to these labels. Its terminal cost A(p) is the weighted longest path ending at phase 3 (matching grant); maximum

    A_max = 3 W_D + 2 W_N.

For Q≥1, define V(Q,p)=(Q−1) C_max+C(p)+A_max, and for Q=0, V=A(p). Normal edges respect V decrease by w_p; a Q-drop reset while still queued uses at least one C_max and a final reset to Q=0 can use A_max to pay for the remaining active transaction. Source reset edges start at 0; C(0)=W_D, so in both cases V−V'≥W_D. At active phase 3 a matching grant costs at most W_N≤A(3). All nonterminal edges and terminal block obey Lemma 1. The proof can equivalently split the reset budget into competitor and final admissions; scalar reset inequalities are separately checked.

Therefore, under this schedule and actual source premises,

    B ≤ N C_max + A_max
      = N(15L+6LN+3N) + 9L+6LN.

This is a **grant** bound, not architectural issue/completion or end-to-end instruction retirement. An accepted coherence request is the target; frontend, admission, eviction, OS and atomic lock success require separate contracts.

## 6. Matched analytical comparison (same scheduler, same phase/terminal cut)

Compare with using a uniform bound W_max=max(W_D,W_N,W_C) for every phase; that method gives (8N+5)W_max with the same queued/active split. Neither comparison is a measured hardware latency or an external algorithm baseline. The preceding common-round controller uses a different schedule; do not compare its ticks as if the schedulers were identical.

| N,L | W_D,W_N,W_C | Uniform phase windows | Phase-selective bound |
|---|---|---:|---:|
| 2,1 | 3,6,6 | 126 | 87 |
| 4,2 | 6,24,12 | 888 | 426 |
| 4,4 | 12,48,12 | 1776 | 804 |
| 16,4 | 12,192,48 | 25536 | 8292 |

For N=4,L=2, maximum-window charging gives 888 ticks, whereas phase-specific charges yield 426 ticks (about 52.0% lower on the same mathematical semantics). The formulas are conservative and may not be reachable; the graph abstraction allows paths and resets that may be chronologically impossible. The finite tests below validate scheduler recurrences, not exact worst-case cache response time. The weighted-path interface is useful even when actual window values change without changing protocol transitions.

## 7. Evidence and negative controls

Run:

    python3 research/phase_service_composition/check.py --output-dir /tmp/c23 --timeout-ms 12000

Requires Python 3 and libz3.so.4. The script validates the exact unchanged C22 source hashes and recorded 265 expected outcomes; for new source versions rerun source_gates.py from the C22 experiment and pass --source-gates matching_report.json. This is source-evidence reuse, not independent UNSAT proof-object replay. All new source-phase, wrapper and arithmetic obligations are freshly generated, with complete input formulas, output statuses, query hashes and selected SAT witnesses emitted. The research wrapper does not replace the original source scheduler.

Actual final run (Python 3.12.16, Z3 4.13.3.0): 199 checks, 194 expected UNSAT and 5 expected SAT, zero unresolved UNKNOWN. Breakdown: 100 phase, 19 schedule, 55 source-wrapper/choice, 1 persistent-child RR, 1 mutation, 20 arithmetic, 3 initialized traces. Earlier iteration's direct nonlinear range query gave UNKNOWN; no claim made from that attempt; decomposition produced final proof obligations.

Finite scheduler exhaustive checks: N,L each 1..3, every valid pointer combination, 3,120 clock states over nine configurations and 42,396 actor/state deadline checks. All matched recurrences and exact window maxima. This is exhaustive for finite *clock* states, not for source protocol states.

Positive, initialized SMT source traces under actual wrapper:

- N=2,L=1: core 1 issues/asks and receives its exclusive-read grant; subsequently completes and releases (19 ticks).
- N=2,L=2: core 0 line 0 and core 1 line 1 contend for shared role scheduling, both read/receive grants and complete/release (31 ticks).

Negative control: freeze the per-line network child pointer rather than rotating it, preserving the root and other pointers. An SMT arithmetic witness violates the network countdown. More strongly, at N=2,L=1 the actual version-token source plus this *isolated* broken scheduler reaches an initialized lasso: core 1 issues, asks, starts, then the directory creates a grant message for core 1, but the network only selects core 0. At tick 18 the full source state and scheduler state begin a six-tick cycle (tick 24 exactly equal), including directory/network/CPU visits, persistent pending and grant-to-core-1 bits. The original source protocol transitions are unchanged; this is a scheduler mutant demonstrating why independently discharged service is necessary, not a discovered bug in the main protocol. This is a reachable starvation example, not just a local SAT invariant violation.

## 8. Practical value and research positioning

This is a better response to the original mathematical objective than pursuing certificate automation alone. We now have a local phase-residence theorem, a weighted graph/credit theorem for global bounded response, and a separate local arbitration-tree theorem that discharges service windows, with an actual source specialization and a matched analytical comparison.

No novelty claim is warranted based on weighted paths, RR or the algebra alone. Directly compare with parameterized liveness (Fang et al.), Coachman quantitative rely-guarantee, temporal hardware certificates, service curves/scheduling, McMillan and DISCO/Ditty, as scoped in the [prior-art audit](../../docs/COMPOSITIONAL_PROGRESS_NOVELTY_AUDIT.md). Especially evaluate whether their existing techniques already compose unequal per-resource windows and target-prefix interference in the same model. The new wrapper is a single logical source-affiliated experiment, not an independent external protocol or real hardware port. Network queue flow-control, finite buffers, retries and actual message scheduling still need source-specific service discharge. Real clock cost of bulk-ack macros is not bounded by these abstract ticks.

Next discriminating step: extend the interface to **variable-duration service and cross-resource backpressure** where a continuously needed actor can be temporarily ineligible (credit unavailable). Derive a locally checked eligibility-debt budget rather than assuming service; apply to an isolated actual shared credit/queue path and independently sourced benchmark. Compare source-faithful service composition, matched monitor and quantitative rely-guarantee; quantify bounds, annotations and proof effort. Retain mathematical theorem as paper centerpiece and extraction/checking tools as applicability evidence. No changes to original protocol or proofs.
