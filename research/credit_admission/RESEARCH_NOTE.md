# Credit admission under contention: quantitative composition, exact bounds, and dependency contracts

Research-only continuation of the obligation-debt laboratory. No main processor, protocol, main verification suite or Lean changes. The distinction is admission to a finite resource pool versus completion of an already admitted transaction. All durations count abstract ticks, not hardware cycles.

## 1. Contract and endpoint conventions

At state time 0, fix a persistent target in a FIFO admission queue, position k>=1 including itself. Later arrivals join behind it. There are T>=1 interchangeable resource slots. Each initially occupied slot is released by state time H>=1. An allocation consumes one free slot and the oldest waiting request; the allocated slot is released within H subsequent ticks measured from the post-allocation state. This H covers the ENTIRE reservation/active lifetime, including any credit waiting before issue. A released slot stays free until the next allocation; no untracked consumer may take it. Allocator service: from any state with a pending head and a free slot, if this enabling condition persists, an admission occurs within A>=1 transitions. At most one admission per tick. All these contracts apply jointly under the same legal executions, including concurrent release and allocator activity. Queue persistence, resource identity and conservation are separate premises. Infinite legal continuation (or appropriate totality until response) is required. No fairness of credit distribution is inferred merely from credit conservation.

Let t_i be the state time immediately after admission of the ith request initially in front of or equal to the target. t_0=0. Once k is admitted we stop counting. Thus t_k<=B means the target allocation event occurs at offset <B, matching the endpoint convention of the earlier laboratory.

## 2. The capacity-aware theorem

For 1<=i<=T, after time max(t_{i-1},H), all initially occupied slots have been released at least once, and at most i-1 new admissions have occurred. If the ith admission has not already happened, at least one slot is free. For i>T, use time max(t_{i-1},t_{i-T}+H). All initially occupied slots and all allocations through i-T have released by this time. There have been at most T-1 later allocations if the ith admission has not occurred. Consequently at least one slot is free, and the oldest persistent request obtains it within A ticks. Induction establishes existence of each admission and the bounds:

    B_j=0 for j<=0
    B_i=max(B_{i-1},B_{i-T}+H)+A for i>=1.

The recurrence gives the closed form

    B_k = H+k*A+floor((k-1)/T)*max(0,H-(T-1)*A).

Proof: for 1<=k<=T, B_k=H+k*A. Let delta=max(0,H-(T-1)*A) and j=floor((k-1)/T). For k>T, floor((k-T-1)/T)=j-1; the release branch is H+k*A+j*delta+H-(T-1)*A-delta, at most B_k. The allocator branch is H+k*A+floor((k-2)/T)*delta, also at most B_k. If delta>0 and j increases at k, the release branch equals B_k; otherwise the allocator branch equals it (if delta=0, always). Hence the recurrence is an equality for its upper-bound sequence.

**Tightness for the abstract contract.** Fill every slot initially and release them all at H. Always delay allocation by exactly A continuously enabled ticks. Allocate slots in cyclic order; release each exactly H ticks after its allocation. After the first T admissions, the earliest release among the T last occupied slots is the slot used by admission i-T. If already free, the allocator can start immediately after the last admission; otherwise it waits for this release. Thus admission times satisfy the displayed recurrence with equality. This is a worst case over the idealized contract, not a claim that any current hardware controller realizes that schedule.

Special cases:
- T=1: B_k=k(H+A).
- T>=k: B_k=H+kA.
- H<=(T-1)A: the allocator is the long-run bottleneck, so B_k=H+kA regardless of k.
- Otherwise the asymptotic bound per admission tends to (H+A)/T. In general it tends to max(A,(H+A)/T).

Example H=12, A=2, k=16:

| T | Worst-case bound (ticks) |
|---:|---:|
| 1 | 224 |
| 2 | 114 |
| 4 | 62 |
| 8 | 44 |

The asymptotic expression is about this modeled upper-bound sequence, not measured throughput. The maximum includes A in the resource cycle because the allocator can wait A ticks even after a release.

## 3. What happens without FIFO? Bounded bypass and controlled churn

A single slot can circulate indefinitely: a younger competitor takes it, releases it, then takes it again. A persistent target remains waiting throughout, although allocation and release continue within their respective deadlines. This is not deadlock; it is starvation. The model includes an explicit two-state recurring witness. It is an abstract counterexample to the weakened contract, not a cache bug.

For a target, let q be the number of older unadmitted requests and c a nonnegative bypass credit. Require q never increase, and all non-target admissions either remove >=1 predecessor or consume >=1 credit while q is unchanged. Permit replenishment on predecessor removal only, with c'<=c+K(q-q') and fixed K>=0. Then F=(K+1)q+c decreases by at least one per non-target admission. Consequently target admission happens by grant F_initial+1, conditional on persistent enablement when any free slot exists, admission progress and the same release bound. The capacity-aware theorem applies with k replaced by F_initial+1: its counting proof relies only on there being a bounded number of intervening admissions, not on the order in which they are serviced. No credit can be replenished without paying with predecessor reduction. This generalizes C15 from abstract obligation changes to competing resource admissions.

## 4. Closing the resource-dependency circularity

The H premise is not automatically provided by the previous coherence proof: an active transaction can hold its slot while waiting for another slot/channel/credit. Reusing the admission bound with H that itself assumes admission is circular.

One sufficient proof architecture: give resource-service classes a finite acyclic dependency order. For class i, establish local work bounds L_i and a bound m_ij on how many times one lifetime invokes a lower-level service j (count sequential invocations; concurrent invocations may conservatively be summed). Require each lower-level service to have independent admission/release/response contracts under the same environment and no dependency on the caller's release. If there is an independently bounded maximum queue position k_j, a conservative lifetime recurrence is

    H_i <= L_i + sum_j m_ij * (B_j(k_j,T_j,H_j,A_j)+H_j).

This is an induction on a finite dependency DAG, not an attempt to solve mutually recursive upper bounds by arithmetic alone. H_i must include all waiting while holding the slot; release event identity is explicit. Do not sum parallel actors' deadlines unless joint schedulability and actual availability are proved. This is a proposed composition interface: the algebraic argument works under these strong premises, but actual resource dependencies and local invocation bounds have not been inferred or checked in a hardware model. Dynamic dependencies or cycles require a separate well-founded progress/escape certificate. A designated escape channel only suffices if entry to it, service there, and eventual release are all guaranteed; just labeling it escape is not a proof.

A sharper future question: can each dependency edge carry a bounded obligation-transfer cost so that a global potential decreases despite cyclic resource types, provided no actual request lifetime can circulate forever? Our obligation-churn credit C15 is a possible starting point, not a proved general composition theorem.

## 5. SMT laboratory and evidence

[Successful isolated SMT run 49883320115](https://github.com/wachub/cache-coherence-proof-reuse/actions/runs/49883320115), job 153724501512, tested commit `f3f3c3c134c86d5bc54d4baf63fe0ccb0cd57d28`, source blob `ace333fb55e52d9034628b48ab54b31bda885212`, Z3 4.13.3.0. By 2026-12-16 19:21:37 UTC (December 17 IST), all 29 expected results passed: 16 UNSAT, 13 SAT, no UNKNOWN. Ten SAT/UNSAT horizon pairs covered capacities 1–4 and queue positions 1–6; four symbolic recurrence checks, two bypass checks and three mutant witnesses passed. [Evidence artifact 17039286507](https://github.com/wachub/cache-coherence-proof-reuse/actions/runs/49883320115/artifacts/17039286507). First run 49883055972 failed before solving because two symbolic identifiers were unquoted Python names; corrected at the tested commit. No main regression rerun.

Run from the repository root:

    python3 research/credit_admission/experiments.py --output-dir /tmp/credit-admission

The independent script constructs explicit finite slot timers, allocator countdown, nondeterministic free-slot choices, early releases, arbitrary initial remaining occupancies and admission count. It tests pending prefixes at B_k-1 and B_k; a SAT/UNSAT pair shows the bound is sharp in that finite instance. It also checks symbolic recurrence inequalities and bypass rank arithmetic, and constructs mutants without allocator deadline, release deadline or FIFO. These are not initialized processor traces. Slot deadlines are *inputs to the theory*; they are not established by this experiment for the main protocol. The independent CI stores exact formulas, SHA-256 hashes, SAT valuations and status outputs. No novelty claim or literature priority claim is made; queueing, response-time analysis, credit scheduling and max-plus recurrences have established literatures.

The main research question is whether one can infer these resource contracts and their dependency order (or an escape/transfer potential) from guarded transition schemas and use them to compute reproducible parameterized waiting bounds automatically. The next useful experiment would compare the derived bound against exact longest-path analysis for a separate two-pool model and inject a cyclic hold-and-wait mutant. Do not modify the main protocol without explicit instruction.
