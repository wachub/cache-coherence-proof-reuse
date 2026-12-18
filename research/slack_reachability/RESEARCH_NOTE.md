# C19–C20: Slack reachability, localized admission, and target-specific drainage

2026-12-18 IST. Independent theory track, following C18. No main protocol, verifier, or Lean change.

## 1. A restricted but genuinely cyclic resource model

Let n>=1 pools have positive integer capacities c_i. A pending holder of type i->j owns one credit in pool i and needs one temporary credit in j before it can complete. Let x_ij count these holders, f_i=c_i-sum_j x_ij>=0 be unowned capacity, and E contain (i,j) iff x_ij>0. A completion is enabled exactly when x_ij>0 and f_j>0; it atomically decrements x_ij, releasing the original credit and returning the temporary credit in the same macro. Even i=j may be modeled: it requires a second slot in that pool. No other resource is retained; an admission increments x_ij if f_i>0. Positive capacities, persistent request identity, exact occupancy and atomic completion are essential. The abstract model does NOT represent sequential multi-credit requests, dynamically changing demands, network delivery, or actual CHI timing.

Define S={i:f_i>0}. Let d(i) be shortest directed path length from i to S (infinity if none). We call a state drainable if, with admissions disabled, some finite completion sequence eliminates all holders. This is resource safety, not memory/coherence safety.

## 2. Exact slack-reachability theorem (C19)

For every finite n and positive capacities, the following are equivalent:
- The state is drainable.
- Every pool reaches S (including zero-length paths).
- There is no nonempty subset U in which every pool is saturated and every outgoing holder edge stays inside U.
- There exists a rank h_i in [0,n-1] such that every full pool i has an edge i->j with h_j<h_i; slack pools may have rank zero.

Proof: If some pool cannot reach S, the set U of all such pools is saturated and closed under outgoing edges. Such a set cannot release its first credit: every holder inside requires another free credit within U. Conversely, if some nonempty state is drainable by reachability, choose a nonempty pool. If its holder's destination has a path to slack, complete backwards along that path, then complete the holder (the target argument is refined below). Alternatively at least one enabled completion exists: if a holder's destination is not slack, take the last edge on its path to slack. Each completion of i->j increases f_i by one. Although it may remove the edge i->j, every old path using that edge can be truncated at i, which is now slack. Thus *all* old finite distances are nonincreasing and reachability is preserved by every completion. The total holder count decreases by one, so every maximal completion-only execution drains. Rank equivalence follows by taking shortest distances for necessity; strictly decreasing finite rank witnesses terminate at slack for sufficiency.

The reachability test is one reverse graph traversal, O(n+|E|) once the count graph is available (reading a dense count matrix costs O(n^2)). The rank witness permits local SMT implications rather than enumerating 2^n possible saturated cuts. If each currently nonempty drainable configuration obtains some completion within W ticks with admissions disabled, completion of all current holders occurs within W*M where M=sum x_ij. This is a conditional timing bound, not derived service fairness.

### Localized last-credit admission rule

Assume pre-state drainability. Admit a holder v->w, only if f_v>0. If f_v>=2, the set of slack pools does not shrink, and the new edge cannot destroy reachability. Otherwise f_v=1; after admission v is full. The post-state is drainable **iff v reaches some surviving slack pool in the post-state graph**. Necessity is immediate. Sufficiency: every old pool had a path to old slack, and only v ceased being slack. Extend paths that ended at v by its new path to surviving slack. Thus only last-credit admissions need a reachability check, and only the newly saturated pool needs testing. It may use the newly inserted dependency. If no slack remains, the admission must be refused. Starting empty, this rule preserves drainability by induction; completion steps preserve it without further checks.

This gives a precise alternative to static acyclic resource ordering *in this model*. Example c=(2,1), x_AB=x_BA=1: the resource graph is cyclic but A has spare capacity, so B's holder completes then A's holder. Total slack is not sufficient: A and B can be saturated waiting on each other while an unrelated C is empty. A saturated closed set is the obstruction, not graph cyclicity alone.

## 3. Exact target work and the starvation gap (C20)

Fix an admitted target i->j in a drainable state. Disable admissions. The minimum number of completion events through and including target completion is exactly 1+d(j).

Upper bound: choose a shortest simple path j=v0->v1->...->vd to slack; complete one original holder realizing each edge backwards. Each completion frees the source, enabling the preceding one; then the target can complete. The path cannot use the target edge i->j: that would revisit j. A self-loop target is likewise not on a shortest simple path.

Lower bound: if j begins full, to enable the target a completion must first open j. That completion requires a free destination. If that destination began full, trace back to its first opening, strictly earlier. Repeat until a pool with initial slack is reached. The sequence gives a directed path/walk of initially present holder edges (no admissions), of length at most the number of pre-target completions. Therefore at least d(j) earlier completions are needed. If j initially has slack the target can immediately complete. The exact result counts useful completion events, NOT elapsed time under arbitrary scheduling; arbitrary safe drainage may service up to M holders before the target.

### Bounded target drainage while allowing unrelated traffic (proposal/theorem under explicit contracts)

At target detection select a shortest path from j to slack; remember one persistent original holder for each edge and the original target. Temporarily forbid new admissions into the path's pools (v0,...,vd), not into all pools. Completions are still allowed everywhere; honor the last-credit safety guard for unrestricted admissions. Then free counts of protected pools are nondecreasing. Work backwards along the recorded path; if an edge's holder already completed, its source has slack and stays open. Otherwise its destination has persistent slack. Require a matching, continuously enabled recorded holder to complete within W ticks (including all real scheduling delays). Each of at most d(j)+1 sequential stages therefore costs at most W, so target completion is bounded by W*(d(j)+1)<=nW. If target already completes, stop. Multiple simultaneous shields may prevent admissions; proving coordination and fairness of the shield manager and independent completion contracts remains open. A smaller moving shield might suffice but may lose earlier slack during migration; not proved. The proof is mathematical; the finite experiments below test the work bound with admissions disabled, not timed shielding.

### Mutant: safe admission alone does not imply starvation freedom

Start empty, capacities A=2, B=1. Admit persistent target A->B, then rival B->A. Both admissions pass the local guard. Complete rival (A has spare credit); re-admit rival B->A. Repeat. All states remain drainable, rivals complete indefinitely, and target is enabled only in alternating states. The target is not continuously enabled, so weak fairness of individual completion actions does not exclude this lasso. It is even a reachable counterexample from empty. The positive target-work theorem and this negative lasso distinguish structural safety, constructive optimal service, and adversarial bounded starvation. Use persistent shielding, bounded admission interference (C15/C18), or an independently justified stronger fairness contract rather than equating safe-state admission with progress.

## 4. Reproducible small experiments

Run `python research/slack_reachability/experiments.py` from repo root. Python 3.12.16 and native libz3 4.13.3.0 used locally, via its SMT-LIB C interface. No external packages, CI wait, or main protocol execution. Source SHA-256 e5158accec8badad763d5332bebc03244eefddbd22c3853e328d8cc8b617d542. [Machine-readable output](results.json) contains the exact finite configurations, SMT query digests, and lasso.

Finite experiments enumerate all nonnegative count matrices for capacities (1,1), (2,2), (1,1,1), (1,2,2), (2,2,2), (1,1,1,1). Independent recursive explicit drainage searches determine drainability; target-minimum searches compare the exact event bound. All assertions passed:
- 2,134 states: 894 drainable and 1,240 undrainable.
- 1,613 enabled completions out of drainable states preserve drainability and do not increase any distance.
- 4,543 candidate admissions from drainable states agree with last-credit rule; 3,680 consume last credit; 1,804 of those must be rejected.
- 2,739 distinguished target-type checks agree with 1+d(destination).
- Reachable periodic starvation witness above.

SMT: 26 expected answers, 18 UNSAT / 8 SAT / zero UNKNOWN, fixed n=2,3,4 but symbolic positive integer capacities and symbolic unbounded nonnegative counts. Checks: closed-cut equivalence, last-credit equivalence for distinct/self destination, distance monotonicity for every completion by symmetry, nonempty drainable state has enabled completion, positive cyclic drainable witness, unsafe-admission mutant, and (n>=3) insufficient-global-slack mutant. The solver did not prove arbitrary n: general statements are the mathematical arguments above. Positive SAT state examples need not all be reachable; the explicit two-pool lasso is reached from empty. Results are not additional checks of the main protocol.

## 5. Prior art and discriminating follow-up

This is a specialization of established safe-state/Banker-style resource allocation, not a claim that deadlock avoidance or graph reachability is novel. Background: [Cornell deadlock lecture](https://www.cs.cornell.edu/courses/cs4410/2020sp/schedule/slides/5.Deadlock.pdf), [NTU deadlock avoidance lecture](https://www.csie.ntu.edu.tw/~ktw/uos/uos-ch8.pdf). Compare against Banker segregation, resource-allocation graph reduction, escape virtual channels and incremental deadlock-avoidance algorithms before claiming priority. Candidate contribution is the combined localized last-credit certificate, exact per-target work, and timer/obligation composition in the existing SMT verification methodology.

Most important next experiment: replace atomic completion by a two-stage acquire/return with temporary credits genuinely occupied in intermediate states. Determine which occupancy/identity/rank conditions recover slack reachability as an abstract simulation. If an actor acquires j but waits for k while retaining both, this theorem's premise fails; simply drawing more edges is unsound. Test a generalized Banker-like reduction for multi-credit claims, compare exact state-space exploration, and prove that a concrete completion macro cannot itself be blocked. Then compare static resource order, global Banker-style admission, and localized admission on identical abstract transaction traces (acceptance fraction, certificate size, SMT time, target bounds). For real hardware, include retry request IDs and reservations, explicit network service, and joint realizability of progress contracts. No actual main model integration or new protocol bug asserted.
