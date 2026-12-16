# Theory laboratory — deadline debt, obligation migration and resource-generated ranks

**2026-12-16, 11:06–11:08 UTC (16:36–16:38 IST).** Independent of the processor implementation. The user requested theoretical exploration, hypotheses and small SAT/SMT experiments, with no changes to the main protocol. This note is the detailed research record for that episode. Local names below describe our formulations; they are not claims of literature priority.

## 0. Experimental evidence and scope

Reproduce from the repository root:

    python3 research/obligation_debt/experiments.py --output-dir /tmp/obligation-debt

Dependencies: Python 3 and libz3.so.4. The script has no imports from the protocol or other proof generators. It creates separate SMT-LIB files, status outputs, SAT valuations and a SHA-256-indexed JSON summary. Each query has a 5,000 ms timeout and seed zero. Its dedicated [research workflow](../../.github/workflows/obligation-debt-research.yml) does not change the main regression.

- First version [9d10ae1fcf60](https://github.com/wachub/cache-coherence-proof-reuse/commit/9d10ae1fcf60dbc1657578eeb2c67dfe5a863005) (11:06:02), workflow commit e516a352d126 (11:06:11): [CI 49782013425](https://github.com/wachub/cache-coherence-proof-reuse/actions/runs/49782013425) passed 63 expected answers, 37 UNSAT and 26 SAT, at 11:06:26 UTC.
- Extended version [6423df6bf193](https://github.com/wachub/cache-coherence-proof-reuse/commit/6423df6bf19341439d55fc9f1a1f755d9a109506) (11:07:54), source blob e4094ee61270d6b787bfd57948ea4a6e5ad1ae5f: [CI 49782336015](https://github.com/wachub/cache-coherence-proof-reuse/actions/runs/49782336015), job 153368485301, completed successfully. All 109 expected answers passed by 11:08:12.820 UTC with Z3 4.13.3.0: 62 UNSAT, 47 SAT, zero UNKNOWN/unexpected answers. [Exact queries, outputs and summary, artifact 16993101218](https://github.com/wachub/cache-coherence-proof-reuse/actions/runs/49782336015/artifacts/16993101218).

| Family | Checks | What was established |
|---|---:|---|
| Deadline and controlled churn | 10 | Symbolic one-step scalar inequalities, quantified pointwise deadline bridge, nonvacuity and mutants |
| Cyclic-schedule tightness | 30 | 15 SAT/UNSAT horizon pairs for the abstract contract |
| Obligation migration | 4 | Explicit 2-state lasso and rejection under stronger premises |
| Resource weights | 19 | Minimal weight constraints, arbitrary resource-count descent for selected K, cycle obstruction |
| Arbitrary-order round debt | 7 | Four scalar descent cases, quantified mask bridge, reset mutant |
| Round-debt tightness | 32 | 16 SAT/UNSAT horizon pairs with nondeterministic actor order |
| Scheduler realizability | 7 | Local impossibility proof and concrete periodic schedules |

These are independent abstract experiments. Universal one-step implications plus the mathematical induction below give conditional theorems. SAT horizon witnesses are not initialized processor executions; negative controls are counterexamples to weakened abstract proof rules, not bugs found in the existing architecture. No main protocol source, main CI workflow, proof suite, or Lean source was edited. The previous 3,202-query main regression is unchanged as historical evidence; it was not rerun for this episode.

## 1. Starting point: what the existing rank–Need theorem does and does not say

Fix a single request identity q. While q is pending, the integer rank r is nonnegative and nonincreasing, Need(s) is nonempty, and at equal rank Need(s') is a subset of Need(s). At equal rank an actor selected on the tick cannot remain needed afterward (if previously needed, it must be discharged; if not, noNew forbids its creation). Only the matching response can remove the request. A complete coverage window schedules every relevant actor at least once.

The earlier argument was that no complete pending window can preserve rank, yielding (B+1) windows from an aligned start for rank <=B, and one further partial window from arbitrary start. It is correct under its premises. However:

1. It treats every scheduling window as a black box, even when most obligations can be resolved sooner.
2. It excludes all new obligations at constant primary rank, including harmless or bounded handoffs.
3. It hides schedulability behind an environment assumption. Individual actor deadlines need not be jointly realizable.
4. It yields a worst-case bound but not an exact state-local countdown that an SMT solver can check at each actual step.

We investigate each restriction separately. The mathematical convention throughout is a matching response on tick t+k with 0<=k<b, where b is a tick budget. After b response-free transitions a request cannot still be pending. We assume legal continuation until response, or prove totality separately: a strict rank alone cannot distinguish successful completion from deadlock.

## 2. C14a — Maximum deadline debt: turn a window argument into a local rank

### Definition and theorem

For each currently needed actor a, introduce a positive integer remaining service debt d_a(s). While a request remains pending, 1<=d_a<=W for some positive integer W. Define D(s)=max_{a in Need(s)} d_a(s), well-defined for a finite nonempty Need set.

In addition to the old primary-rank assumptions, require at equal rank:

- every surviving successor need already existed before the tick;
- the selected actor is absent from the successor Need;
- the deadline of every surviving need decrements by one (a decrease by at least one also suffices).

The local transition premise about deadlines is substantive. One can obtain such ghost counters from sliding service guarantees (e.g. a continuously outstanding need is served within W ticks), but they must reflect actual time elapsed and not be freely refreshed while the rank remains constant. They are not extra assumptions one can silently add to an arbitrary protocol trace.

Define

    Phi(s) = W*r(s) + D(s).

**Theorem:** on every transition leaving the same request pending, Phi(s') <= Phi(s)-1.

Proof. If r'<r, then W*r'+D' <= W*(r-1)+W = W*r < Phi(s) because D>=1. Otherwise r'=r. Pick a needed actor attaining D' in the successor. It was needed before and was not the selected actor; its successor debt is its former debt minus one, which is <=D-1. Thus D'<=D-1. In either case strict descent follows. Since Phi>=1 while pending, no response-free prefix from s can have Phi(s) transitions. With persistence and totality, the matching response occurs within

    W*r(s) + D(s) <= W*(B+1)

ticks. This gives a precise state-dependent bound, not just a uniform bound from a chosen round boundary.

**Heterogeneous service rates.** If each actor has W_a, take W=max W_a for this theorem but retain its actual remaining d_a. If ranks/levels have different upper deadline bounds W_h, define prefix(r)=sum_{h=0}^{r-1} W_h, with W_h>=1. The potential prefix(r)+D(s), where D(s)<=W_r, strictly decreases by the same proof: when r'<r, prefix(r)>=prefix(r')+W_{r'}, so the reset fits in the credit spent. A uniform W then recovers the original formula. Different phase budgets can give much tighter bounds than using the worst actor at every phase.

The symbolic maximum proof need not compute cardinality or an unbounded sum in SMT: represent the max by an upper-bound predicate and an actor attaining it. The successor maximum witness suffices for the descent argument. The script checks this over arbitrary positive actor count n and W, using quantified arrays; it checks arithmetic separately with arbitrary nonnegative integer ranks and positive W. A positive instance at n=2 verifies that the equal-rank premise is satisfiable. A free deadline reset at equal rank is SAT and can violate descent; it is a mutant of the proof rule, not by itself a starvation trace.

### Tightness experiment

A deterministic cyclic scheduler visits W actors, one per tick, with a particular initial needed actor due in d ticks. The rank/Need transition rules are not specialized to a fixed path. The solver searches for a prefix remaining pending for h transitions, including its final state. For B=0,1,2, W=1..4, d=W, and additionally B=2,W=4,d=1,2,3, every query with h=BW+d-1 is SAT and every query with h=BW+d is UNSAT.

For arbitrary B,W,d satisfying 1<=d<=W, a matching abstract worst-case construction exists: keep the singleton need unchanged until that actor ticks; at its tick, if r>0 decrement r and recreate the same need, otherwise respond. The next occurrence is W ticks later. Thus the response is on the last allowed tick, with offset BW+d-1. The SAT witnesses are finite prefixes of the generic premises; this construction supplies an extension with a response event. It is tight for this deliberately weak abstract contract, not necessarily tight for a concrete cache controller. A concrete protocol can force faster progress or have infeasible abstract states.

### Critical boundary: sliding coverage versus arbitrary permutations

The earlier global clock visits each actor once per complete round, but the order may change between rounds. A particular actor can occur first in one round and last in the next. Therefore its service gap can be as large as 2W-1 ticks, not W. Simply plugging W from the round cardinality into the maximum-deadline theorem is generally UNSOUND. Sliding windows and aligned coverage windows are different assumptions. The next theorem avoids this loss and applies directly to the abstract arbitrary-order round semantics.

## 3. C14b — Exact round-mask debt without assuming sliding fairness

Let A have exactly W>=1 actors. Let Seen be the visited mask in the current round, a proper subset of A in every between-tick state. A tick selects an unseen actor, adds it to Seen, and resets Seen to empty if this mark completes the round. Define

    R = W - |Seen|,                    1 <= R <= W
    z = 1 if Need intersects Seen else 0
    Psi = W*r + R + W*z.

**Theorem:** under the original pending/primary-rank/Need assumptions and this exact scheduler, Psi strictly decreases on every response-free pending transition.

Proof by four cases.

1. No reset, equal r: R'=R-1; z'<=z. Indeed any successor needed actor was previously needed and differs from the selected actor, so newly marking the selected actor cannot create seen debt. Hence Psi'<=Psi-1.
2. No reset, r'<r: R'=R-1 and z'<=z+1. The W spent on a primary decrease pays for the possible new seen debt. Hence Psi'<=Psi-1.
3. Reset, equal r: R=1, R'=W, z'=0. Since Need' is nonempty, choose a successor needed actor. It differs from the last selected actor, so it was already seen before that tick; noNew says it was also previously needed. Thus z=1. Psi'=Wr+W=Psi-1.
4. Reset, r'<r: R=1, R'=W, z'=0, so Psi'<=W(r-1)+W=Wr<=Psi-1.

At a boundary R=W and z=0, the budget is (r+1)W. Mid-round, the extra round is charged only if an actual outstanding need is already marked. For rank 2, W=4, R=2, the bound is 10 ticks if z=0 and 14 if z=1. Since z=1 implies some actor is marked, R<=W-1 in that case. For rank <=B at arbitrary start the uniform upper bound is (B+2)W-1. This is a refinement of the earlier conservative (B+2)W bound. The important advance is state sensitivity, not a one-tick improvement to the uniform maximum.

**SMT evidence:** four symbolic scalar cases with unbounded positive W and arbitrary nonnegative ranks; two quantified actor-mask implications (no new seen debt at equal rank and equal-rank reset requires old seen debt); one SAT reset mutant dropping the latter premise. The finite mask experiments use exact mark/reset transitions and an arbitrary unseen actor selected by the solver. For (B,W)=(0,2),(1,2),(1,3),(2,3), every possible initial R and admissible debt class z was checked: 16 pairs, SAT at h=Psi-1 and UNSAT at h=Psi. This is not fixed-order simulation.

Tightness construction for every admissible tuple: initially a singleton need; if it is unseen, select it last in the current round; if seen, select it last in the next round. On each rank decrease at the final tick of a round, recreate the same singleton for the next round, again served last. At rank zero respond. This realizes exactly the budget in the abstract contract, assuming the model permits these rank changes and re-creations. In the actual coherence phase machine, many transitions may consume more rank or force earlier service.

**Why this is particularly relevant to the existing work:** the parameterized progress model already has r and Need, while the multiline/hierarchy/TBE clocks already have visitation masks. Our new proof is a candidate *application* of these interfaces, not an integration change. For the old pending-to-grant rank B=8N+7, using W equal to the actual number of serialized logical actors would give a local budget Wr+R+Wz if every premise transfers. It does not cover grant-to-completion or pre-issue admission automatically. It does not prove a physical cycle bound. Computing R with a ghost counter can avoid a symbolic cardinality expression, but then prove the counter agrees with the finite mask (initial cardinality, exactly one fresh mark, reset iff all marked), and prove an actual legal successor for each necessary tick. These remain future applicability checks, deliberately not performed on the main protocol.

## 4. C15 — Bounded creation and migration of obligations

Our earlier theorem forbids new Need at constant r. This is sufficient but can be too restrictive for pipelines, dependent requests or resource handoffs. Allow obligation churn in exchange for credits.

Let c>=0 be a per-request credit and K>=0 a constant. Require r'<=r and

    c' <= c + K*(r-r').

At equal r, credit cannot increase. If c also remains equal, require the original no-new-Need/discharge/deadline conditions. New Need, transfers, or deadline renewal that would violate those conditions may occur when c'<c (or when r decreases); they must preserve pending identity and positivity of the successor debt. At r'<r, credit can be replenished, but at most K per unit of primary rank spent.

Define

    F = (K+1)*r + c.
    Phi = W*F + D.

If r'<r, F'-F <= -(r-r') <= -1. If r'=r and c'<c, F decreases. If F is unchanged, both r and c must be unchanged, so D strictly decreases by C14a. Therefore Phi strictly decreases on every pending transition. The response bound is

    W*((K+1)*r_initial+c_initial) + D_initial.

This allows unbounded initial credit c only with an explicit state-dependent bound; for a uniform theorem it must have a uniform ceiling. No product of independent worst-case phase-retry estimates is needed beyond the actual refill contract. If a global credit is not replenished at all, choose K=0. The same argument can substitute F for r in the round-mask potential C14b, provided noNew/discharge hold whenever F is equal.

The SMT script verifies the primary-drop arithmetic with symbolic K, the flat-credit-spend case and combined deadline descent. With K=2, r=1 -> 0, c=0 -> 3, the excessive-refill mutant is SAT: F stays 3, so the intended strict descent is lost. This counterexample is to the proposed inequality, not a complete nonterminating execution.

**Hypothesis:** this is an interface for composing bounded retry, resource migration and optional work. For instance, a primary phase may generate a bounded number of future retries, and each retry consumes credit. It suggests searching for a small common refill coefficient K across component transition schemas instead of proving a separate worst-case retry bound for every phase. Test it on an independently designed abstract resource allocator and message retry model before any cache integration. Need to derive K from actual effects (not assume it), prevent hidden replenishment, and ensure one request's debt does not get silently transferred to an untracked request.

## 5. C16 — Obligation migration is a genuine failure mode

A tempting alternative hypothesis was that nonincreasing cardinality of Need, rather than set inclusion, plus bounded actor scheduling and selected-need discharge might be enough. It is false.

Take two actors A and B, rank identically zero, one need per state, and the cyclic scheduler A,B,A,B,...

| Tick | Chosen actor | Need before | Need after |
|---|---|---|---|
| 0 | A | {B} | {A} |
| 1 | B | {A} | {B} |

The state repeats. Every actor ticks once per two ticks. The need cardinality stays one. Selected-need discharge holds vacuously because the selected actor was not needed before its tick. No rank decrease and no response ever occur. This is an explicit infinite lasso in the weakened abstract relation; the solver finds SAT for the two-state cycle. Adding noNew at equal rank forces the singleton to stay the same and yields UNSAT.

There is a wait-for interpretation. At the first state, A is blocked on B; at the second, B is blocked on A. Each instantaneous dependency graph is acyclic, yet a scheduler can repeatedly select the blocked actor as the dependency changes. This does NOT imply that acyclic static resource ordering is useless, or that an enabled action is strongly fair in this example: actor scheduling fairness is weaker than fairness of actually enabled service. It shows that acyclicity of each snapshot by itself does not establish bounded service if dependencies can migrate. The union of the two dependency graphs has a cycle; the experiment rejects a shared strict topological order for both edges.

**Sharper research hypothesis:** replace global noNew with a designated persistent progress witness, where each rank plateau retains a witness until it either triggers progress or spends a bounded migration credit. Merely proving 'for every state there exists some enabled actor' does not identify a persistent witness over the interval. Requiring one witness to trigger a primary rank drop may be too strong for protocols that need several independent deliveries, so use a subrank or obligation subset as appropriate. The churn theorem gives a sound route to finite witness changes. A synthesis problem is to infer a small witness/subrank/credit contract from transition guards. This hypothesis is not yet implemented.

## 6. C03 extension — Synthesize amortized resource weights rather than guess them

Consider an independent abstract resource-processing model:
- one queued-job token Q may be consumed to produce at most K shared-copy work tokens S;
- invalidating one S produces one acknowledgement token A;
- consuming one A produces nothing.

These are abstract *work tokens*, not an assertion about the actual cache transitions. We want positive integer weights w_Q,w_S,w_A such that every useful rewrite reduces weighted resource count by at least one. Necessary and sufficient inequalities for these rules, assuming their indicated maximum productions are allowed:

    w_A >= 1
    w_S - w_A >= 1
    w_Q - K*w_S >= 1.

Componentwise minimal weights are exactly

    w_A=1, w_S=2, w_Q=2K+1.
    P(q,s,a)=(2K+1)*q+2*s+a.

Proof: substitute the lower bounds backwards. The candidate satisfies all three and each is necessary. If a closed work system contains only these productive steps and no new external jobs, P is a bound on the number of useful transitions until the multiset empties, conditional on service/totality. When each Q produces exactly K S and every produced token is eventually processed, the bound is exact by counting the resulting operations. If useful steps can be delayed by stuttering, it is not a tick bound unless a separate scheduling contract supplies that conversion.

Experiments for K=0,1,2,4,8: each minimal weight assignment is SAT, any strictly smaller component is UNSAT, and an actual symbolic resource update (all counts arbitrary nonnegative) that fails to decrease P is UNSAT. A further symbolic K query proves w_Q>=2K+1. A mutant adding A->S requires both w_S-w_A>=1 and w_A-w_S>=1, which is impossible (UNSAT). That result rules out a strict positive linear weight for these two rules; if the rules are both enabled indefinitely, the explicit alternating rewrite is also a genuine infinite execution. Do not infer nontermination merely because one rank template has no solution.

A four-type branching grammar provides another minimal witness: Q->2S+O or Q->3A, S/O->A, A->empty. Weights (Q,S,O,A)=(7,2,2,1) satisfy the constraints; no component can be smaller.

### General theorem for acyclic single-token production grammars

Let a finite type set have rules i -> multiset m of types (consume one i, create m). Draw i->j if some rule produces j. If the production graph is acyclic and each type has at least one rule (possibly deleting it), define in reverse topological order

    w_i = 1 + max_{rules i->m} sum_j m_j*w_j.

For finite rule sets with finite multiplicities these weights are finite, positive, and componentwise least among weights satisfying strict unit-cost decrease for every rule. Induct over the graph: lower bounds for successor weights force the stated lower bound for w_i, and the recurrence satisfies every rule. Then P(x)=sum_i w_i*x_i strictly decreases. If all rules are freely applicable to tokens, no other constraints or arrivals exist, the worst-case useful work is exactly P: independently select the maximum-cost production for each token, recursively process descendants. If a type has no rule, it must be explicitly terminal with zero remaining cost or the claim 'all tokens empty' is false. A directed production cycle prevents positive weights with strict decrease on each rule (w_i>=1+w_j along each edge), though more general guarded systems might avoid the cycle or need additional state-dependent ranks.

This is established-style multiset/linear ranking mathematics, not an originality claim. Our useful next hypothesis is automated extraction of such accounting constraints from *guarded* architectural schemas, including replenishment and correlation constraints so that a symbolic rule need not overapproximate all resource deltas independently. The original coherence potential has queue distance and phase credits in addition to shared-copy/ack counts, so the simple grammar is a toy instance, not a new proof of the actual 23N+17 potential. Use CEGIS: candidate weights from small parameter values, symbolic counterexample search over arbitrary sizes, refine constraints, retain only universally checked weights. A failed template is not a failed protocol.

## 7. C17 — Realizability of quantitative scheduler contracts

Different actors can have different sliding service deadlines W_a. But a scheduler executing one actor per tick cannot necessarily satisfy them simultaneously. The obvious necessary load condition sum_a 1/W_a <=1 follows by counting required visits on a long prefix. It is not sufficient.

Example: three actors with W=(2,3,7) have density 41/42<1. If C occurs at any interior tick, both its neighboring ticks must be A (to satisfy A's 2-window). The three-tick window A,C,A contains no B, contradicting B's 3-window. Hence no infinite schedule can satisfy all three deadlines. This is the known pinwheel scheduling obstruction (2,3,k) for any finite k, not a new theorem. The local triple impossibility is UNSAT and horizon-independent; the separate period-7 UNSAT is just a bounded cyclic search. Feasible examples found by SMT include (2,4,4) and (2,4,5) with a four-tick cycle, and (3,3,3) with a three-tick cycle. For (2,4,4), the 3-tick-period search is UNSAT even though a period-4 schedule exists. Never claim global infeasibility solely from one failed cyclic period.

The direct consequence for our research is that a collection of independently established per-actor deadline assumptions may have no common implementation. A quantitative progress proof must be paired with **scheduler realizability**. The old full-round assumption is structurally realizable when every actor has a legal action on its turn; using faster dedicated per-resource windows to obtain better bounds requires checking their joint feasibility and actual guard coverage.

**Hypothesis:** synthesize the arbitration policy and progress certificate together. For a finite abstract controller, use a scheduler game with environment-driven request/need sets, deadline counters and actual enabled choices. Seek a winning invariant ensuring all promised counters stay positive and every mandatory actor can be serviced. The demand-aware problem is different from unconditional pinwheel scheduling (actors need not always demand service, environment choices and resource conflicts matter). Compare a static cyclic policy, deadline-aware adaptive arbitration and certified conditional service windows. The main technical question is which local contracts compose without a global product-state explosion. This is a future experiment, not established by the seven scheduler queries.

## 8. Prior-art boundary and discriminating next experiments

Targeted literature check (2026-12-16) found important overlap:

- [Yao et al., Mostly Automated Verification of Liveness Properties for Distributed Protocols with Ranking Functions, POPL 2024](https://www.cs.columbia.edu/~rgu/publications/popl24-yao.pdf): fairness reduction and scheduler-related state, directly relevant to deadline-based ranks.
- [McMillan, Toward Liveness Proofs at Scale, CAV 2024](https://link.springer.com/chapter/10.1007/978-3-031-65627-9_13): relational rankings and stable schedulers, particularly relevant to our persistent-witness idea.
- [Lotan and Shoham, Implicit Rankings for Verifying Liveness Properties in First-Order Logic, TACAS 2025](https://link.springer.com/chapter/10.1007/978-3-031-90643-5_20): quantified ranking reductions without explicit unbounded sums.
- [Verifying First-Order Temporal Properties of Infinite-State Systems via Timers and Rankings, 2026](https://link.springer.com/chapter/10.1007/978-3-032-22749-2_18): especially close to augmenting state with timers; compare exact assumptions and quantitative rather than qualitative conclusions.
- [Blondin et al., Checking Qualitative Liveness Properties of Replicated Systems with Stochastic Scheduling, 2019](https://pmc.ncbi.nlm.nih.gov/articles/PMC7363274/): linear resource rankings and constraint synthesis; compare stochastic vs deterministic bounded service.
- [Multivariate Amortised Resource Analysis for Term Rewrite Systems, TLCA 2015](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.TLCA.2015.241): established potential-based rewrite analysis.
- [Pinwheel scheduling](https://websites.umich.edu/lagarias/doc/pinwheel.pdf) and [Proof of the Density Threshold Conjecture for Pinwheel Scheduling, 2026](https://arxiv.org/abs/2606.27104): known deadline realizability problem and the (2,3,k) obstruction. The latter is cited as relevant literature, not relied on for the elementary counterexample.

This was a targeted overlap check, not a claim-specific comprehensive literature review. No originality claim for countdowns, lexicographic scalarization, amortized linear weights, wait-for graphs or pinwheel scheduling. The potentially distinctive part to investigate is an automated composition calculus of **state-sensitive quantitative progress certificates for parameterized architectural systems**, with actual scheduler applicability and controlled obligation creation checked locally.

Proposed research-only experiments, in priority order:

1. Build an independent bounded-buffer/DMA-like abstract service model with dynamically changing dependencies. Compare original rank–Need, round-debt, deadline-debt and churn-credit certificates on exactly the same transition system and scheduler. Report bound, solver time, obligation count, failed templates and worst-case witness.
2. Infer phase-specific deadline weights and minimal churn coefficient K. Use small finite graphs as exact worst-case references: the least positive strict potential on a finite acyclic response-free graph equals its longest response-free path budget (count the final response transition). Use these results as training/examples for symbolic templates, not proof of all-size generalization.
3. Prove scheduler realizability and conditional deadline contracts in the same abstract model; inject mutants for deadline reset, migration, lost request, and unavailable actor service. Test that the checker rejects each for the right reason.
4. Investigate closure of quantitative certificates under resource dependency and weighted projections (C02). In particular, a rank-preserving projection can erase a critical deadline or transfer debt to another component; the bridge must preserve a total potential or pay for the transfer.
5. Benchmark decomposition: compare quantified max-witness queries with direct finite sums and monolithic bounded trace search. Vary sizes, repetitions and timeout. No speedup claim is supported by today's single CI run.

The central lesson is to make service assumptions and the creation/transfer of obligations explicit resources in the mathematical proof, rather than treating them as informal fairness premises. Keep this as an isolated research track until any proposed change is separately requested.
