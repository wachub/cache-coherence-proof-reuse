# Target-sliced deadline and credit certificates for bounded response

**Date:** 2026-12-20 (IST)  
**Candidate:** C21 — target-sliced deadline/credit composition  
**Status:** conditional mathematical theorems, standalone SMT checks and exact toy-model experiments; not a new cache-controller proof.  
**Paper:** [Compositional Certificates for Parameterized Bounded Progress in Cache Coherence Protocols](../../docs/CAV_BOUNDED_PROGRESS_WIP.md)  
**Starting point:** repository commit 021f152440c4d7a803697e37ecac7cf0145bb7b9.

## 1. Problem and scope

A globally decreasing rank is often too restrictive in a cache system with continued independent traffic. Even request-specific rankings become difficult when the actor capable of advancing a request changes (directory, owner, credit return, arbiter). The question here is how local bounded-service clocks and cumulative interference budgets can produce a single compositional progress certificate without bounding all event counts.

This note generalizes the project’s earlier rank/churn, migrating-witness, credit/admission and slack ideas (C14–C20). The mathematical ingredients (countdown, amortized accounting, linear programming duality and Perron–Frobenius theory) are classical. The proposed certificate organization is a candidate, not a claim of literature priority. The key added distinction is *target-dependent* closure: a lossless cycle in an event dependency graph need not invalidate a bound if it cannot replenish an event that delays the target.

## 2. Semantics and local proof obligations

Fix legal parameters θ (e.g. numbers of cores, lines or credits) and a particular accepted request q. The following applies to every legal execution beginning at q's issue. Assume the request identity persists until its matching response; cancellation or recycling cannot silently terminate the monitor. A clock tick is a concrete, specified observation unit, not an arbitrary scheduler round. While pending, at least one transition must be possible; equivalently, the execution model excludes finite maximal pending runs. Every transition that continues waiting costs exactly one tick, and the matching response transition costs one tick as well. Idle/stutter cycles are counted and must obey the obligations. Zero-cost steps or macro-steps require a separate nondivergence/cost-lifting argument.

Assign each actor i in a finite, parameter-dependent set a natural-number timer d_i. When it can advance q, it carries d_i in [1,W_i]; otherwise d_i=0, with fixed integer W_i≥1. These are ghost timers of an established service/dependency abstraction, not declarations that the response occurs by an asserted deadline. Define D=max_i d_i (empty maximum 0).

On every reachable response-free pending-to-pending tick require:

- **Coverage:** D≥1 in every pending state, including issue. An exhaustive progress dependency argument must establish a useful actor, even through blocked or migrating states.
- **Local countdown:** for each actor not refreshed during this tick, d_i'≤max(0,d_i−1).
- **Local refresh:** every actor newly activated, restarted or otherwise exempted from countdown is explicitly recorded in the refresh set J of the tick, and d_i'≤W_i. A refresh is permitted to end with d_i'=0 as well. Service can change the useful actor but cannot create a free reset. Put u=max_{i∈J} W_i (0 if J is empty).
- **Charged events:** a vector x∈ℕ^m records cumulative interfering events since q's issue, initialized to zero. The increment Δx=x'−x is nonnegative, has actual transition/event identity semantics, and for fixed nonnegative charges g, u≤gᵀΔx. Multiple simultaneous refreshes of the same tick can be paid by the maximum window, rather than their sum, if a single max-timer is used.
- **Credit ledger:** b∈ℚ^m_≥0 and A∈ℚ^{m×m}_≥0 (fixed at θ), with z=b+Ax−x≥0 at every pending prefix. Interpret A_ij as maximum budget for i created by one event j. A row of the inequality must have a specified producer, consumer and initial credit. Check z≥0 at issue and preservation using z'=z+(A−I)Δx and the actual event guard, with frame conditions for unchanged rows. Negative coefficients from spending are accounted for by −x, not hidden in A. The ledger may overapproximate feasible counts; it cannot assume the desired bound or permit untracked credit creation.

These obligations may be proved with an inductive strengthening over source state and ghosts. They are independent of the final response inequality, although proving coverage and countdown can be difficult. In particular, weak or strong fairness alone supplies no fixed W_i. If a service guarantee is supplied externally, it is an explicit rely assumption until discharged by a scheduler/arbiter proof. Mutually assumed local service guarantees do not constitute an unconditional proof.

## 3. Maximum-deadline lemma (migrating witnesses)

**Lemma 1.** Under coverage and the local countdown/refresh obligations, every response-free pending tick satisfies D'≤max(D−1,u), hence D'+1≤D+u.

**Proof.** A positive successor maximum is attained by some actor k. If k was refreshed, d_k'≤W_k≤u. Otherwise d_k'≤max(0,d_k−1)≤D−1 since D≥1. Thus the first inequality holds. When J is empty, u=0. When J is nonempty, u≥1 and D≥1, so both D−1 and u are at most D+u−1. ∎

No bound on the number of useful actors in a state occurs in the lemma. Simultaneous refreshes use a maximum, and witness migration costs a refresh rather than requiring the same actor to remain eligible. This is a statement about a common tick clock, not proof of an actor's bounded service. A tighter state-dependent refresh debt is max(0,u−D+1), but a fixed per-event upper bound is simpler to compose.

## 4. Composition theorem: a one-tick ranking certificate

**Theorem 2 (target deadline/credit composition).** Under the obligations in Section 2, suppose a vector λ≥0 satisfies

    λ ≥ g + Aᵀλ.

Then q receives its matching response within

    B(θ,q) = floor(D_initial + λᵀb)

ticks after issue, for every execution satisfying the premises. If proved for every legal θ with an explicit symbolic λ(θ), the theorem is parameterized. One may alternatively supply a uniform symbolic upper bound on this expression; fixed-size tests do not prove either symbolic claim.

**Proof.** Let L=λᵀz. Componentwise multiplication by Δx≥0 gives (λ−Aᵀλ)ᵀΔx≥gᵀΔx, hence

    L'−L = λᵀ(A−I)Δx ≤ −gᵀΔx.

By Lemma 1 and u≤gᵀΔx, D'+1≤D+gᵀΔx. Therefore the state-local potential Φ=D+L satisfies Φ'≤Φ−1 for every response-free pending tick. It is at least 1 while pending, and starts at D_initial+λᵀb. After k continuing ticks, 1≤Φ_k≤Φ_initial−k, giving at most floor(Φ_initial)−1 continuing ticks. Since an enabled transition must exist while pending and unmatched departures are prohibited, a matching response must occur by tick floor(Φ_initial). ∎

Equivalently every finite pending prefix has k≤D_initial−1+gᵀx, and the ledger and dual imply gᵀx≤λᵀb. The state-local rank is advantageous for SMT checking: rather than unroll arbitrary executions, verify local invariant and transition obligations, check the dual once, then appeal to the theorem. It is not necessary to represent all reachable values of x in the runtime controller. Ghost balances z are sufficient for the ranking proof when their initial values and transition correspondence are proved.

For integer proof checking, multiply all rational coefficients by a common positive denominator, and require a decrease of at least that denominator per tick. No floating-point spectral calculation is needed in the checker.

## 5. Exact target slicing for the algebraic abstraction

Let P={x∈ℝ^m_≥0 : (I−A)x≤b}. Consider only the charged cost gᵀx, with fixed rational nonnegative b,A,g.

**Theorem 3 (exact algebraic feasibility criterion).** The supremum of gᵀx on P is finite if and only if a nonnegative λ with (I−A)ᵀλ≥g exists. In that case

    max_{x∈P} gᵀx = min_{λ≥0, (I−A)ᵀλ≥g} bᵀλ.

The bound for integer event counts is no greater than the floor of this value. If the relaxation is unbounded, so is the integer-count abstraction.

**Proof.** Zero belongs to P. The stated primal and dual are a standard feasible linear program and its dual. By weak and strong duality, boundedness is equivalent to dual feasibility, with attained equal optima. In the unbounded case the rational recession cone contains a rational d≥0 with (I−A)d≤0 and gᵀd>0. Scale d by a positive denominator to obtain an integer vector. All integer multiples lie in P, and their objective grows without bound. ∎

The last implication is about admissible *counts*, not temporal executions. Actual reachability and ordering can forbid such count vectors. Thus failure to find a dual identifies a limitation of the abstraction; it is not evidence of cache starvation unless a concrete initialized infinite execution is exhibited.

Define a directed dependency graph with edge j→i iff A_ij>0. Let R be all vertices from which a directed path reaches the support of g (including zero-length paths).

**Theorem 4 (SCC criterion).** A dual in Theorem 3 exists exactly when every strongly connected component S of the graph induced by R satisfies ρ(A_SS)<1, where ρ is the spectral radius. Cycles outside R need not be contractive.

**Proof.** There are no edges from outside R into R by definition, so A_{R,out}=0. If every relevant diagonal SCC block has radius less than 1, a topological block ordering implies ρ(A_R)<1. Thus λ_R=(I−A_Rᵀ)^{-1}g_R is nonnegative by the convergent Neumann series; extend λ by zero off R to satisfy the dual everywhere (including the vacuous case R empty).

Conversely, suppose the dual exists. λ_i>0 for each i with g_i>0, and a positive successor weight forces a positive predecessor weight; hence λ>0 on R. In any SCC S⊆R, the restricted inequality is λ_S≥A_SSᵀλ_S+δ, with δ≥0 and at least one positive coordinate: S either contains positive g or has an outgoing edge on a path to it. Take a strictly positive right Perron vector v of the irreducible nonnegative block A_SS (the scalar zero case is immediate). Multiplying yields (1−ρ)λ_Sᵀv≥δᵀv>0. So ρ<1. ∎

This separates the mathematical closure problem from source-specific local contracts. In a parameterized system, R itself may vary with θ; prove the graph structure or directly synthesize a uniform symbolic dual. Whole-system spectral radius <1 is strictly stronger than necessary, and requiring it may incorrectly reject bounded-response certificates with unbounded independent counts. However, irrelevant events still consume ticks: countdown coverage must hold on those ticks too.

### Example: independent lossless cycle

Consider

    x_A ≤ b + x_B/2
    x_B ≤ b + x_A/2
    x_Z ≤ x_W + x_A
    x_W ≤ x_Z

and g=(3,5,0,0). Only A,B belong to R. A valid dual is λ=(22/3,26/3,0,0), giving gᵀx≤16b. In the real count abstraction x_A=x_B=2b attains the objective, while x_Z=x_W=M can be arbitrarily large. The whole graph has a lossless SCC {Z,W}. A global contractivity check would reject it. If a positive dependency from this cycle to a charged node is added, the cycle becomes relevant, the relaxed objective becomes unbounded and the same method can no longer certify the target. This does not by itself construct a concrete starvation trace.

## 6. Independent toy transition system: exact bound and negative control

Use two actors A,B and state (active,D,c_A,c_B), initially (active,W_active,2b,2b) for integer b≥0. Each tick is either:

1. wait, permitted if D>1, decrement D;
2. switch to the inactive actor j, permitted if c_j≥2, consume two of j's credits, return one credit to the other actor, and set D=W_j;
3. match the response, permitted if D=1, terminating the pending run.

At least one transition is possible at all pending states. Switches alternate, and each pays for the refreshed deadline. The exact balances for counts x_A,x_B of switches to the respective actors are c_A=2b+x_B−2x_A and c_B=2b+x_A−2x_B. Put z_i=c_i/2, A_AB=A_BA=1/2, A_AA=A_BB=0; the event charge is g=(W_A,W_B). The dual λ=( (4W_A+2W_B)/3, (2W_A+4W_B)/3 ) proves

    B_dual = D_initial + 2b(W_A+W_B).

The scaled integer certificate is

    P = 3D + (2W_A+W_B)c_A + (W_A+2W_B)c_B.

The SMT experiment checks credit nonnegativity and P'≤P−3 separately for wait and both switch transitions, with symbolic integer W_A,W_B. This is a new *toy* instance of the conditional theorem.

**Proposition 5 (exact adversarial waiting time).** In this toy model,

    B_exact = D_initial + max(0,2b−1)(W_A+W_B).

For b=0 no switches are enabled. For b≥1, after k alternating pairs both balances equal 2b−k. A pair can start iff that common balance is at least two. Its second switch is then enabled since the first switch returns a credit to that actor. Exactly 2b−1 complete pairs are possible; afterwards both balances equal one so even a partial additional pair is impossible. For any fixed switch count, delaying each switch until D=1 maximizes elapsed ticks, and the final response is then taken at D=1. That schedule attains the formula; earlier switches or fewer pairs cannot exceed it. ∎

For b≥1 the linear-relaxation bound is deliberately conservative by exactly W_A+W_B. This is a measurable precision loss due to ignoring chronological enabling, not an unsound bound.

**Initialized negative control:** change the switch cost from two credits consumed/one produced to one consumed/one produced, with initial credits (1,1). Alternate actors forever, each switch at D=1. With W_A=3,W_B=5 the finite oracle finds an eight-tick cycle returning to the initial pending state (A,3,1,1). Both local clocks countdown between refreshes; continuously eligible service fairness does not exclude this particular migrating-witness trace because eligibility is not continuous. Yet the target never responds. The charged SCC is lossless and the dual cannot exist. This shows why proving only local countdown, without accounting for refreshes, is insufficient. The mutant is a toy counterexample, not a bug report about the cache protocol.

## 7. Experiments and reproducibility

Run from the repository root:

    python3 research/target_sliced_progress/experiments.py --output-dir /tmp/target-sliced-progress

Requires Python 3 and the Z3 shared library libz3.so.4; no imports from the main protocol. The script writes individual SMT-LIB queries, solver outputs/models and JSON evidence, and fails if any expected status or finite-oracle check fails. The archived [results.json](results.json) contains query hashes, SAT witnesses where requested, and all finite case records. The source SHA-256 is recorded in the JSON. Tests ran with Python 3.12.16, Z3 4.13.3.0, timeout 5000 ms/query.

- 22 isolated SMT checks: 14 expected UNSAT, 8 expected SAT, zero UNKNOWN, all expected statuses met. These include successor-max lemma, scalar composition inequality, target slicing example, arbitrary-size recession witnesses, scaled toy rank and explicit premise mutants (unpaid activation, free stutter, missing coverage, lossless transfer). They check encoded arithmetic premises; no protocol transition extraction, proof-object replay or independent SAT certification.
- Exact finite exploration: 250 parameter instances (W_A,W_B each 1..5; b=0..4; both initial actors), 5,550 reachable pending-state visits summed across instances. Each exact bound equalled Proposition 5 and was no greater than Theorem 2's dual bound. These are repeated-instance counts, not 5,550 independent benchmarks.
- The lossless mutant yields the initialized lasso described above. A SAT arithmetic premise mutant is only a local counterexample unless shown reachable; the lasso is an initialized execution of the toy.

## 8. Relevance to actual parameterized coherence and CAV gates

A possible application is to maintain request generation/identity, expose a bounded-service timer for each useful dependency, charge activation/migration to locally owned source events, and derive credit budgets on every relevant prefix. For example, a directory transaction may hand off a wait obligation to an invalidation acknowledgement, then to a credit-gated response channel. Unrelated traffic can be omitted from the dual only if its event classes have no path replenishing charged refreshes AND all its elapsed ticks obey the timer premise.

Remaining work before a cache claim:

1. Extract source-faithful request-local service/refresh contracts for one real shared directory, queue and arbiter/credit path. Prove coverage, stable identity, no uncounted reset, and serialized clock costs for all reachable interleavings and arbitrary parameters. Avoid circular assumes-guarantees.
2. Synthesize θ-symbolic b,A,g,λ from those contracts, prove each row inductively under actual guards, and independently validate all bounded service contracts. Conservative event aggregation may hide a lossless but unreachable cycle; refine with causal budgets or ordering rather than declaring starvation.
3. Compare against exact finite monitors and Coachman-style quantitative rely-guarantee using identical tick semantics and the same assumptions. Measure bound tightness, solver overhead, reuse under a policy change and support for irrelevant cycles. Compare to direct parameterized bounded response (Fang et al., FORTE 2006), relational ranks and hardware liveness certificates, and predictable coherence service decomposition (DISCO/Ditty), as already scoped in the [prior-art audit](../../docs/COMPOSITIONAL_PROGRESS_NOVELTY_AUDIT.md). No novelty is inferred from the standard LP/SCC facts.
4. Port to an independent source-faithful benchmark after the shared-resource discharge works. The toy's checks do not show a new theorem about MSI/MESI/MOESI or a verified bound on hardware cycles, performance, or instruction retirement.

**Decision:** add the conditional lemma/theorems as a candidate reusable certificate language and a discriminating experimental foundation. The open paper contribution is the automatically discharged, cost-preserving correspondence to parameterized real coherence controllers and a demonstrated advantage over prior methods. The main controller and proofs are unchanged.
