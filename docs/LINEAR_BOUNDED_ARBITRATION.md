# Linear bounded waiting: amortized coherence work and parallel acknowledgement reduction

This experiment extends the local bounded-arbitration model rather than
changing MESI/MOESI permission or data semantics. It separates three metrics:
useful line-service events, parallel modeled rounds, and serialized actor
ticks. Only the first two get linear bounds in the number of cores.

## Architectural change: bulk invalidation acknowledgement acceptance

The existing per-line directory round-robin and receiver-held grant
acknowledgements remain. Each logical receiver lane independently delivers
its invalidation/recall/grant, at most one per round. A directory tick now
consumes ALL currently ready invalidation acknowledgements for its line
together, ahead of other directory events, rather than consuming one
(or a pair). Owner responses and grants retain the original rules.

The update clears the individual ack, wait and sharer bits in parallel.
The implementation constructs the patch from the actual single-ack
transition assignments, checks that their write sets are disjoint, and
generates an explicit sequential expansion: for every core, either execute
its original legal ack transition on the intermediate state, or stutter.
Thus the macro refines a finite sequence of backend steps. It is NOT
claimed to refine one backend transition. Original single/pair-ack
experiments remain untouched.

There is no global barrier between cache lines or forced global
serialization order. Protected grants still complete locally before
the grant acknowledgement is exposed. The same modeled clock abstraction
as local_bounded_arbitration.py is used: each local actor ticks once per
round in arbitrary order. The reduction is assumed to fit one directory
tick; a physical fan-in tree may need pipelining, and shared physical
network bandwidth/backpressure is not modeled.

## Result 1: useful protocol work is already amortizably linear

The previous quadratic potential charged up to O(N) work for each
competing directory transaction. This double counts invalidations: a
shared copy can be invalidated again only if it is created again.

Define S as the number of caches in Shared mode, A as the number of
unconsumed invalidation ack bits, R as the number of recall bits and W as
the number of owner response (wb) bits for the line. Define phase credit P:

    idle:                       0
    active phase 0:             12 + 4R + W
    active phase 1, grant due:   8
    active phase 1, grant ack:   4

For a pending target core c with cyclic RR distance d, define

    potential = 20(d+1) if queued, else 0
                + P + 2S + A

where the first term is parenthesized before adding the remaining terms.
One owner implies at most one recall and one owner response. Hence P <= 17;
S <= N and A <= N. A conservative bound is 23N+17.

Why the credits work:

* Invalidation converts a shared copy into an ack: 2S+A drops by one.
* Ack consumption drops A by one (bulk/pair consumption drops it by more).
* Recall delivery turns a recall into an owner response, spending three
  phase credits; an E-to-S downgrade may create a shared copy costing two.
* Owner response consumption drops W. Grant creation spends at least
  four phase credits; grant delivery spends four and may create a new
  shared copy costing two; grant acknowledgement spends four.
* Directory start spends at least 20 queue-distance credits and creates
  at most 17 phase credits. Nonservice activity cannot create a shared
  copy or ack without a corresponding serviced coherence action.

Fresh SMT goals check the full original transition relation for
nonincrease and strict line-service descent, and the modified relation for
nonincrease and strict bulk descent. They do not rely on this informal
case analysis to discharge concrete obligations.

Pending persistence and the nonnegative potential imply that the grant
occurs by at most 23N+18 useful line-service events, if that many occur.
This is an O(N) bound even for the earlier single-ack backend, subject
to the concrete gates. It is a bound on relevant work, not elapsed time
without scheduling. Combined with the preceding local scheduler's
two-round service argument (whose local gates must independently pass),
it gives a conservative 46N+41 round-length completion bound without the
new bulk architecture.

## Result 2: a smaller linear bound on parallel elapsed rounds

With bulk acknowledgement acceptance, compress each directory transaction
to one of eight phase levels:

| Level | Outstanding work | Required actor(s) |
|---|---|---|
| 7 | Invalidation or recall in flight | Corresponding independent receiver lanes |
| 6 | Both invalidation acknowledgements and owner response ready | Directory |
| 5 | One of those response classes ready | Directory |
| 4 | Ready to generate grant | Directory |
| 3 | Grant in flight | Receiving lane |
| 2 | Receiver holding grant acknowledgement | Receiving CPU |
| 1 | Ready to release directory transaction | Directory |
| 0 | Idle; next queued request can start | Directory |

For a pending target c, use

    rho = 8(d+1) + phase_level, if queued
          phase_level,          otherwise.

The maximum cyclic distance is N-1, so 0 <= rho <= 8N+7.
A competing directory start decreases the distance enough to pay for
the new transaction phase; servicing never increases the rank.

The verifier checks for each target and each needed actor:

1. Every scheduled transition leaving the target pending is rank
   nonincreasing, and some actor is needed while pending.
2. At equal rank, an actor that is not needed cannot become needed.
3. At equal rank, ticking a needed actor removes its need.

The second property matters when CPU writes change a recall opcode; the
obligation is defined on the receiver lane, not a particular opcode.
The third property needs the bulk ack macro at levels 5 and 6: a single
ack consumption can leave the directory's phase-level need outstanding.

Suppose the target remains pending through a complete round and its
rank never decreases. Every actor ticks exactly once in the round.
Every initially needed actor is discharged, and no obligation can
reappear. At the end, none is needed, contradicting pending enabledness.
Consequently each full round without a grant strictly decreases rho.
There can be at most 8N+7 such rounds. Including an initial partial
round, the grant successor is reached within 8N+9 round lengths.

The issuing CPU asks or completes by its next tick (within two round
lengths). A pending departure must be a protected grant; the receiving
CPU completes by its next tick (within two more round lengths).
Busy/command identity and protection premises are checked explicitly.
Thus, from any busy issued command:

    architectural completion <= 8N + 13 modeled round lengths.

This is independent of L in the dedicated-lane round abstraction, not
a bound on physical elapsed clock cycles or the number of serial steps.

For N cores and L lines, M=N+L+NL actors tick each round. Serializing
the ticks yields at most M(8N+13) abstract transitions, which is quadratic
in N for fixed L and can be worse as L increases. The architecture trades
parallel hardware/service capacity for elapsed-round scalability.

## Comparison

| Cores | Previous local round bound | Bulk linear round bound | Amortized useful service bound |
|---:|---:|---:|---:|
| 2 | 107 | 29 | 64 |
| 4 | 255 | 45 | 110 |
| 8 | 743 | 77 | 202 |
| 16 | 2487 | 141 | 386 |
| 32 | 9047 | 269 | 754 |

All entries are theoretical conservative upper bounds, not performance
measurements. The bulk bound has not been proved optimal.

## Reproduction and trust boundary

    python3 tools/linear_bounded_arbitration.py --cores 4 --lines 2 \
      --variant MESI --candidate baseline --output-dir /tmp/linear_bounded

Repeat for MOESI, batch_ack, and larger concrete sizes.
The runner freshly checks original backend induction and starvation premises,
amortized rank range/nonincrease/descent, macro expansion, new inductive
invariant, local totality, rank/actor obligations, protection and command
preservation, round-clock properties, satisfiable initialization, the
existing initialized two-line concurrent-grant witness, and invariant-level
bulk-ack and old single-ack controls. The latter controls require at least
three cores and do not constitute reachable counterexample traces.

Concrete solver results for later verification runs are recorded below.
This uses mathematical lifting and SMT checks, not a new Lean theorem or an
arbitrary-N concrete induction certificate. Every concrete size must discharge
its gates; unknown or unexpected answers invalidate the claim for that size.

The scope remains issued architectural commands only. Full speculative
retirement, realistic finite shared interconnects, evictions/replacement,
RTL, physical timing, and quantitative resource/performance comparisons
remain open.


## Round descent: checked induction schema

For a complete round with no grant, suppose the pending rank at its end is
the same as at its beginning. By nonincrease, it is constant throughout the
round. For an arbitrary actor i, let Seen(i) mean it has already ticked within
this round (before the clock mask resets), and Need(i) be its rank-level
obligation. The pointwise inductive invariant is

    Seen(i) => not Need(i).

Initially Seen is false for every actor. On a tick, Need cannot be created at
equal rank. If i ticks while needed, its obligation is discharged; if it was
not needed, it remains unneeded. Thus the invariant is preserved for every
actor, independently of their number. After every actor has ticked, no actor
is needed, contradicting the concrete premise that some actor is needed
whenever the target remains pending. Therefore a complete grant-free round
strictly decreases the rank.

If k complete grant-free rounds have elapsed, the integer rank budget
rho + k <= rho_initial is inductive; hence k <= rho_initial <= 8N+7.
The initial partial round and frontend ask/completion allowance give the
previous 8N+9 and 8N+13 bounds.

The seven abstract proof obligations in
[proofs/linear_round_lemma.smt2](../proofs/linear_round_lemma.smt2) were
executed with Z3 4.13.3.0: all seven returned UNSAT. They check the
pointwise base/step/end argument, the nonincrease arithmetic, rank-budget
induction and symbolic-N rank ceiling. The mathematical lifting from the
pointwise obligations to finite rounds is as above, not a Lean certificate.

## Concrete CI evidence

GitHub Actions [run 49632511543](https://github.com/wachub/cache-coherence-proof-reuse/actions/runs/49632511543)
executes the full verifier at commit 9c33f8b704b88dc1694a697fd5e40fbec7867d9e.
The initial observed results were all four two-core, two-line configurations
(MESI/MOESI, baseline/batch_ack) successful, with the verifier explicitly
reporting passed=true, rank ceiling 23, grant bound 25 round lengths and
architectural completion bound 29 round lengths. Each run uploads its SMT
queries and summary. Four-core cases were still running at the time of
this snapshot; see the linked run for their actual status. The abstract
SMT lemma above was run separately after that CI commit.

The successful concrete checks discharge the local rank/actor premises
for the checked configurations; arbitrary-N concrete induction, physical
clock latency and shared-network refinement are not established.
