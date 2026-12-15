# Conditional bounded waiting

This extends the existing round-robin starvation argument without changing any
MESI/MOESI transition. It distinguishes a bound on useful line-service events
from a bound on all global transitions and from a bound on full architectural
completion. It does not claim optimality or actual hardware cycle latency.

## Pending coherence request: service-event bound

Let N be the number of cores, B = 9 + 4N, d the round-robin distance, and R the
existing transaction rank. The rank rho is B(d+1)+R when queued and R otherwise.
For each checked configuration, the verifier freshly checks initialization,
invariant induction, safety, the existing starvation premises, and the
additional bound 0 <= rho <= (N+1)B-1 whenever pending.

Fix a pending request at a state t. Until its grant, pending persists, rho
never increases on any step, and every line internal event (including directory
starts and the combined acknowledgement handler) that leaves the request
pending strictly decreases rho. These are the actual existing SMT obligations,
not an assumption that the full system takes only servicing steps.

Introduce a ghost count C of line internal events since t, excluding the grant
itself. Initially C=0. On a nonservice step C stays unchanged; on a service
step C increases by one. Integer descent and nonincrease imply that rho+C
never increases as long as no grant occurs. Since rho >= 0, C <= rho(t).
Thus, if (rho(t)+1) line internal events occur, the grant must have happened
by the last of them. Equivalently, at most rho(t) such events can occur before
the grant. This is an event-count bound, independent of any elapsed-time
fairness assumption; it is not a guarantee that those events occur.

A conservative uniform bound is H=(N+1)(9+4N), counting the grant event.
For four cores H=125; the rank is at most 124. The formula generalizes
arithmetically to positive N, but concrete transition obligations are checked
separately for each size. No all-size concrete theorem is claimed.

## Conditional global-step bounds

Global steps are indexed by t, with a transition from state t to t+1.
Stuttering counts as a step. The following are explicit scheduler contracts
on the trace, not properties established for the existing scheduler.

* D >= 1 (internal window): if a request remains pending without a grant
  throughout D consecutive transitions, at least one of those transitions
  is a line internal event on its line.
* A >= 1 (ask window): if the core is busy, has no pending request and has
  no completion enabled at each of the A consecutive pre-states starting at
  t, then at least one of those transitions fires an ask for that core.
  The existing local premise ensures that an ask creates a pending request.
* K >= 1 (completion opportunities): in an uninterrupted busy epoch,
  after any starting state, K distinct pre-state indices with completion
  enabled cannot all pass without the completion firing by the last of
  those transitions. This is a quantitative strong-fairness assumption,
  not ordinary strong fairness. Count opportunities at distinct state
  indices, not distinct rising edges.

For a request already pending at t, partition the next D*H transitions into
H windows of length D. If no grant occurs, each window contributes a
line internal event. That contradicts the service-event bound. Therefore
the grant occurs in one of these transitions and its successor state is
reached by t+D*H.

For an issued busy command, let L=A+D*H+1. In any L consecutive pre-state
indices beginning at t, either the command completes in those transitions,
or at least one state enables its completion:

1. If there is already a pending request, the grant arrives within D*H
   transitions and the existing grant-opportunity premise enables completion
   in its successor state.
2. Otherwise, consider the first A pre-states. If completion becomes enabled
   in them, there is an opportunity. If a request becomes pending in them,
   apply the pending bound from that state. If neither happens, busy persists
   and the ask-window assumption forces an ask within A transitions.
   Its successor has a pending request, so there is a completion opportunity
   no later than state t+A+D*H.
3. If a completion fires in the interval we are done; otherwise the busy
   epoch and its command identity persist by the existing checked premises.

Partition K*L pre-state indices into K disjoint windows of L states each.
If the original command has not completed, each window contributes a
distinct completion opportunity. The quantitative completion contract then
forces completion no later than the last transition. Hence the bound from
a busy state to the successor of its first completion is

    K * (A + D * (N+1) * (9+4N) + 1).

This includes Read, Store and CAS (success or failure) after architectural
issue, not speculative retirement before issue. Example: for N=4, D=8,
A=8, K=4, the conditional bound is 4036 global transitions; the grant-only
bound is 1000. These parameters are illustrative, not measured or shown
jointly realizable for every workload.

## Why ordinary fairness is insufficient

The existing weak/strong fairness conditions are unaffected by an arbitrary
finite prefix of stuttering. Take a fair execution with an issued pending
request and insert an arbitrarily long finite stuttering delay before
servicing it. Fairness is unchanged but elapsed waiting grows without bound.
Therefore the existing model and fairness theorem alone cannot imply any
uniform global-transition bound. Even with a grant bound, repeatedly revoking
permission before CPU completion can delay completion for arbitrarily many
opportunities unless quantitative completion service is required.

## Reproduction and trust boundary

Run from the repository root:

    python3 tools/bounded_waiting.py --cores 4 --lines 2 3 \
      --variant both --candidate both --internal-window 8 --ask-window 8 \
      --completion-opportunities 4 --output-dir /tmp/bounded_waiting

The runner uses the existing fresh safety and starvation obligations and
checks the new per-core/per-line rank upper bounds, generic ghost-counter
arithmetic, satisfiable initialization, and existing replayed completion
witnesses. It writes SMT-LIB queries and a tracked summary. A solver unknown
or unexpected result fails the check. The scheduler assumptions are not
verified or enforced by the runner. This is a mathematical lifting argument
with SMT premise checks, not a new kernel-checked Lean theorem.

No new concrete solver run has been recorded as part of this commit.
The existing starvation evidence remains separate. To make an unconditional
architectural waiting guarantee, implement and verify a scheduler satisfying
the quantitative contracts (including joint feasibility); to claim optimality,
also establish a matching lower bound for a specified controller class.
