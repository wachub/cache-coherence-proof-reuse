# Bounded scheduler for architectural requests

This is a new abstract centralized scheduler over the existing asynchronous
MESI/MOESI transitions, not a modification of the original unconstrained model.
It removes the external qualitative or quantitative fairness hypotheses from
the intended progress theorem by construction. The concrete SMT checks must
pass before claiming the theorem for a particular configuration.

## Scheduler

For N cores and L lines, cyclically visit L line slots, N core slots, and one
environment slot. Each slot consumes exactly two modeled ticks.

* Line slot: choose any enabled existing line-internal transition (including
  directory starts with the existing round-robin guard). Stutter only if none
  is enabled.
* Core slot: complete if possible, otherwise ask if possible, otherwise stutter.
* Environment slot: allow any existing unmanaged transition, including new
  issues and speculative frontend actions, or stutter. This is an abstract
  input-rate restriction, not a claim that arbitrary external arrivals are
  served before architectural issue.
* Follow-up tick: normally stutter, but if the preceding transition granted a
  pending request, immediately execute a legal completion for its recipient.
  No other transition can intervene. The slot then advances.

The frame length F=2(N+L+1) is exact. The only scheduler state is the slot
index and the follow-up tag (normal, idle, or urgent core identifier).
The environment cannot insert extra unscheduled ticks. No fairness assumption
is needed on the remaining nondeterministic choice of enabled actions.

## Mathematical bound

Use H=(N+1)(9+4N) from the previous rank argument. Each complete F-tick
interval includes the normal slot of every line and core. If a request
remains pending without a grant, the line slot must perform a service event
by the checked pending-enabledness premise and the scheduler rule. The
existing rank is nonincreasing across all backend steps or stuttering,
and strictly decreases on any line service that leaves the request pending.
Hence within FH ticks its grant occurs. The immediate follow-up completes
the corresponding command, using the checked grant-opportunity premise.

Consider a busy issued command at arbitrary state t. If pending, apply the
preceding result directly. If not pending, within F ticks its core slot
either completes it or asks, creating a pending request, unless it has
already completed or become pending in the meantime. A pending request
cannot disappear without a grant; a grant cannot be followed by interference
before urgent completion. The existing busy and command-identity preservation
premises ensure this is the original issued command. Therefore its completion
successor is reached within

    F(H+1)+1 = 2(N+L+1)((N+1)(9+4N)+1)+1

modeled ticks. This counts idle ticks and activity of competing cores and
lines. It is a conservative upper bound, not optimal.

For N=4, L=2: F=14, H=125, grant <=1750 ticks, completion <=1765 ticks.
For N=4, L=3: F=16, H=125, grant <=2000 ticks, completion <=2017 ticks.

## Concrete verification

tools/bounded_scheduler.py constructs the scheduled transition relation and
freshly checks:

- backend initial/safety/induction and starvation premises, rank upper bound,
  and integer ghost-counter arithmetic;
- scheduler initial/inductive invariant, refinement to an existing backend
  step or backend stutter, and exact clock progression;
- existence of a selectable guard in every invariant state and constructive
  successors for managed guards (environment idle is always possible);
- pending line slots cannot skip service, busy nonpending core slots cannot
  skip both ask and completion, and urgent follow-ups must complete;
- every actual pending grant relation forces the recipient's urgent tag,
  including if transition formulas overlap;
- satisfiable initialization, with fail-closed result recording.

The invariant includes enabledness and busy status of every urgent recipient.
The checks use the original backend transition formulas and do not introduce
a new data update. The mathematical finite-window lifting is given above;
it has not yet been formalized as a Lean theorem.

Run from the repository root:

    python3 tools/bounded_scheduler.py --cores 4 --lines 2 --variant MESI \
      --candidate baseline --output-dir /tmp/bounded_scheduler

Repeat for MOESI, batch_ack, and other concrete counts. No new solver execution
was performed when this implementation was committed; the checker is not a
recorded passing certificate. Solver unknown or a failed gate invalidates the
corresponding claim. Existing results for the old scheduler remain separate.

## Limitations

The scheduler uses centralized access to enabled guards and an immediate
completion reservation. It is not a distributed hardware implementation,
does not establish physical latency or throughput, and restricts the rate
of unmanaged/environment events. It guarantees completion after architectural
issue only; pre-issue speculative retirement is not included. All-size
concrete backend verification and independent SMT proof replay remain open.
A later evaluation should compare throughput and concurrency costs against
the original nondeterministic scheduler, and investigate distributed
realizability and tighter bounds.
