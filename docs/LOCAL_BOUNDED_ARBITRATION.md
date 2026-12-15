# Local bounded arbitration and protected grant completion

This is an alternative to the globally cyclic bounded scheduler. The directory,
network lanes and CPU actors now have separate local transition relations.
The underlying MESI/MOESI state transitions are unchanged, but the
acknowledgement protocol and scheduling policy are restricted.

## Architecture

For N cores and L lines there are:

* L directory actors. Each directory uses the existing round-robin selection
  among queued read/write requests and services ready local protocol events.
* N*L logical network delivery actors, one per destination core and line.
  Each delivers an enabled message or idles if none is ready. These are
  logical lanes, not a requirement for N*L physical wires.
* N CPU actors. Each prioritizes a legal completion, otherwise a coherence
  ask, otherwise optional local architectural issue/speculative activity or
  an idle tick. A protected command has priority over all other activity
  of that CPU.

The actors do not share a global arbitration pointer. If more than one service
opcode is enabled at a directory or lane, the choice remains nondeterministic;
the rank proof covers every choice. The existing per-line request RR pointer
remains the mechanism preventing repeated bypass by competing requests.

### Receiver-held grant acknowledgement

A newly received grant for a pending request creates a reservation for that
line and recipient. The receiver withholds the grant acknowledgement until
its architectural operation (Read, Store, or either result of CAS) completes.
The existing directory transaction remains in phase 1 while waiting for the
acknowledgement, preventing a new transaction from revoking the permission.
The CPU prioritizes the protected operation at its next local tick. Completion
clears the reservation, permitting the acknowledgement to be consumed.

The reservation is represented by one integer per line in the model, with
at most one protected recipient. It can be implemented as a receiver-side
held-ack latch: the old gack bit is an acknowledgement obligation, while the
actual message becomes visible to the directory only after the latch clears.
This avoids requiring a directory to read an arbitrary remote CPU state.
The model does not implement a separate acknowledgement transmission pipeline.

Other lines can still grant, acknowledge and complete their own transactions
while this acknowledgement is withheld. A five-round initialized SAT witness
requires two distinct lines to have simultaneous protected grants, then
independent completions and acknowledgement consumption. A separate expected
SAT negative control demonstrates that the old acknowledgement step would
permit premature release from a protected state.

## Clock abstraction

Each actor ticks once per modeled round, in ANY order. Local actors may idle,
but cannot skip enabled managed service. This is an abstract bounded-clock
assumption, not a proof of arbitrary asynchronous physical link delivery.
It is strictly less restrictive in ordering than the prior fixed global
cycle: every permutation is permitted in every round.

The round mask is a verification serialization device. The implementation
exposes the separate local actor relations and a round-transition relation
that serializes them. The mask is not proposed as hardware-wide control.
Two conflicting operations must still serialize in this model; a proof that
physically simultaneous circuit updates refine that interleaving is not
included. Mapping the logical lanes to finite shared physical networks
requires additional arbitration and backpressure proofs.

## Mathematical waiting bound

Let H=(N+1)(9+4N) be the previous line-service rank bound, and
M=N+L+N*L the number of actors per round.

Fix a pending request. If a complete round begins without a held
acknowledgement on its line, at least one actor on that line is enabled.
Unless some line service already occurs, the enabled actor remains enabled
until its local tick, and must service a message. This is a new, explicit
actor-level enabledness-stability SMT obligation (not assumed from
individual opcode stability).

If the round begins with a protected grant, its receiving CPU must complete
by its local tick; the acknowledgement is released. If no line service
occurred, the next round therefore starts with no held acknowledgement
(a new hold requires a grant). Consequently, every two complete rounds
while the target remains pending without a grant contribute at least one
line service. The original nonincreasing rank with strict descent per
line service implies a grant within H such services. Including the initial
partial round, the grant successor is reached within (2H+1)*M serial ticks.

A busy nonpending command either completes, asks, or becomes pending by its
next CPU tick (at most two round lengths away). A grant cannot be revoked
before the protected completion, and the recipient's next tick is at most
two round lengths away. Busy persistence and command-identity preservation
ensure the completion belongs to the original command. Hence the successor
of its first completion is reached within

    (2H+5)*M serial ticks

from any busy state. Equivalently this is at most 2H+5 round lengths in the
bounded-round abstraction. It counts idle ticks and interfering activity,
not physical processor clock cycles. The bound is conservative; no
optimality or improvement in throughput is asserted.

For N=4, L=2, M=14 and H=125, giving a grant bound of 3514 serial ticks
and an architectural completion bound of 3570 serial ticks (255 round
lengths). These numbers are derived, not measured. The purpose of the
alternative architecture is concurrency and local realizability, not
necessarily a smaller conservative serial-tick bound.

## Reproduction and proof status

Run:

    python3 tools/local_bounded_arbitration.py --cores 4 --lines 2 \
      --variant MESI --candidate baseline --output-dir /tmp/local_bounded

Repeat for MOESI, batch_ack, and other concrete sizes. The runner checks
fresh original backend safety, rank and command-progress premises, and:

* reservation initialization and preservation, backend refinement;
* local choice totality and constructive managed-action successors;
* pending line enabledness, actor-level stability, non-skippable service;
* protected actual grants and pending departures, reservation persistence,
  forced CPU completion, and no premature acknowledgement consumption;
* independent round-clock progression and nonvacuity;
* initialized concurrent protected-grant witness (at least two cores/lines)
  and a premature-release negative control.

An unexpected solver answer or timeout fails the run. The arithmetic and
finite-window lifting argument above is mathematical, not a new Lean
kernel theorem. No fresh concrete run has been performed as part of these
commits; the checker and proof argument are a new verification target,
not recorded passing results. Concrete obligations are size-specific.
Prior passing safety/starvation records remain separate.

## Limitations and next evaluation

The proof concerns issued architectural operations, not speculative
retirement before issue, cache replacement, finite shared-channel
backpressure, a real network routing implementation, arbitrary clock
stoppage or RTL. A local clock assumption remains necessary for elapsed
bounds: if a physical component can stop indefinitely, no finite
wall-clock guarantee follows. Per-actor service is enforced by the abstract
tick rules, rather than assuming fairness of individual protocol events.
To assess a hardware design, implement shared-link arbitration with
bounded queues and establish a refinement to this local abstraction.
