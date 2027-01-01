# C31 — Optional bounded communication by batch transport refinement

**Status:** separate C30 extension; source-bound SAT/SMT premises and explicit mathematical composition, not independent kernel mechanization. The old parameterized controller and C26–C30 evidence are unchanged. This is a deliberately conservative transport design, not a generic network-on-chip.

## Configuration

`tools/configurable_transport.py` wraps the actual C30 transition catalogue and exports `initial()`, `transition()`, `declarations()`, `catalogue()` and the new invariant/rank helpers. All frozen parameters and admissibility conditions remain. For arbitrary positive N cores and L memory lines:

| Mode | Parameters | Semantics |
|---|---|---|
| Abstract | `nt_mode=0` | Exactly one C30 tick per step, no transport microsteps. |
| Explicit unbounded | `nt_mode=1`, each `nt_cap[k]=0` | FIFO messages and reception events; no fullness test for any queue. |
| Explicit finite / mixed | `nt_mode=1`, any `nt_cap[k]>0` bounds that queue; zero on any other queue means unbounded | Per-type independent integer capacity, capacity-one included. |

There are nine FIFO types, in the order `rqR, rqW, inv, recall, grS, grM, ack, gack, wb`. Requests, snoops, grants, acknowledgement classes and writebacks therefore have individually configurable capacities, not equal assumed sizes. Zero is a sentinel for infinity, **not** a literal zero-entry queue. Negative capacities are inadmissible. FIFO slots store the line, core, version and interpreted integer payload (version/data are zero for control-only messages). A FIFO of capacity B uses only the live prefix of B entries; inactive SMT array indices are not physical slots. The dense shift implementation is intentionally simple, not an efficient ring-buffer RTL design.

## Composition interface and scheduling

The C30 logical message lanes remain **one-entry endpoint reservations per type, line and core**, not an additional unbounded physical FIFO. The interpretation of an architectural step is:

1. At READY, take exactly one enabled C30 actor step (all 87 actual cases, unchanged). Set `nt_source_tick=true`. In explicit mode compute the finite due bitmap: the poststate lane is live and its flag rose or its version/interpreted data changed. Thus a source-visible new/changed packet is staged. Identical retained logical packets are not sent again; no distinct internal sends inside an already-atomic C30 macro are claimed to be modelled.
2. Freeze **all 97 persistent C30 fields**, including old logical scheduler clocks, until the transport epoch completes. Traverse each type's L by N endpoint lanes in lexicographic order. Skip a non-due lane. Otherwise append to that type's FIFO if capacity permits (unbounded bypasses the test). If full, deliver the oldest packet, free its slot and retry the same lane next microstep. During a class, only that class's queue may be nonempty.
3. Drain the current FIFO in order before advancing to the next class. A dequeue produces the exact packet as a reception event, sets its `nt_received` bit and immediately frees one credit. The receiver has a previously reserved per-lane endpoint; it does not need to issue another message to absorb this one. It cannot execute its C30 protocol handler prematurely because **every** old actor is frozen. Only when every class finishes may the next old actor tick execute.

For B>0, the credit is defined as B minus occupancy. This is an immediate-return credit contract, not a model of asynchronously transmitted credit packets. In explicit mode the old state represents reserved/in-flight/received logical lanes; the receipt tag certifies delivery before the next source tick. Old source event fields on transport-only steps have no architectural meaning: observations are gated by `nt_source_tick`. Transport receipt events are new, hidden in the C29 architectural projection. Abstract mode does not run the scan/drain phases.

This design deliberately serializes the transport and controller and reserves endpoint resources ahead of time. It does not silently assume that a blocked sender will eventually have space: the transition serving a full queue actually makes space and is forced by the guards. It supports arbitrarily many cores/lines, speculative execution as in C30, and arbitrary finite/infinite queue capacities, not arbitrary interconnect policies.

## Pointwise invariant and constructive lifting

Projection erases transport state/events and is identity on C30 physical state. Fresh transport fields are deterministic assignments of a C30 successor; hence every legal C30 step lifts (no queue-capacity guard at READY). Every microstep is exactly the frame on all C30 persistent fields. Source projection and constructive lifting are structural checks on the actual generated relation; no source transition is individually re-solved from scratch. C30 and preceding evidence are pinned by SHA-256 and checked for source correspondence.

Induct the following transport invariant over arbitrary valid type, line, core, and physical slot:
- canonical control phase/cursor, nonnegative occupancy, occupancy <= B for each finite FIFO, inactive classes/READY empty; abstract mode only READY;
- due packets correspond to live source lanes and receipt implies due and scanned; active live entries are valid unreceived due packets carrying frozen source version/data, and before the scan cursor during SCAN;
- strictly increasing line/core identities in the FIFO, which excludes duplicates;
- coverage: each due, scanned but unreceived lane has a live FIFO slot with that identity.

Coverage is an existential invariant, checked with an explicit old witness index. When a lane is appended, the old tail is its witness; when a head is delivered, each other queued witness shifts down by one; a previously scanned unreceived lane otherwise retains its witness. The popped lane is received, so its existential obligation disappears. At READY all lanes are scanned and every FIFO is empty, so coverage forces every due lane to have been received. The clear-on-new-epoch bitmap is sound because the previous epoch has completed. Initial state and all five guards/assignments satisfy the component obligations; witnesses and source reset are actual expressions rather than additional nondeterministic assumptions. The exact old directory `backend_start_rqW` assignment is also checked to produce a new invalidation for any other previously un-invalidated post-prelude sharer.

## Time-dilated bounded progress

Let t be the current type (0..8), a the line cursor, c the core cursor, b the active FIFO occupancy, and m=(L-1-a)N+N-c. On SCAN define

    R = 2(8-t)NL + 2(9-t) + b + 2m

On DRAIN define

    R = 2(8-t)NL + 2(9-t) + b - 1

At READY R=0. Start of an explicit epoch has R=18NL+18. The SMT premises prove positive rank off READY, upper bound preservation and strict decrease on each of skip, enqueue, full-backpressure dequeue, drain dequeue and next-kind, using separate nonnegative polynomial-factor facts. At a full positive-capacity FIFO occupancy is positive, so service is enabled. The phase/guard coverage establishes a constructive successor (all new next-state fields are assignments) at every non-READY state. The rank therefore forces return to READY within H=18NL+18 microsteps. All old actor successors are enabled/liftable at READY by C30/C27. There is no extra scheduler fairness premise for the transport.

**Composition theorem (derived).** Every initialized extended trace projects, after erasing non-source transitions/events, to an initialized C30 trace. Conversely every legal C30 trace can be lifted by the finite deterministic transport between source steps. In infinite runs strict rank descent forbids infinite transport-only stuttering. Each next source tick occurs within H+1 extended transitions, even starting in a partially completed epoch, since its residual rank is <=H. Thus every C30 bounded source-event guarantee of B source ticks becomes at most (H+1)B extended ticks. This applies to old busy/head/store endpoints, which are source events, not delivery of the final packet after that event. If an application wants that final transport batch to drain as well, add H.

Let T=N+L+NL+LD, W=1 in abstract mode and W=18NL+19 in explicit mode. The inherited C28/C30 bounds become:

| Endpoint | Upper bound in extended model ticks |
|---|---|
| Busy backend command | W T (8N+13) |
| Architectural head retirement or trap | W T ((Q+3)(8N+13)+17Q+75) |
| Accepted live buffered-store ticket publication | W T Q(K+1)(24N+110) |

These are coarse bounds uniform in all queue capacities, including 1. The conservative scan counts all lanes even if not due; early drains and final drains share the same rank budget. The number of transport ticks in the three test capacities happens to be equal, which is not a measured physical latency or throughput claim.

Inherited: C26 coherence, payload and architectural safety; C27 constructive deadlock freedom; C28 bounded progress and its exact endpoint/admissibility scope; C29 one-way mini-ISA TSO/PSO architectural trace inclusion; C30 all-WT shared finite hierarchy safety. These transfer by the proven source-step interface, stutter refinement and finite rank, not by assuming the original tick bound in a resource-limited network.

## Evidence and replay

```sh
python3 tools/configurable_transport_gate.py --work-dir /tmp/c31 --jobs 6
```

**377 fresh conclusive checks**: 86 symbolic/control (81 UNSAT and five expected SAT), 291 component trace (147 UNSAT and 144 SAT), zero uncovered; all 87 inherited cases checked structurally and all five transport cases checked. Use Z3 4.13.3.0. The gate pins C30 and C26–C29 evidence, regenerates every symbolic/trace formula, verifies raw statuses and SHA-256s, checks the recorded compact index and rejects any missing/UNKNOWN/unexpected result. The component tests initialize a four-core, one-line transport epoch containing three real invalidation packet descriptors. The same three recipients (0,1,2) are delivered in order in capacity 1, 2 and unbounded modes; occupancy peaks at 1,2,3 and full-queue service occurs 2,1,0 times. Both enabledness (SAT) and exact predicted successor (UNSAT of disagreement) are checked against all 48 actual transport microsteps per run. These are initialized **transport-component** traces, not three full-architecture program traces. The source broadcast implication is separate. Negative SAT controls show overflow without the credit test and loss of a needed packet if skipped. See [coverage](../proofs/evidence/configurable-transport/configurable-transport-coverage.json) and [query index](../proofs/evidence/configurable-transport/configurable-transport-index.tsv).

## Explicit limits and next work

- No full physical NoC, topology/routing, multiple concurrent queue classes' service, competing ports, delayed credit return, cyclic receiver dependencies, asynchronous independently scheduled endpoints, arbitration between successive transactions, or interleaving of protocol execution and transport. The clean endpoint reservations and epoch serialization are architectural choices.
- There is still one backend command outstanding per core. Speculation/ROB/TSO/PSO are inherited only for the exact frozen mini-ISA; shared finite levels remain direct-mapped, non-inclusive, all-WT with atomic hierarchy access macros.
- Capacity values are symbolic for every class; the finite lane staging/receipt metadata is O(NL) per type and is openly accounted for. The network can not accept new source sends mid-epoch. Storage/throughput optimality, physical clocks, RTL, full commercial ISA and independent kernel-checked SMT/temporal composition are not proved.
- This closes the simplest configurable single-command finite-transport foundation, **not** all of P3 in the roadmap (integrating resource dependencies with P2's multiple outstanding transactions is open). C30 and old abstract options remain independently usable. Do not claim novelty or benchmark speedup.

