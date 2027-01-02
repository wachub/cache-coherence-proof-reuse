# C35 — online allocating requests, architectural completion and bounded interference

## Scope and status (2027-01-02 IST)

C35 is the integrated successor of C34 and the P2 completion/local-composition
contracts. It is a separate candidate executable transition system in
`tools/online_allocating_requests.py`; the frozen C26–C29 and C30–C34 modules
are unchanged. It has 130 actual transition labels. Multiple allocating
load/RFO commands per core share the same physical direct-mapped cache slots;
the old architectural publication lane remains authoritative. A completed
allocating read may now directly retire its architectural head using an
optional checked receipt. A store's RFO warms its actual cache permission,
but is never itself a store publication. The original buffer-ticket and
current TSO/PSO eligibility checks govern actual store publication, including
when more RFOs are active.

The model uses symbolic finite N,L,D,C,R,Q,P,G,J, nonnegative K and T
(allocating TBE capacity), and nonnegative receipt capacity H (called rh_h
in the SMT); previous admissibility conditions and mode choices hold.
At most one active TBE per core and line, distinct private slots for distinct
reserved residents; other cores can contend for the same leased line. A
conflicting valid or protected private victim is not newly allocated by the
optional engine; the existing authoritative foreground retains the ordinary
bounded replacement/writeback path. H=0 disables receipt storage. T=0
disables the allocating extension; the exact C32 source remains available.

**Important design choice:** this is bounded online admission, not a promise
to admit every optional speculative offer. A filled credit is a real request
and must complete, even if its consumer becomes stale. Architectural heads
and accepted stores have bounded service through the reserved original lane
or validated shortcut, independently of optional offer acceptance. No
independently competing architectural store commit agents, finite shared
physical NoC for the overlay, cancellation of an in-flight coherence
command, arbitrary coherence features, or P3 claim. The existing finite
physical FIFO option still covers the original source transport.

## Four-stage constructive clock and local ownership transfer

For T>0 repeat exactly:

1. Source opportunity: execute any legal exact C32 step, or a checked
   receipt-retire CPU step. A skip is possible only while some valid line
   remains leased.
2. Visit one core/TBE slot, using a persistent round-robin cursor. Accept a
   legal credit or skip. An unleased line is taken and credited atomically
   using the already checked local snapshot patch. A leased line may admit
   another core's compatible request if its resource/slot guards permit it.
3. Service precisely one scheduled directory/receiver/CPU actor of the
   permission engine, or skip an unleased line. The CPU actor cannot omit
   issue of a matching credited TBE.
4. Return the just-visited line if locally ready (no transaction, reverse
   binding, busy command or nonzero op), otherwise skip return. Advance
   the service cursor modulo A=L*(2N+1).

There is no batch-admission scan before service, global batch-start copy or
global pool-empty barrier at a source opportunity. Every successful source
step resets the finite admission-charge map. Between source steps, a credit
sets a previously false bit for its (core,line), and no other step clears
that bit. The optional admission guard does not read the abstract memory
reference. Conflict guards protect actual line/slot authority and preserve
the old source snapshots, including the auxiliary invariant that a resident
leased source snapshot retains its matching reserved overlay tag.

This deliberately conservative arbitration allows continuous replenishment
while the foreground advances; if the foreground is delayed, repeatedly
charging the same core/line is forbidden. It may pessimistically drain all
leases in a worst-case interference interval. It does not impose a global
drain as a normal transition guard or require that unrelated requests have
completed before returning a line or executing an enabled foreground step.

## Actual receipts and architectural refinement

On the actual completing read, the existing event gives the ID, epoch and
address; physical version and version-token payload are captured in an
optional overwriteable H-entry receipt cache. The capture occurs only on
the read completion rule, not on a permission-only RFO completion. Release
of a TBE is unconditional on receipt space or architectural consumer
liveness. No stale ID is reused by the ROB; historical versions remain
immutable. A receipt may lose freshness, so an actual direct-retirement
transition requires the matching current ROB-head ID, recomputed address,
a coherent physical cache hit on an unleased line, exact current cache
version, legal load at stage zero, no conflicting store-buffer alias, no
active source command or replacement plan, and the old optional-issue
credit rule. It uses the original architectural register/retirement/ROB
patches and actual CPU clock; a nonempty buffer spends its optional issue
credit. It starts the old transport/window phases just as an ordinary
source CPU tick. The existing architectural path is not removed or guarded
on receipt availability; H=0, overwrite, miss, stale version, invalid ID
or a conflicting guard leaves that fallback available.

All 97 original C32 alternatives retain their actual transitions under the
C34 source arbitration interface. New local actions stutter the independent
C29 architectural projection. The new receipt-retire action is checked
against the independent C29 load-memory rule, including its result, and
preserves the old component invariants. The old store-publication cases
still use the actual latched store-buffer index, current PSO eligibility
and exact ticket-compaction relation; no RFO completion changes reference
memory. This is trace inclusion in the same reference TSO/PSO mini-ISA,
not an ISA/language/security equivalence.

## Source-bound proof organization

The gate pins the C26–C34 evidence transitively and the exact previous P2
contract manifest. It checks actual C35 catalogue coverage; source formulas
are retained exactly, not sampled by representative labels. The symbolic
suite checks the control/lease domain, credit charge freshness, all local
actor successors, full actor-domain and CPU/network/directory guard
coverage, pool/permission/identity updates, current and snapshot tag
capacity/exclusion, old-source and leased-line coherence, local return
preservation and old-source transport/endpoint frames, WT escrow and
RAM/shared-cache payload, architectural projection stutter, receipt
capture/frame, disjunctive ID/history effects, independent load reference
and actual receipt progress/credit/clock interfaces. Arbitrary observations
rather than fixed cardinalities instantiate universal premises. The prior
proofs supply the frozen source totality/rank/architectural contracts
where their applicability interfaces are checked here. For local take,
credit is explicitly composed with the prior pure take map. For return,
the exact prior local writeback map is used, with the new phase clock.

This is SMT-checked local inductive/interface and constructive enabledness
evidence plus mathematical composition, as in C28. It is not a new
independent kernel-checked temporal proof object. The optional receipt
transition need not be enabled for totality. In the source phase, if any
lease exists the skip is legal; if none exists every C34 access guard and
source arbitration conjunct is vacuous or follows from old source
capacity. The inherited C32 constructive totality then gives a step.
In the admission phase skip is total; service uses exact TBE actor
totality or unleased skip; return uses complementary guards. These
observations establish no terminal deadlock for the intended invariant
domain, including halted cores (their stores can remain pending).

## Quantitative composition

Let A=L*(2N+1), the number of distinct service actors. For T>0, one
complete four-stage cycle lasts four actual ticks and visits one service
actor; any specified actor is visited once per complete A-cycle sweep.
The admitted TBE retains its exact line/op/epoch/origin until completion.
A fresh credit does not consume that occupied actor's service or change
its busy line, and local return is disabled while a reverse binding
exists. Existing source actions, other-line actions and receipts preserve
its line controller. Thus the source-pinned per-line pending rank/Need
and busy-command bound 8N+13 rounds applies after mandatory issue; allow
two additional sweeps for initial credit/actor alignment. One conservative
bound from actual credit to actual matching release is

    B_req = 4*A*(8*N+15)+4.

This is for every admitted request, including wrong-path/stale origins,
not optional uncredited offers. No new fairness assumption is needed.

### Bounded interval with no foreground step

If there are no new credits, every existing credited or active TBE
completes by the above round accounting (in parallel, not summed over
TBEs). After all commands complete, the residual directory ack can
release within at most the remaining service sweep overhead; each locally
ready line returns on its mandatory return stage. The conservative
C33/C34 8N+20-sweep budget covers issue, service, residual release and
return; add two cycles for boundary alignment:

    G = (8*N+20)*A + 2.

A stretch of G complete credit-free cycles without a source success
therefore drains the previously leased lines and makes source skip
illegal. Between source successes there are at most M=N*L successful
credits, because each one charges a distinct finite core/line pair from
false to true and no skip or local action clears a charge. This holds
regardless of T or how the optional offers are chosen. Divide a
source-free interval into gaps separated by the at-most-M credit cycles.
If no gap has G credit-free cycles, its length in complete cycles is at
most M+(M+1)*(G-1)=(M+1)*G-1. The scalar envelope and phase arithmetic
are also checked. Including partial cycles, every next source step
occurs within

    E = 4*((N*L+1)*G+1)  for T>0,
    E = 1                for T=0.

This is a worst-case upper bound (intentionally loose). It is a finite
interference charge, not an assumption that admission or the environment
eventually stops globally.

### Architectural heads and buffered publications

The underlying C32 source/transport/window clock contracts still apply:
the inserted local actions frame their clocks and request state;
return changes no active old busy target, wait victim or old transport
packet. The direct receipt CPU step satisfies the old architectural
event-counter/head and store-credit constraints and consumes an actual
old actor turn; no unbounded optional shortcut can displace store drains.
Let R0=N+L+N*L+L*D, B0=8*N+13, H0=(Q+3)*B0+17*Q+75,
U0=24*N+110, V0=Q*(K+1)*U0 from C28. Let X=0 in the abstract transport
mode and X=18*N*L+18 with explicit C31 transport. C32's additive
factor is F32=1+X+N*(J-1). Transferring the old bounded episode
composition through the exact new service/receipt/frame interfaces yields
the conservative tick envelopes

    next architectural head retirement/trap: E*F32*H0*R0
    same accepted store ticket publication:  E*F32*V0*R0
    head enqueue then coherent publication:  E*F32*(H0+V0)*R0.

These are symbolic in all admissible sizes including T (zero bypass versus
positive T; the bound does not grow with T at fixed N,L because each
core-line can hold at most one TBE). They depend on the actual forced
logical clocks, not on physical cycle delays, network link latency, or
fairness of external speculative offers. The proof is source-bound local
SMT checks plus explicit finite-domain/temporal reasoning; the bounds are
derived, not independently kernel-certified. The exact prior frozen
theorem is not being silently applied to a different step relation.

## Verification and initialized witnesses

770 new symbolic checks, 767 UNSAT and three intentional SAT mutant
controls (removed receipt identity, removed charge guard, omitted inverse
release). The mutants are local witnesses, not initialized counterexample
traces. 16,559 independently checked UNSAT trace obligations across four
carried-initial-state executions:

| Witness | Actual ticks | Checks | Observed behavior |
|---|---:|---:|---|
| Allocating read | 149 | 1,821 | Real TBE credit, completion, local return and direct receipt retirement |
| H=0 fallback | 229 | 2,892 | Same allocating request, then ordinary retirement with no receipt |
| Two RFOs | 441 | 5,923 | Two concurrent same-core allocating RFOs and foreground store publication |
| Rolling return | 441 | 5,923 | One line returns with another TBE active; subsequent store publishes while that TBE is active |

The rolling trace publishes lines 0,1,2 with respectively 2,1,0 other
allocating TBEs occupied. It includes admission while another TBE is
occupied and 60 source steps with active TBEs. These witnesses are small
configurations; they do not serve as the parameterized proof. Total
17,329 checks, no unknown in the final evidence.

Replay with pinned Z3 4.13.3.0:

```sh
python3 tools/online_allocating_requests_gate.py --work-dir /tmp/c35 --jobs 6
```

[Coverage manifest](../proofs/evidence/online-allocating-requests/online-allocating-requests-coverage.json).
All previous controller sources are preserved. Freeze this architecture at
the P2 objective of bounded multiple outstanding allocating requests,
checked retirement and ordered publication, with the explicit scope
restrictions above. More general independent committing agents,
unrestricted resource acquisition or shared finite overlay interconnect
are not covered and must not be inferred from this result.
