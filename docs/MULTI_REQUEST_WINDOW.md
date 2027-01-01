# C32 — Integrated multi-request window (conservative P2 milestone)

**Scope:** real overlapping backend requests in the frozen C31 architecture, with one authoritative allocating command and a symbolic window of nonallocating coherent reads. This is a separate verified architecture, not closure of the full multi-allocating-TBE P2 target. It preserves the C26–C31 sources, memory-consistency theorem and architectural endpoints.

## Interface and architecture

`tools/multi_request_window.py` exports `initial()`, `transition()`, `catalogue()`, `decls()`, component invariants and ranks. Its base is the actual C31 transition catalogue (87 C30 source cases and five transport cases). All old static configuration restrictions remain, including C30 finite clean WT shared levels, selected private WB/WT, MESI/MOESI, TSO/PSO and actual frozen mini-ISA/ROB. New parameter `J >= 1` is the **total per-core command capacity**:

- Slot zero is reserved for the existing authoritative allocating read, write/store-drain, CAS or original speculative miss. Its actual busy/target/op state is unchanged. The per-core foreground generation increments on the actual idle-to-busy boundary.
- Slots 1 through J-1 are independently occupied by actual nonallocating read-around requests for ROB loads. Each captures a line and dynamic ROB ID. At most one occupied probe per core/line and per core/ROB identity; the inverse line-to-slot map and persistent per-slot generation provide resource and matching identity. A foreground operation to the same address may coexist: a read-around request obtains no coherence ownership and publishes nothing. Candidate readings can therefore become stale; they never authorize architectural effects.
- The new port has one bounded request and reply record per TBE, and one retained result latch per slot. It does not allocate an L1 line, consume an L1 replacement slot, hold a directory grant, generate invalidations, or occupy C31's old shared FIFOs. Thus the original direct-mapped L1 and finite shared caches remain unchanged. This deliberately adds an independent coherent nonallocating read port with an atomic authority sampling step; it is **not** a physical NoC or asynchronous owner/response arbitration model.
- Admission is optional for eligible incomplete ROB loads, using the actual old dependency/address/miss and no-older-store/CAS/fence guard. It can run while a normal allocating command, including a store drain, is active. An earlier read-around result may also supply a dependent speculative load's operand: construct a local read-only view of the old ROB done/value arrays for the exact live producer identity, then apply the same original dependency/miss guard to that view. No old ROB field is written by the view. The old youngest-producer rule and barrier checks still apply.
- Actual samples read the current authoritative token and payload. If the physical RAM version is current, use `sc_ram_v/sc_ram_d`. Otherwise use the dirty M/O owner token or its outstanding writeback token and the old private-version payload interpretation. The source line invariant and C30 RAM invariant prove that at least one is available and returns the current coherent value. This is **not a read of w_ref as an oracle**.
- Each sample captures immutable `(core, slot, generation, ROB id, address, version, data)`. Different requests can take different paths: a current RAM sample may enter ready-response immediately; a dirty-owner/writeback sample or a request with the optional one-round extra trip enters delay first. Response arrival checks the exact generation/ID/address. Live ROB identities receive a candidate latch; retired/flushed IDs discard the candidate, but still release the exact slot and line reservation. This is drain-to-completion, not arbitrary external-packet cancellation.
- At authoritative old load retirement (including buffered forwarding), a retained candidate can be selected only for the exact current ROB head ID and actual address. The commit-value mux selects the candidate only when equal to the authoritative old result; otherwise it selects the authoritative result. The original architectural execution and retirement remain unchanged. The dependent view can unlock additional speculative read-around work, but **there is no demonstrated architectural load-latency improvement**: the old authoritative load still executes.

This gives genuine multiple outstanding requests at one core and allows one normal write/CAS plus concurrent read-around requests. For J=1 there are no additional slots and the base behavior is exactly C31. The previous CHI-inspired TBE backend's inverse-map and persistent-generation *proof patterns* are reused; its independent allocating line backend is not substituted wholesale into the processor. Multiple concurrent **allocating** demand/ownership requests, multiple simultaneous write/RFO/CAS commands, shared physical-port contention, and integrated P2+general P3 remain open.

## Actual scheduler

For an old C31 step, require the new scanner READY. Preserve the entire actual base disjunct; the new extension is a deterministic assignment to disjoint state. If the C31 step finishes at C31 READY and J>1, start a new window scan. While C31 is transferring its old FIFO messages, the window remains READY and does not start a scan.

The scanner visits cores 0..N-1 and slots 1..J-1, once each in lexicographic order. Exactly one of five window transitions is taken at each visit:

| TBE state | Transition | Effect |
|---|---|---|
| Free | skip | Optional admission is not guaranteed |
| Free with eligible unique ROB/line | admit | Reserve identity/line, create pending request, increment epoch |
| Pending request | sample | Capture coherent snapshot, enter ready or one-trip delay |
| Delay | delay | Make the response ready |
| Ready response | reply | Validate tag, record or discard candidate, release exact slot |

Every scanner transition frames all 108 persistent C31 fields, including actual cache/directory/architectural state, clocks and old transport arrays. It sets old source/transport event markers false. Only one phase is active at a time. The scan cursor advances irrespective of occupancy or whether an optional admission is possible. No proof assumes that a full demand pool eventually has an externally supplied credit; the reserved authoritative slot and forced admitted service avoid that dependency.

## Compositional invariant and matching proof

Use the previous checked C31 theorem on the identity projection that erases only new window fields/events. The fresh proof has four interfaces:

1. **Exact structural source preservation.** All 92 inherited C31 cases occur verbatim in the actual new relation, conjoined only with READY and deterministic disjoint assignments. The five new steps exactly frame the entire old persistent state. Every old source step lifts from READY; no old guard, eviction policy, ROB action or memory-ordering rule is strengthened. Source observation is still `nt_source_tick`, explicitly gated on new microsteps.
2. **Tagged pool invariant.** At any valid extra slot: state in 0..3; nonnegative generation; occupied implies valid line/ID and inverse mapping; result implies free, data/version/tag history match; active response implies matching generation/ID/address. Conversely a valid reverse entry names exactly an occupied slot bound to that line. Pointwise uniqueness and exact updates ensure no overbooking/reassignment of an occupied identity. Slot zero is outside the extra-slot domain. A freed/retired ROB identity cannot leak a slot. A wrong-generation response cannot use the reply guard.
3. **Immutable history, not a stability assumption about current memory.** At sample, a checked authority formula produces current version and payload. Source writes can intervene before response. Extract the *exact* `g_latest_n` and `w_payload_n` assignments from every inherited case, group identical pairs, and check monotone latest plus immutability of a previously existing version token. There are three classes covering all 92 cases: frame (81), store publication (10), successful CAS (1). Only the live response/result states require the historical data invariant; do not assume stale free-slot metadata satisfies it. Thus a delayed response remains a valid historical observation even if no longer current. Validation does not confuse historical correctness with architectural permission to retire.
4. **Private candidate view.** Overlay a single returned, matching dynamic producer on the read-only ROB operand view; apply the actual existing miss guard. Without a matching producer the guard/address are exactly the old expressions. The overlay does not modify the original ROB. All extra effects erase from the architectural TSO/PSO projection; same-address or wrong-path snapshots cannot alter source publication, load results or precise traps. A positive SAT dependency control uses an actual unready old producer and a matching result to enable a new predicted-address load; this is a component state, not a full-program dependent-chain trace.

At every non-READY window state either FREE permits skip, request has a current authority by C26/C30, delay has mandatory next stage, or response has exact matching tag by the pool invariant. Deterministic guarded assignments construct the next state. Thus totality is a consequence of source totality plus this fresh local choice theorem. In particular, blocked admission cannot delay slot zero or any occupied read.

## Quantitative theorem: additive phase composition

Let M=N(J-1) be the number of additional slot visits in a complete scan. At scanner core c and slot j, with c=0..N-1 and j=1..J-1, the remaining scan rank is

    r_window = (N-1-c)(J-1) + J-j .

At READY this is zero; start rank M. Each microstep decreases by exactly one. A pointwise visit lemma proves that the scanned prefix changes by precisely the selected (core,slot) pair. Every valid slot is visited exactly once; free-slot skip does not starve the foreground.

Let H=0 for abstract C31 or H=18NL+18 when C31 FIFO transport is enabled. C31's own nonnegative decreasing rank r_transport is zero at READY and bounded by H. Instead of multiplying independent time-dilation factors, reserve the whole *future* window budget during a transport phase:

    R = r_transport + r_window + (M if C31 is not READY else 0).

The phases are mutually exclusive. During C31 transport, r_window=0; strict decrease of r_transport decreases R. The final transport step hands the reserved M to the newly initialized scanner without increasing R. During window service C31 frames, so R decreases by exactly one. R<=H+M, and R=0 iff both are READY. These arithmetic/interface premises are checked using the already bound C31 rank theorem and the actual new phase-start/scan assignments.

**Derived end-to-end theorem.** The next old C30 source tick occurs within

    D = 1 + H + N(J-1)

combined steps, from any reachable state. Thus the original C28/C30 busy/head/store source-event bounds are multiplied by D, and J=1 recovers the exact C31 result. For T=N+L+NL+LD as in C28 (here D in T denotes old hierarchy depth, not the newly named multiplier), write A=1+H+N(J-1) to avoid conflating parameters:

    busy command       <= A*T*(8N+13)
    head retire/trap    <= A*T*((Q+3)*(8N+13)+17Q+75)
    live store ticket  <= A*T*Q*(K+1)*(24N+110)

Any two successive visits to an extra slot are separated by at most A combined steps. After admission an accepted probe requires at most three visits (sample, optional one-visit delay, reply); its matching receipt or wrong-path discard occurs within 3A steps. No bound on optional pre-admission (opportunistic speculation) is claimed. No external fairness is introduced beyond the old scheduler; phases give constructive bounded service. Infinite projection cannot disappear into infinite scanner/transport stutter.

The two-layer additive rank construction is reusable for exclusive sequenced extension phases; it does *not* license adding bounds for overlapping/cyclic resource dependencies.

## Evidence and reproduction

```sh
python3 tools/multi_request_window_gate.py --work-dir /tmp/c32 --jobs 8
```

**4,872 fresh conclusive SMT checks**: 107 symbolic/control (102 UNSAT and five expected SAT) and 4,765 initialized trace obligations (all UNSAT), zero uncovered. Z3 4.13.3.0. Gate pins the exact C31 evidence digest and all inherited source/proof hashes. It validates every actual case, exact generated symbolic query, exact positive trace witness and raw solver status. The repository stores the complete summary, exact historical assignment coverage, and grouped SHA-256s of all ordered query-index rows; replay/CI produces the full per-query index and raw SMT artifacts. No UNKNOWN is accepted.

Two initialized integrated executions use one core, three lines, ROB=3 and J=3 in C31 abstract mode, with two distinct extra addresses. In the first, a real allocating load overlaps both read-around requests; in the second a real allocating store-buffer drain overlaps them. Both reach three active commands on the same core. Slot 1 (ID 1/address 1) is admitted before slot 2 (ID 2/address 2); slot 2 completes first because slot 1 takes one additional response trip. In the first program both later load retirements select the matching candidate only after the old authoritative result agrees. The second trace stops after the overlap and two probe completions; it does not assert that the full mixed program halted. Exact predecessor/successor state continuity and every selected actual disjunct are checked using concrete witnesses with arbitrary SMT array indices, not finite-domain evaluation alone.

Negative controls: stale-generation acceptance when matching guard is removed, inverse-reservation leak when release is omitted, and a non-advancing scanner that would starve source ticks. Positive stale-ID discard and dependency-admission controls are component states, not initialized program traces.

## Scope boundary and continuation of P2

C32 verifies a useful **restricted integrated multi-request architecture**, not the originally proposed full replacement by allocating multi-TBE MESI/MOESI. The original architecture's one authoritative publication/ownership-acquisition lane is intentionally reserved. Extra concurrent loads do not allocate cache lines; their coherent samples use a dedicated atomic authority port. No claim of concurrent allocating write misses, multiple simultaneous RFOs, generalized physical request queues for these probes, physical timing or performance speedup. Under C31 finite mode the *old* messages have verified configurable FIFOs, while the extra port uses its per-slot request/reply records and separate bounded scanner service. General P2 and integrated P3 remain open. The temporal and trace assembly is mathematically derived from source-linked SMT premises, not independently kernel checked.

To pursue full P2 next without disturbing this result, replace this conservative authority/commit interface with allocating per-line TBE instances and prove resource ownership at the shared direct-mapped L1 slot, correct store-buffer publication order across active writes, and exactly tagged response retirement. Reuse the identity/immutable-history and additive phase contracts wherever the new implementation really satisfies their premises. Do not merely change the old busy bit or infer that the independent multi-TBE backend already verifies the combined ISA.

