# Architectural frontend, speculative validation, and bounded eviction

## Verified scope

The new transition model is an explicitly defined **mini-ISA**, not a complete commercial ISA. It extends the existing symbolic MESI/MOESI, WB/WT hierarchy, TSO/PSO store buffers and persistent-offer controller. Programs and register files are symbolic arrays; program length P and register count G are arbitrary positive integers, and N,L,D,Q,K retain their previous symbolic meanings. The arithmetic is mathematical integer arithmetic, not fixed-width ISA arithmetic.

The first integrated regression passed 1,798 obligations (1,327 previous, 19 quiescent eviction, 326 mini-ISA, 126 bounded eviction-service checks) at commit 09408e30a5dd5d81a0f7d1c5fc22a4deb25f2d98 in [CI run 49656343224](https://github.com/wachub/cache-coherence-proof-reuse/actions/runs/49656343224). Counts include expected SAT controls; UNKNOWN is not accepted.

## Instruction semantics

Opcodes: 1 LOAD, 2 STORE, 3 CAS, 4 full FENCE, 5 ADD, 6 BRZ, 7 TRAP, 8 HALT, 9 ERET. Register operands are normalized modulo G. ADD computes ra+rb+imm; memory address is ra+imm (fence uses dummy address zero); STORE data is rb; CAS compares rb and replaces with rc, returning old data to rd and a success flag. BRZ selects absolute imm when ra=0, otherwise PC+1. Bad PC/opcode and ERET outside a trap cause illegal-instruction trap, out-of-range memory address causes address trap, and TRAP raises an explicit trap. Trap entry saves faulting PC and cause and jumps to a valid per-core trap vector; ERET resumes at saved PC+1 and clears in-trap. A nested trap overwrites the saved trap context; this is part of this mini-ISA definition.

Frontend stages are fetch (0), waiting for acceptance (1), waiting for a read/CAS result (2), unresolved branch (3), halted (4). A correct-path instruction is offered to the existing persistent latch on its first fetch tick if it is a legal memory instruction. Architectural stores retire into the existing committed buffer, not at eventual global publication. No younger instruction executes architecturally before the head retires or traps. CPU progress is piggybacked on the same CPU ticks, including older store drains. Each architectural transition is checked against a separate event-labelled reference relation for PC, registers, flag, trap state and retirement/trap counters, with memory results provided by the previously verified operational TSO/PSO model.

## Speculation

One private candidate can be computed for a predicted branch successor or a head memory instruction. It may contain a local valid-cache load value, arithmetic result, store operand, or a speculative fault indication. Candidate loads do not model speculative coherence misses; they do not bypass matching buffered stores. Wrong branch predictions discard the candidate and fault indication. The correct next PC is determined by the architectural branch operands. Candidate computation has no store publication, register retirement, or architectural trap effect; older already-committed stores may still publish concurrently. A load always uses the old architectural memory operation, comparing its result to the candidate. If unequal, the authoritative result is retired and a replay counter increments; there is no retry loop. This is a conservative speculative-validation reference architecture, not an optimized out-of-order pipeline, speculative memory-request implementation, or side-channel proof.

## Requested eviction under continuing demand

The final integrated transition relation is in tools/parameterized_eviction_service.py (not the earlier quiescent-only experiment). Each line has a persistent eviction offer latch with victim core and observational ticket. An offer is captured at a directory tick when empty. Once a transaction is idle, that line's next directory tick must perform the eviction prelude before the ordinary directory start/idle transition, even with queued demand. If the victim owns the line, the latest version is written back to the top backing level and ownership cleared; its mode becomes I and sharer bit is cleared. An already invalid victim is a legal completed no-op. Backing WT propagation uses the existing atomic macro. The intermediate-state checks establish the line invariant, exact preservation of the old progress projection, frame properties, and proper integration with the old directory actor. Therefore the normal directory action sees the same abstract rank state, with its victim sets determined from the post-eviction concrete state. Eviction does not take an extra abstract actor tick or delay the scheduled directory start.

The residual active transaction has stage rank in 1..7. The new proof checks that the rank never increases while active, no new obligations arise at equal rank, a needed actor discharges its obligation when selected at equal rank, and departure from active is release. The same complete-round argument as before forces release, with rank budget seven. Allowing a partial round and waiting for the next directory tick gives a conservative 12 modeled round-length bound from eviction capture to service. From stable external presentation with a possibly occupied line latch, 26 round lengths suffice (one earlier service, capture allowance of two, then service of the offered ticket). This is for one presented request per line, held stable until capture, not fairness of an unspecified replacement-request multiplexer. The guarantee is completion of invalidation/writeback at the modeled directory boundary; a subsequent demand can reacquire the line. Physical memory may lag under WB, and no finite-capacity replacement or eviction of shared backing caches is implemented.

## Progress for architectural heads

Let C=8N+13, A=(Q+1)(8N+15), and Ppub=Q(K+1)(24N+45), with K=0 for TSO. These are the inherited backend completion, captured instruction acceptance, and accepted buffered store publication bounds. Eviction preserves the progress projection and consumes no extra abstract directory tick, so these bounds are retained. From arrival at the architectural head (stage 0), a local arithmetic instruction, trap or halt event takes at most two modeled round lengths, a branch at most four, and a memory instruction is captured within two. A read or CAS then completes within 2+A+C, a fence or store retirement within 2+A, and a store publication within 2+A+Ppub. Forwarded loads may retire earlier. ERET is a local retirement. These bounds follow mathematically from the checked per-step premises and the inherited bounded actor clock. They are not separate Lean kernel temporal certificates. Dynamic instructions on a nonfaulting non-halted path progress individually; faulting instructions take a trap event instead of retiring, and wrong-path candidates are intentionally discarded. No program termination claim is made.

All time bounds use the same abstract parallel rounds. A serialized round still contains N+L+NL+LD actor ticks, and atomic directory eviction/writeback and WT propagation are not physical constant-time claims.

## Limits and next refinement boundary

The model proves the stated mini-ISA reference step refinement for arbitrary symbolic program/register/core/line/buffer sizes. It does not prove full RISC-V, Arm or x86 compliance, fixed-width overflow semantics, MMU/address translation, asynchronous interrupts, privilege or nested trap stacks, a general speculative ROB, transient timing side-channel security, capacity-constrained cache replacement, private cache trees, or RTL correspondence. The earlier source-translation and temporal-lifting boundaries remain. No hardware signoff or full ISA certification is claimed.

## Reproduction

    python3 tools/parameterized_eviction.py --output-dir /tmp/eviction --timeout-ms 10000
    python3 tools/parameterized_miniisa.py --output-dir /tmp/miniisa --timeout-ms 10000
    python3 tools/parameterized_eviction_service.py --output-dir /tmp/eviction-service --timeout-ms 10000

The full hierarchy-weak-memory CI workflow runs all proof layers and uploads query/solver evidence.
