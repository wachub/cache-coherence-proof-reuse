# Instruction-level starvation freedom: persistent offers

## Verified evidence

The full parameterized regression on commit cdefbb61691df35511812846d7399c948d377d27 passed in [GitHub Actions run 49654425083](https://github.com/wachub/cache-coherence-proof-reuse/actions/runs/49654425083). Z3 4.13.3.0 returned the expected status for all 358 new instruction obligations and the preceding 969 checks (1,327 total). The tested instruction source blob is 54e09c5ac3cacf80a1d79ea176795e9f849cf609. The [artifact](https://github.com/wachub/cache-coherence-proof-reuse/actions/runs/49654425083/artifacts/16933327008) contains the exact SMT queries, output and summaries. Initial failed runs identified a missing clock declaration and the need to explicitly connect idle-acceptance enabledness to the existing held-grant ownership invariant; these were corrected and the final regression passed. Expected SAT nonvacuity checks are included in the counts.

## Architectural interface and invariant

The new model tools/parameterized_instruction.py restricts the already-verified hierarchy/weak-memory transition relation. There is one persistent offer latch per core. The external valid/ready interface supports one externally presented instruction at a time, with kind/address/data/expected held stable until capture. A valid legal input is captured at any CPU tick when its latch is empty; capture piggybacks on the existing CPU action, including a mandatory backend action, and introduces no new scheduler actor. A latched offer cannot be withdrawn or changed and a second offer cannot overwrite it. An acceptance action does not capture another offer on the same tick. The offered address must be valid (a fence may use a dummy valid address).

An offer is ready when the CPU is not busy and:
- a read has empty buffer or available optional-action credit;
- a write additionally has a free store-buffer slot;
- a CAS or full fence has an empty buffer.

All acceptance choices are restricted to the latched instruction's exact kind and operands. If ready, no drain dispatch or optional idle can bypass it. If blocked while idle, a nonempty store buffer must dispatch a selectable store (the head is always an available choice). Busy CPUs still take the original managed actions or legal idle while waiting for the coherence controller. If no offer exists and a nonempty buffer is idle, it must dispatch a store. Younger instructions cannot be accepted while the older offer waits. The original bounded PSO bypass and optional-action credit still apply.

The next-ticket counter and latch ticket, buffered-store ticket array, and active read/CAS ticket are observation ghosts. Tickets are fresh, strictly ordered among buffered stores, and disjoint from a latched or active command. Compaction preserves all unpublished tickets; publication removes exactly its own ticket. The model labels acceptance by the offer ticket; forward/fence completion by the same ticket; backend read/CAS completion by the active ticket; and store publication by the selected buffer slot's ticket. The original payload and memory-ordering guarantees apply because every actual scheduled action is a restricted old action with extra ghost updates. No new coherence rule is added.

The SMT obligations check initialization, preservation of the ticket invariant and instruction operands, exact old-rule projection, mandatory capture and acceptance, nonincrease of the waiting offer's buffer length, actual head-dispatch/acceptance availability, tag preservation and removal, and acceptance-budget arithmetic. A finite-prefix induction schema checks existence of a youngest matching buffered entry when one exists. The idle backend guard is derived from the prior per-line invariant: a held grant implies a busy CPU, so an idle CPU cannot have a hold at its target line.

## Temporal lifting and bounds

All durations below are modeled parallel round lengths, with the same combined actor visitation clock as the previous hierarchy/weak-memory model. Assume the existing backend completion theorem C=8N+13, and write P=Q(K+1)(3C+6) for the previous accepted-store publication bound (use K=0 for TSO).

For a captured instruction, any already busy backend command finishes within C. Until the offer is accepted, no new stores can enter that core's buffer. Each time the CPU is idle and the offer remains blocked, its next CPU tick dispatches a drain within at most two round lengths; that command completes within C and removes exactly one buffered store. There are at most Q such drain episodes. Once empty, the offer is ready, and a CPU tick accepts it within two round lengths. The resulting conservative common bound is

    A = C + Q(C+2) + 2 = (Q+1)(8N+15).

A read or write may become ready earlier. The arithmetic induction over the shrinking buffer is checked by the budget gates; the episode/trace lifting is a mathematical argument using the prior scheduler and backend theorem, not a new Lean kernel theorem.

A persistently presented external instruction with an empty latch is captured within two round lengths. If the latch already holds an earlier instruction, that earlier instruction is accepted within A, then the new external instruction is captured at the next CPU tick within two round lengths. Thus from stable external presentation, including one preceding latched offer, the common capture-to-acceptance allowance gives total pre-acceptance bound 2A+2. This assumes the external source does not retract or change the instruction before handshake; it makes no claim about unpresented instructions or an unbounded external queue.

After acceptance: forwarding and fence retire immediately; a nonforwarded read or CAS completes within C; an accepted store retires into the buffer immediately and publishes within P. Consequently every persistently offered supported instruction completes, including coherent publication for a store. From capture the corresponding bounds are A, A+C and A+P; from external presentation with a possibly occupied latch they are 2A+2, 2A+2+C and 2A+2+P. These are upper bounds, not exact latency measurements. For fixed Q,K, each is linear in N and independent of L,D in parallel rounds. The serialized tick factor remains N+L+NL+LD. The older core/cache/hierarchy safety, TSO/PSO fragment and accepted-command progress proofs are reused and rerun.

A full fence waits for coherent publication, not for physical memory writeback. CAS completion means returning success/failure, not eventual lock acquisition. No theorem is claimed for speculative retirement, branches, exceptions, arbitrary ISA instructions, evictions, real cache replacement, physical clocks or an unfair scheduler. The complete instruction theorem is a mathematical temporal lifting of solver-checked symbolic premises; original source correspondence and full ISA refinement retain their previously documented boundaries.

## Reproduce

    python3 tools/parameterized_instruction.py --output-dir /tmp/instructions --timeout-ms 10000

The hierarchy-weak-memory CI workflow runs all prior layers followed by this verifier. UNKNOWN is treated as failure.
