# CHI-inspired multi-transaction backend — first milestone

## Verified status (2026-12-16)

The full regression at tested commit `d8681b8937892796ce77f0f1f7dd262c74f7c99e` passed in [CI run 49732754370](https://github.com/wachub/cache-coherence-proof-reuse/actions/runs/49732754370), using Z3 4.13.3.0. Results: 2,551 previous SMT checks, 207 TBE checks, 63 TBE-clock checks, and 27 separately derived pointwise line-induction conclusions; all passed (2,821 solver checks, including intentional SAT witnesses). The TBE source blob is `798ed32e2eeb87d6ca35afe98afee76c9fd27625`; clock source blob is `2dfc82d56c3ea8d82640c70eb0041f25dc6868be`.

The earlier monolithic TBE induction queries for start_rqR, bulk_ack, accept_wb_E and accept_wb_O returned UNKNOWN. The repair separates each actual same-line projection and raw-guard implication, independently rechecks the original local induction in the original line vocabulary, and checks off-line frames. For an arbitrary observed line ell, split ell=x from ell!=x and apply the local theorem or the frame equality respectively. The runner records the 27 derived conclusions with explicit dependencies, not as fresh UNSAT answers. No transition semantics were weakened. A separate Python syntax error in the clock witness was corrected; the final run executed both verifiers successfully. The independent backend/clock evidence does not establish frontend integration, fair pre-credit admission, finite physical network backpressure, or a kernel-mechanized temporal theorem.

## Purpose and architectural reference

Continue the open reference architecture without trying to implement all of Arm AMBA CHI. Gem5's [Ruby CHI documentation](https://www.gem5.org/documentation/general_docs/ruby/CHI/) describes transaction buffer entries (TBEs), resource reservation via retry/credit messages, and separate snoop storage to avoid request-pool exhaustion blocking snoops. [CHI-cache actions](https://gem5.googlesource.com/public/gem5/+/60e55ecef8310fc861e1effb0b1776c732abeacc/src/mem/ruby/protocol/chi/CHI-cache-actions.sm) is a concrete implementation reference. This extension is independently written using our existing version-token MESI/MOESI rules; it is not a port, wire-compatible CHI implementation, or proof about gem5.

## Implemented

- tools/parameterized_tbe.py: symbolic N cores, L addresses and T>=1 request slots per core. Each slot is free (0), reserved by a credit (1), or active (2). Slot-to-line and line-to-slot mappings are inverse for occupied slots. Reservation binds the address, opcode and a fresh per-slot generation. An accepted credit is a reservation, not a later promise of storage.
- Each core can hold multiple independent outstanding commands, with at most one occupied transaction slot per core/address. The line controller is the existing parameterized_line.py, with actual guarded issue, ask, recall/invalidate, grant, delivery and completion rules, and original bulk-ack priority. Read/write/CAS are version-token operations (CAS outcome nondeterministic at this abstraction).
- Completion returns precisely its occupied slot to the pool. No other action can overwrite an occupied slot's address/opcode/generation. The generation is observational identity, not yet a transmitted response tag; late reply handling and cancellation remain open.
- Snoop/receiver actors need no request TBE. The existing per-line message representation and dedicated logical lanes remain; there is no finite shared snoop-TBE pool or physical credit network yet.
- tools/parameterized_tbe_clock.py: separate directory actor per line and receiver plus command actor per line/core pair. Each complete logical round contains L+2NL actor ticks. This deliberately allows independently serviced commands from one core; it is not a claim about physical issue/completion ports.
- Old tools/parameterized_capacity.py remains the active integrated mini-ISA/TSO/PSO/ROB/capacity target. This is a separate backend extension intended to replace the single-command interface only after an explicit compatibility/refinement proof.

## Contracts and tests

The new goals check initialization and nonvacuity, pool bounds via finite slot index domain and inverse mappings, distinct-line uniqueness, persistent credit and active identity, line invariant induction, actual same-line projection and off-line frames, construction of complete guarded-assignment successors, mandatory issue of a reserved credit, exact slot release, local CPU/receiver choice coverage and independence of snoop state from request slots. The initialized witness composes four actual reservation/issue steps for two distinct addresses on the same core and checks simultaneous active commands.

Clock goals check exact marking of the actual actor, no repeat before reset, reset after complete coverage, existence of an unseen actor, and coverage of all actors of an arbitrary observed line. The proof target uses a finite logical actor set; no bound on physical time follows.

Given the prior line refinement and rank theorem, if the new induction, guard coverage and actor-clock gates all pass, the same 8N+13 modeled round-length bound is a candidate mathematical lifting for an issued command. A captured credit has at most two additional round lengths before issue, under this clock. The round is larger than the old core-wide clock. This is not an independently mechanized temporal theorem or a bound on admission before credit reservation. Credit allocation is optional and may starve before reservation. Full pool capacity cannot block an existing transaction or its snoop service solely because no free demand slot exists; it can block additional credit reservations. No claim of deadlock freedom under real network backpressure.

## Reproduction

    python3 tools/parameterized_tbe.py --output-dir /tmp/tbe --timeout-ms 30000
    python3 tools/parameterized_tbe_clock.py --output-dir /tmp/tbe-clock --timeout-ms 30000

The hierarchy-weak-memory CI workflow runs the existing architecture suite first and these modules as a separate target. Use actual run logs and summary files, not this design document, to establish the current checked status. UNKNOWN is failure.

## Next integration milestones (not implemented here)

1. Persistent offered request queue and fair allocation of credits, including a guarantee that optional speculative traffic cannot exhaust demand resources indefinitely. Distinguish request acceptance, reserved credit and active service.
2. Shared finite request, snoop, response/data and writeback resources. Introduce explicit response IDs and credit return, then prove dependency acyclicity or an escape-resource theorem. Study the separate snoop TBE and retry-credit design in gem5.
3. Replace single busy/target/op frontend mapping by a bounded tagged table, preserving per-operation coherence identity, memory ordering and in-order architectural retirement. Support independent cache misses first; retain same-address ordering until explicit merge/coalescing proof.
4. Integrate direct-mapped slot reservation with multiple TBE reservations, ensuring no duplicate allocation or conflicting victim/target cycle. Extend to set associativity and finite shared backing levels.
5. Mechanize generic quantitative actor/obligation theorem and weighted refinement before claiming end-to-end progress for the combined new architecture. Audit all outer variants, constructive enabledness, nested preludes and reachable witness/mutation coverage using VERIFICATION_ENGINEERING.md.

All existing proof scope limits remain in force. Architectural expressiveness should grow through independently specified modules and checked interfaces rather than replacing the old code or assuming its proofs transfer automatically.
