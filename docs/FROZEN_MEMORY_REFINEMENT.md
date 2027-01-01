# C29 — Architectural TSO/PSO trace refinement of the frozen mini-ISA

**Status (2027-01-01 IST):** completed, SAT/SMT evidence plus explicit mathematical trace lifting. P1 of the immediate roadmap is closed for this precise architecture. This is not a claim of complete commercial ISA correctness. No controller or scheduler changes were made.

## 1. Statement and scope

Fix the exact C26–C28 controller, including its initialized state, scheduler and ordinary, speculative, replacement-wait and flush transition relations. For every admissible symbolic parameter choice (positive N, L, D, Q, R, C, P, G; nonnegative K; the frozen static constraints on sizes and trap vectors), for MESI/MOESI, TSO/PSO and WB/WT mode choices admitted by that controller, and for every initialized finite or infinite concrete execution, its architectural observations form an allowed execution of the independent reference in the selected memory mode, up to internal stuttering and the decomposition of a combined tick into two consecutive abstract events. This forward trace inclusion is one-way: the concrete PSO bypass cap, scheduling and other resources may restrict the behaviors that the reference permits.

The source is the exact `parameterized_capacity.py` transition union and imported parameterized definitions. The preexisting C26 invariant holds initially and is inductive over all 87 cases; its recorded coverage and source hashes are pinned and checked by this gate. C29 adds a proof-only predicate, not a state field or an extra runtime assumption. The prior C27/C28 totality and quantitative response results remain those of the identical source. They were not freshly rerun in this milestone.

## 2. Independent architecture

[`architectural_memory_reference.py`](../tools/architectural_memory_reference.py) is an independent operational transition specification; it imports no controller code. It uses an arbitrary finite core/address/register/program domain with integer payloads, fixed program and trap vectors, and the same abstract instruction vocabulary. Each core has its architectural PC, registers, CAS success flag, exception PC/cause, in-trap flag, halted state, retirement/trap counts and an ordered sequence of up to Q committed stores; shared coherent memory is a single address-to-value map. An idle/stutter transition changes none of these observations.

| Operation | Independent rule |
| --- | --- |
| ALU / branch / return / halt / trap | Execute the decoded architectural instruction, update the appropriate architectural state; a precise trap redirects to the trap vector and does not retire a memory operation. |
| Store retirement | Append the decoded address and value to the local committed queue (if there is room); advance the architectural PC. |
| Store publication | Remove the chosen live store, update coherent memory with its payload; TSO chooses the head; PSO chooses a store with no earlier same-address store. Publication may occur even after halt. |
| Load retirement | Decode address and destination; return youngest matching local buffered store, or coherent memory if there is no match. |
| Full fence | Retire only with an empty local committed queue. |
| CAS | Retire only with an empty local committed queue, compare against coherent memory and update it atomically on success, return the observed old value in the specified register and set the success flag. |
| Internal work | Stutter. |

The reference intentionally has no cache states, versions, backend commands, eviction plans, speculative windows or arbitration implementation. The source's finite PSO bypass bound is not imposed on the reference. Values/addresses are at the frozen model's atomic line granularity; no overlapping sub-line byte operations are modeled.

## 3. Projection and local simulation

Project concrete architectural fields (PC, architectural registers, CAS success flag, exception PC/cause, in-trap flag, retirement/trap counts, and halted state from stage 4); project the live committed store sequence by address/value, disregarding unused buffer cells, tickets and ages. Project coherent memory using the existing `w_ref` payload map, **not** backing DRAM. C26's integrated payload invariant relates this map to the latest-version authoritative data in the actual hierarchy. This is important in WB mode, when backing memory need not yet contain the latest value.

The proof constructs a reference transition by selecting the corresponding independently specified operation and its operands. It checks the reference guard and the exact projected post-state (architectural fields, queue length, live queue address and value sequences, coherent memory); explicit event-identity checks compare the load, enqueue, publication and CAS operands/results. Revalidation and local forwarding are thus obligations, not assumed read correctness.

| Frozen step | Abstract observation |
| --- | --- |
| Forwarded or completed load | Reference load, with exact address, destination and value. |
| Enqueue | Store retirement; matching decoded address/payload. |
| Store publish | Reference publication at selected store index; exact address and value. |
| CAS success/failure | Atomic reference CAS including exact decoded operands, returned value and resulting memory. |
| Fence | Empty-buffer reference fence. |
| Local retiring instruction or precise trap | Corresponding reference local instruction/trap. |
| Speculative issue/read/resolve/replay, coherence/eviction/wait/flush/scheduler work not retiring an instruction or publishing a store | Stutter (the complete case catalogue is checked). |
| Publish plus ALU/branch/ERET/halt/trap | Two steps: publication then the local instruction/trap. |

The last row is essential: a single actual scheduler tick may perform both operations. Five two-event macro cases have independent symbolic sequentialization checks, including constructive intermediate-state legality. The reference includes stutter, so a diverging internal source trace does not require infinitely many retiring events.

The source's CAS latch is checked with an auxiliary invariant: in stage 2 its expected and replacement values equal the operands decoded from the architectural PC and register file. Initialization and every step preserve this invariant; no new CAS premise is assumed of reachable states. The full frozen static context and actor index domain are checked separately. Flush has no free actor operand; using actor 0 as a witness is valid for positive N and does not exclude any flush transition.

## 4. Trace lifting

Let I be the C26 invariant, J the CAS operand-binding predicate, and projection pi. The checked initialization obligations establish I (from C26), J and reference initialization/wellformedness. For any actual concrete transition from I and J, the case/domain checks apply; the C26 certificate and C29 auxiliary induction re-establish I and J in the successor. Every case has checked reference guard and projected-state equalities, and the macro checks give legal reference intermediates when two events are needed. Thus extend any reference prefix ending in pi(s) by the selected one or two legal reference steps (including stutter), ending in pi(s'). Induction on finite concrete prefixes proves the statement for any finite execution; the same per-step construction along an infinite execution gives the infinite reference execution. The chosen reference transitions preserve observable event identities and order. This explicit constructive trace argument uses the symbolic local obligations rather than a bounded trace enumeration.

## 5. Fresh evidence

Z3 4.13.3.0; all 87 actual source cases covered.

| Group | UNSAT | Expected SAT | Unresolved |
| --- | ---: | ---: | ---: |
| Source refinement, induction, domain, initial nonvacuity and mutant checks | 716 | 3 | 0 |
| Independent reference macro and intermediate-state checks | 11 | 0 | 0 |
| Reference litmus/control checks (fixed small schedules) | 7 | 9 | 0 |
| **Total** | **734** | **12** | **0** |

The SAT queries are intentional witnesses, not failed proof obligations. Two deliberately broken source-transition controls (stale load register result and lost store publication) produce SAT against the reference checks in local invariant-context states. They are not initialized counterexample traces to the unmodified controller. The independent reference controls exercise store buffering, message passing under both memory modes, same-address order and PSO bypass, youngest-store forwarding, CAS, fences and precise traps; these finite checks are sanity/mutation tests, not the proof of universal inclusion. Earlier attempts at symbolic mutant SAT witnesses returned UNKNOWN; concrete small invariant-context mutant witnesses closed them without restricting the universal proof. See the attempt record.

Evidence: [coverage](../proofs/evidence/frozen-memory-refinement/memory-refinement-coverage.json), [per-query SHA256 index](../proofs/evidence/frozen-memory-refinement/memory-refinement-index.tsv), [attempts](../proofs/evidence/frozen-memory-refinement/memory-refinement-attempts.json). The gate binds the parameterized sources, proof code and exact C26 certificate. Regenerate the raw SMT2 formulas and results from the repository:

```sh
cd tools
python3 integrated_memory_gate.py \
  --induction-evidence ../proofs/evidence/frozen-integrated-induction/integrated-coverage.json \
  --work-dir /tmp/frozen-memory-refinement --jobs 6 --timeout-ms 10000
# Verify existing raw query/results files against regenerated formulas:
python3 integrated_memory_gate.py \
  --induction-evidence ../proofs/evidence/frozen-integrated-induction/integrated-coverage.json \
  --work-dir /tmp/frozen-memory-refinement --check-existing
```

Use the same Z3 shared-library setup as the C26–C28 tools. The gate fails closed on missing, unknown, wrong-outcome or mismatched query results; it does not independently check solver proof objects. The 746 fresh checks and the mathematical lifting argument are a source-linked SMT certificate, not a separate kernel-checked end-to-end theorem.

## 6. Boundaries and next steps

C29 establishes architectural memory consistency for the same frozen mini-ISA that has C26–C28 safety, constructive scheduler totality and bounded head/publication progress. It adds no instructions, speculation limits, cache architecture or backend concurrency. The existing finite-resource and scheduler assumptions remain in force. Specifically excluded are separate acquire/release instructions or a language/compiler/mutex refinement, arbitrary commercial ISA compatibility, overlapping byte accesses, speculative-store architecture extensions, side-channel noninterference, OS/context-switch/MMU integration, multiple actual backend transactions per core, finite interconnect credit/backpressure extension, RTL and physical cycles. It is not a proof of program termination or lock acquisition fairness. Only behaviors allowed by the frozen source are proved to refine the reference, not completeness of allowed reference behaviors.

P2 and P3 remain open, to be pursued on isolated candidates only after a deliberate design decision. Their proof results cannot be inferred from C29. Preserve this exact frozen milestone.
