# C24 — German protocol: preliminary external bounded-response benchmark

2026-12-20 IST. Research-only. Parent project commit 43360d36d500fc8eb91ad4056c2ca15f3bbf2881 (C23).
External model: [autoCMP German Murphi file, pinned revision](https://github.com/forSubmission238/autoCMP/blob/cb0380e3418ba9239801bfa8390a20075848f48f/german/german.m), git blob ef760c46592324d5d31e7095159c24fcf4c4ac9a. German is an established parameterized safety benchmark; this particular control-only source has 12 rules and no data values. We do not redistribute the external source (no license declared in the inspected repository).

## Semantics and reproduction

The restricted adapter parses the pinned rules' guards and sequential assignments, including indexed arrays, a bounded forall, the sharer-array copy and undefined CurPtr (represented as -1; only observed with active guard). It checks the full source blob and the expected rule names, and fails on unsupported grammar. The initialized control state and role partition are manually transcribed; this is not a general Murphi compiler or a mechanized semantic equivalence proof. The same AST produces executable guards/effects and SMT formulas, avoiding two independently handwritten transition relations.

We added an isolated scheduling *restriction*, not an alteration to the original protocol rules or our project controller. Root turns rotate D (directory), R (receiver), C (CPU arrival), one tick each. D chooses the nearest pending queued request in cyclic RR order when idle; when active it nondeterministically chooses any enabled D progress action, otherwise idles. R selects one cache in cyclic order and executes its enabled receive/ack rule, otherwise idles. C selects one cache in cyclic order and either idles or emits an enabled request. An initial pending monitor tracks the actual emitted request at core 0, through admission and matching grant SEND, even if an older request for that core was active at emission. No instruction preissue, grant receipt, data correctness, physical cycle or unconstrained-Murphi fairness claim. Target-core 0 is the finite benchmark; symbolic theorem covers any valid c.

Download the original source separately from the pinned file above; save it as /tmp/german.m.
From repository root (Python 3.12, libz3.so.4 Z3 4.13.3.0):
```sh
python3 research/german_benchmark/benchmark.py /tmp/german.m --cores 2 3 4 5 --cap 800000 --seconds 45 --mutant --output /tmp/german-results.json
python3 research/german_benchmark/certificate.py /tmp/german.m --output /tmp/german-certificate.json
```

## Compositional proof (arbitrary N >= 1)

Write d_i = [InvSet_i] + [InvSet_i OR Chan2_i=Inv OR Chan3_i=InvAck], r_i = [Chan2_i is a grant] + [InvSet_i OR Chan2_i=Inv]. Each is integer in [0,2]. Inductive local interface: inflight invalidations/acks imply required invalidation, recorded sharer, and no remaining InvSet token; Ack implies empty Chan2; pending grants imply recorded sharer; required invalidation implies InvSet subset of sharers and every sharer has an unissued or inflight invalidation; exclusive grant implies exactly one sharer. An active request has a valid pointer. See certificate.py for exact formula.

In an active episode, every nonterminal action preserves the active identity and both work sums are nonincreasing (pointwise for arbitrary index k). A continuing directory action strictly lowers the selected d_i; a receiver action strictly lowers its selected r_i. No continuing action can increase another index's work. If active, either a directory action or a receiver action is enabled. A directory-enabled state stays directory-enabled across receiver/CPU actions; CPU arrivals cannot create a directory action from a directory-disabled active state or disable any enabled receiver. Hence divide the active episode into blocks: if D enabled, its next turn must perform a D event within W_D=3 ticks; otherwise until the first R action the CPU cannot change enablement, some receiver stays enabled, and an R event occurs within W_R=3N ticks. Receiver work also may be discharged during a D block. Charge at most 2N continuing D blocks, one terminal D grant, and at most 2N R blocks. Infinite active episodes would exhaust finite work and violate enabledness/service, so the bound applies to all paths. Thus A=(2N+1)W_D+2N W_R.

A queued target request persists until admission. Every idle D turn with a queued target admits some queued request. Each competitor's admission advances RR past that competitor, strictly decreasing the target's cyclic distance: at most N-1 competitors then target admission, at most N W_D ticks for the idle waits. One pre-existing active transaction plus at most N admitted transactions gives B=(N+1)A+N W_D. Monolithic exact explorer measures the same matching-grant endpoint. The theorem's temporal block counting is a mathematical argument, not an independently mechanized temporal proof.

Uniform baseline using the same counts/cut but charging every block (including admissions) W=max(W_D,W_R) yields U=((N+1)(4N+1)+N)W. A stronger uniform-active baseline retains the exact admission cost 3N, yielding U'=(N+1)(4N+1)W+3N. These are internal matched bound-construction baselines, **not competing published tools**.

## Measured results

Recorded in results.json; final run with 800,000 state cap checked periodically and 45 seconds per case. State counts include scheduler ghosts. Exact longest path uses complete initialized reachable graph, all post-emission core-0 starts, then all monitor-pending reachable states; Kahn topological sort detects a pending cycle or computes exact maximum terminal length. Pending and reachable counts are separate, not additive unique protocol states.

| N | Reachable states | Pending states | Exact bound | Exact wall s | B | U | U' |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 2 | 1946 | 1824 | 43 | 0.086 | 123 | 174 | 168 |
| 3 | 31116 | 27185 | 82 | 0.886 | 309 | 495 | 477 |
| 4 | 469464 | 390102 | 133 | 18.527 | 627 | 1068 | 1032 |
| 5 | 800001 discovered (incomplete) | — | — | 15.239 (state cap) | 1113 | 1965 | 1905 |

64/64 universally quantified counterexample checks UNSAT, no UNKNOWN, 0.942 seconds in final run (certificate-results.json). One proof of the symbolic premises covers all N, not one solve per row. Proof bound evaluation is closed-form. At N=4, 39.2% tighter than U' (41.3% than U), but 4.71x exact; no claim of optimality. At N=5, 41.6% tighter than U', exact oracle capped, still covered by theorem. Explicit explorer is a simple Python exact baseline, not an optimized commercial or research model checker. Runtime compares exact optimization to sufficient symbolic bounds, not equally precise solvers; no published-tool speedup claim. Hand-designed invariant, scheduler and weights are supplied inputs; extraction of rules is automated but synthesis of the certificate itself is not demonstrated on this benchmark. These limitations matter to CAV.

Negative control: freeze the receiver RR pointer at zero, still rotate D/C and keep source rules. N=2: 1,266 initialized reachable states, 1,092 pending states; topological cycle detection finds an initialized reachable nonresponse cycle, while successful responses also exist. Symbolic controller premises alone therefore do not imply unconditional progress without the scheduler guarantee. Mutant is isolated and is not evidence of a defect in the original unscheduled German model.

Initial trial with 150,000 state cap: N=2/3 exact, N=4/5 capped; first 36 symbolic queries returned UNSAT. Expanded cap and added 28 range, request identity/frame and service-persistence checks; final statuses above. No full integrated CI run (no protocol changes). Next evaluation needs more independent protocol families (e.g. a licensed FLASH-style or Hemiola benchmark), a matched published compositional/parameterized liveness baseline or bounded-response technique, automatic template derivation, and calibrated precision.
