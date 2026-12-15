# Symbolic multi-line composition: arbitrary N and L

## Verified result

The version-token controller is lifted to a global state with N shared CPUs and L cache lines, where both N and L are free positive integer symbols. There is no finite-size cutoff. Z3 4.13.3.0 returned the expected result for all 204 new obligations (203 UNSAT, one SAT initialization witness).

| Group | Checks |
|---|---:|
| Multi-line composition | 143 |
| Parameterized actor-mask clock | 8 |
| Joint protocol and actor clock | 53 |

The prior symbolic-N proof chain passed 270 checks. Together these runs cover 474 checks (472 UNSAT and two expected SAT), plus the separately checked generic round lemmas. The new solver run used a 10,000 ms per-query timeout and the following tested Git blob hashes:

- tools/parameterized_progress.py: 855bb5f3eaba6d993e369befd2019473f092edf3
- tools/parameterized_bridge.py: 729cffcde3de230ead231901365ecb9bb9c03439
- tools/parameterized_line.py: 748d1495a1ae795faa55623aebbb221f60c978d0
- tools/parameterized_refinement.py: f223f5f9a1b31edfbd112edeed147a0ba96c6240
- tools/parameterized_multiline.py: f2b172f3882d6e98effcde20f3125726aebc90a9

SHA-256 of the local multi-line summary.json: 949d6402e6db8a706829bebbcd1aa302292e80e7254d4fb2efb9a63b5f7d3858.

## Independent CI reproduction

The complete five-layer parameterized proof workflow independently succeeded in [GitHub Actions run 49640618421](https://github.com/wachub/cache-coherence-proof-reuse/actions/runs/49640618421), on commit `28612b7934fa59e33fec6dabaf31482349ff25c9`. Its multi-line verifier explicitly reported `passed: true`, `checks: 204`, and Z3 `4.13.3.0`. The full query, solver-output and summary archive was uploaded as [artifact 16926472578](https://github.com/wachub/cache-coherence-proof-reuse/actions/runs/49640618421/artifacts/16926472578).

Recovery audit: the local tested multi-line source matched the committed Git blob `f2b172f3882d6e98effcde20f3125726aebc90a9`; all 204 saved SMT-LIB SHA-256 hashes and solver outputs matched the local summary. The proof, workflow and README commits were already present despite the interrupted response.

## State and projection

Global state contains one busy bit, operation and target line per CPU, plus line-indexed arrays of directory fields and nested line/core arrays of local cache fields. A CPU is projected as busy on line l precisely when it is globally busy and targets l; otherwise its projected operation is zero. The per-line invariant is the invariant of parameterized_line.py. The global invariant is CPU well-formedness and the conjunction of that invariant for every valid line.

For an arbitrary transition line x and an arbitrary observed line l, the verifier checks:

1. Global initialization projects to the single-line initial state, and establishes CPU well-formedness.
2. Every scheduled protocol schema preserves CPU well-formedness and, if x=l, projects to its matching single-line rule.
3. If x differs from l, all fields of the projected line are unchanged. An unrelated CPU tick additionally satisfies the projected CPU idle guard: it cannot conceal a required action on l.
4. Pending requests and held grants imply that their recipient CPU is busy on that line. Uniqueness of the CPU target excludes simultaneous pending requests or held grants for the same CPU on distinct lines.
5. A busy architectural command retains its operation and target until completion. A held-grant CPU cannot idle. Local managed actions or legal idle choices cover each actor.

The checks instantiate the global invariant at arbitrary lines x and l, rather than unrolling the conjunction for any fixed L. Since the single-line induction checks were established for symbolic N, same-line projection and off-line frame equality establish preservation of every projected line invariant by the global transition relation. This is a compositional inductive proof using solver-checked premises; the final logical lifting is described here, rather than a Lean kernel certificate.

## Scheduler composition

The directory, network and CPU visitation masks are respectively indexed by line, line/core, and core. There are N+L+NL canonical actors. The mask proof checks that a tick marks exactly its actual actor, no actor is selected twice before reset, reset occurs only after every actor is marked, and a non-full mask has an unseen actor. Joint obligations connect each protocol rule to the correct clock actor, including CPU and directory identity independent of the request recipient. At a global round boundary, the selected line's directory, all its network lanes and all shared CPUs have ticked.

Finiteness of the actor set then gives complete rounds. Removing irrelevant directory and network ticks from the perspective of a line leaves its valid actor-labelled execution. Unrelated CPU ticks remain CPU ticks in the projection.

## Waiting theorem

Apply the prior single-line phase-rank proof to an arbitrary observed line. Every full grant-free round decreases the rank, initially at most 8N+7. The first partial round and grant allowance yield 8N+9 modeled round lengths until a pending request is granted. The additional ask and held-completion allowances yield 8N+13 modeled round lengths from an issued architectural command to completion. The result is independent of L in this dedicated-lane model.

## Reproduce

Run from the repository root (with libz3.so.4):

    python3 tools/parameterized_multiline.py --output-dir /tmp/param/multiline --timeout-ms 10000

The parameterized-progress GitHub Actions workflow now runs the prior four proof layers followed by the multi-line verifier and preserves all SMT queries, results and summaries as artifacts.

## Remaining boundary

This verifies composition of the symbolic version-token controller, not a certified translation of every transition in the original Python backend, payload arrays or speculative execution. The previously documented source-schema correspondence remains handwritten. The generic finite-trace/round induction is not a new Lean theorem. The bound presumes the modeled actor clock, dedicated logical lanes and constant-tick bulk acknowledgment handling; it is not a claim about physical clocks, shared interconnects or arbitrary environment scheduling. The serialized actor-tick bound is (8N+13)(N+L+NL), not linear jointly in N and L.
