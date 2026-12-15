# Parameterized hierarchy and TSO/PSO extension

## Result and reproducibility

The combined symbolic proof workflow at commit 989760106d42f08b014c78a1e8c9d0b0c56c7758 completed successfully with Z3 4.13.3.0. The original 474 checks, 224 hierarchy checks and 271 weak-memory/combined-clock checks all returned their expected statuses (969 checks total, including intentional SAT nonvacuity and policy witnesses). UNKNOWN is not accepted.

- [CI run](https://github.com/wachub/cache-coherence-proof-reuse/actions/runs/49653120407)
- [Exact query, output and summary archive](https://github.com/wachub/cache-coherence-proof-reuse/actions/runs/49653120407/artifacts/16932663656)
- Tested hierarchy source blob: 4e2acbf83c3a86a707e3fe0ff2649f3fb6e8929b
- Tested weak-memory source blob: fcbaf6fc88e8d351b7fb14bce2b678ce43f98b98

The earlier failed run exposed an UNKNOWN on a nonlinear arithmetic lemma; isolating its scalar premises from quantified cache state discharged it. Intermediate script syntax/substitution errors were corrected before the successful final run.

## Model

N >= 1 cores, L >= 1 lines, D >= 1 shared backing cache levels, Q >= 1 store-buffer slots per core, K >= 0 maximum non-head publications between head removals. All are symbolic. MESI/MOESI, TSO/PSO, private L1 write-through and each backing level's write-through policy are independently symbolic configuration inputs. The private caches use the existing coherent directory controller. Below that directory, levels 0..D-1 are always-resident shared backing caches and level D is memory. A WT-connected interval forwards in one atomic macro, and each WB link has its own independently scheduled drain/idle actor. This is not a finite-capacity or arbitrary private cache-tree model.

The hierarchy maintains version order, equality through WT-connected intervals, top backing token equal to the directory token, and equality to the latest token for private WT. Dirty private WB ownership may leave the backing copy stale; reads continue to obtain the coherent current value from the existing owner/manager rules. A stable top backing version propagates to memory within D complete subsequent rounds, or D+1 round lengths from an arbitrary starting point, by induction over the current prefix. This statement does not require a dirty private WB owner to relinquish its version spontaneously.

The weak-memory frontend accepts stores into bounded per-core buffers. A store stays buffered until the coherence backend publishes it. TSO drains FIFO. PSO permits non-head drains only if no older store to the same address remains, and uses bounded bypass K. Loads forward the youngest matching buffered value, or issue a coherent backend read when none matches. Read/CAS acceptance blocks subsequent architectural inputs until completion; a fence/CAS is accepted only with an empty buffer. CAS success and failure are guarded by actual data equality. A version-indexed ghost payload map and a reference memory record published values. The checked memory invariant relates reference data to the coherent version and the read/CAS return checks use the coherent version. This is a sound operational read/write/fence/CAS fragment of TSO/PSO with additional scheduling restrictions, not a completeness theorem for all ISA-allowed outcomes, nor an ISA/speculative refinement certificate.

## Existing guarantees and changes

The full prior symbolic proof suite is rerun without modifications. In the extended relation, each backend action executes the existing guarded assignment with the original actor identity. Private WT strengthens the post-state backing token to latest on successful writes, which preserves the old line invariant. The old progress projection ignores that backing token. Hierarchy ticks frame all backend and frontend fields; frontend actions on idle CPU ticks cannot suppress required backend ask/completion actions. The CAS split covers both comparison outcomes. The combined visitation masks schedule each directory, network lane, CPU and backing-link actor exactly once per extended round. The added choice/clock and projection checks are SMT premises; the following temporal liftings use the previously documented rank induction and the finite actor-set argument, not a newly kernel-checked Lean theorem.

- SWMR and coherent version invariants: retained for the symbolic controller, and new data/reference, FIFO/per-address FIFO and forwarding obligations checked.
- Backend deadlock freedom and starvation freedom: retained under the combined bounded-round scheduler. Mandatory backend actions remain available; a CPU with a nonempty buffer can always dispatch its head, and a hierarchy actor always has a flush or idle step.
- For an already issued backend command, the former C=8N+13 round-length completion bound and 8N+9 grant bound are retained. The extended round contains A=N+L+NL+LD serialized ticks; the modeled bound is independent of L and D in rounds, not in serialized ticks or physical latency.
- A store accepted into the frontend buffer is not yet globally visible. For position p in its live queue, and head-bypass counter s, the rank (K+1)p+K-s lies between 0 and Q(K+1)-1. Every other publication strictly decreases this rank, and all non-publication actions preserve the tracked store and rank. Consequently at most Q(K+1) store publications including the tracked store are needed. With TSO the same argument uses K=0 since only the head may publish and the bypass counter remains zero.
- A conservative publication latency bound from acceptance is Q(K+1)(3C+6) extended round lengths (use K=0 for TSO). While a buffer remains nonempty, an interval before the next store publication can contain at most one preexisting backend command, one optional idle-core action (potentially a backend read), and then the mandatory store dispatch. Non-publication actions cannot replenish the optional-action credit. Each issued command completes within C, and waiting for CPU ticks costs at most two round lengths each; 3C+6 safely covers the interval. This is an arithmetic/temporal consequence of the checked local rank and scheduling premises; no separate end-to-end timed trace theorem was submitted to Z3 or Lean.
- Forwarded loads complete on acceptance; nonforwarded loads and accepted CAS use C. No uniform bound before acceptance is claimed (e.g. full buffer or an offered but not yet accepted fence). A fence retires only when the buffer is empty.
- Global sequential consistency is not a requirement of TSO/PSO and cannot be carried over as a general guarantee. The existing SC model is unchanged. The extended model guarantees its stated operational memory-model fragment instead.

## Run

From the repository root with libz3.so.4:

    python3 tools/parameterized_hierarchy.py --output-dir /tmp/hierarchy --timeout-ms 10000
    python3 tools/parameterized_weak_memory.py --output-dir /tmp/weak-memory --timeout-ms 10000

The workflow .github/workflows/hierarchy-weak-memory.yml reruns the preceding five symbolic proof layers, then both new layers and uploads all proof evidence.

## Boundaries

The extended model reuses the symbolic version-token controller, not every transition in the original speculative Python implementation. Source correspondence remains handwritten. Payloads are represented by ghost version-indexed data; no physical datapath timing, replacement, bounded real interconnect, private hierarchy composition, RTL refinement, full architectural TSO/PSO axiomatic equivalence, or full speculative correctness is claimed. WT forwarding in one macro is an abstraction, not constant-depth hardware latency. The generic temporal lifting remains a mathematical argument from checked premises.
