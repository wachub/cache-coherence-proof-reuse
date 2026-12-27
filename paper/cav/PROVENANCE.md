# Manuscript provenance and claim boundaries

Paper baseline: repository commit [f1f324d](https://github.com/wachub/cache-coherence-proof-reuse/commit/f1f324d47c56a7033fe4af4b0539eb23ff3805f1); paper automation checkpoint [9c85483](https://github.com/wachub/cache-coherence-proof-reuse/commit/9c85483bdb4c9fd9057d2e496234a75a052017e8). These contain identical underlying protocol/verifier code. The paper uses the source as the reference semantics, not as a claim that a physical protocol or chip has been fabricated.

| Manuscript claim | Source and evidence | Qualification |
|---|---|---|
| Symbolic control rank, MESI/MOESI line induction and actor-labelled projection | [PARAMETERIZED_PROGRESS.md](../../docs/PARAMETERIZED_PROGRESS.md), [PARAMETERIZED_MULTILINE.md](../../docs/PARAMETERIZED_MULTILINE.md); five-layer [paper CI](https://github.com/wachub/cache-coherence-proof-reuse/actions/runs/52095044436) | 474 solver checks, including two SAT witnesses. Bound is derived in modeled rounds from checked premises, not physical cycles. |
| Backing hierarchy, TSO/PSO, actual payload and buffered publication | [HIERARCHY_WEAK_MEMORY.md](../../docs/HIERARCHY_WEAK_MEMORY.md), [INSTRUCTION_STARVATION.md](../../docs/INSTRUCTION_STARVATION.md) | Resident shared levels, explicit limits on optional and bypass service, operational fragment only. |
| Mini-ISA, eviction, ROB, real speculative misses, direct-mapped capacity | [MINIISA_SPECULATION_EVICTION.md](../../docs/MINIISA_SPECULATION_EVICTION.md), [ROB_SPECULATION_CAPACITY.md](../../docs/ROB_SPECULATION_CAPACITY.md), [verification audit](../../docs/MATHEMATICAL_RIGOUR.md) | Integrated single-command model; capacity audit checks three properties over all 77 normal variants. No full commercial ISA/RTL, timed-trace or side-channel theorem. |
| Multi-TBE/credit backend | [CHI_TBE_EXTENSION.md](../../docs/CHI_TBE_EXTENSION.md) | Independent target; 207 + 63 checks, 27 derived conclusions; not wire-compatible CHI, integrated ROB/VM or bounded pre-credit admission. |
| Virtual memory | [VIRTUAL_MEMORY_MMU.md](../../docs/VIRTUAL_MEMORY_MMU.md) | Independent physical frontend; immutable page tables and finite TLB; dynamic mappings and full timed response remain open. |
| Full proof regression | [Historical CI 49744316493](https://github.com/wachub/cache-coherence-proof-reuse/actions/runs/49744316493), tested commit 5a16fb80b3786b70a97459b852c2c3fa91f0106e; [local replay manifest](evidence/full-replay-2026-12-27.json) | 3,202 final expected SMT answers (3,181 UNSAT / 21 SAT), 27 derived conclusions. The local run encountered one initial UNKNOWN at 10 s/query; retry at 30 s/query passed. No code changes. Recorded historical and current local runs are different. |
| Generic rank/coverage/response proofs | [MATHEMATICAL_RIGOUR.md](../../docs/MATHEMATICAL_RIGOUR.md), [Lean CI](https://github.com/wachub/cache-coherence-proof-reuse/actions/runs/49742324585) | Generic Lean lemmas conditional on concrete premises; SMT-to-Lean bridge not mechanized. |
| Historical compositional client theorem reuse | [HANDOFF_CONTRACTS.md](../../docs/HANDOFF_CONTRACTS.md) and [PROOF_STATUS.md](../../docs/PROOF_STATUS.md) | 12 local client lemmas reused 84 times after fresh gates; fixed 4-core configurations, not proof transfer for arbitrary source. |
| Restricted independent German design policy experiment | [design gate README](../../research/agent_progress/README.md), [results.json](../../research/agent_progress/results.json) | Recorded prior experiment, not rerun for manuscript. Source fetched separately from pinned external repo; N=3 finite oracle and deadline, symbolic proof conditional on specified scheduler and supplied templates. No generalized speedup claim. |

The current manuscript is a technical reference/tool-oriented paper. It does not present the prospective general certificate calculus in [CAV_BOUNDED_PROGRESS_WIP.md](../../docs/CAV_BOUNDED_PROGRESS_WIP.md) as implemented. The literature comparison cites original works, not an exhaustive novelty audit. The author field remains anonymous but the repository and artifact link identify the owner; this **public development draft is not a blind submission**. The repository does not currently expose a root LICENSE file: the paper uses “open reference” to mean publicly inspectable source, not a legal open-source license claim.

## Full replay

From the repository root on Linux with Python and libz3.so.4, run:

```sh
bash paper/cav/scripts/run_full_replay.sh
```

This reproduces the final timeout schedule in the replay manifest, writes fresh SMT-LIB queries, raw responses, summaries and source hashes to proof-output/cav-full/, and stops if any module rejects its results. Do not count derived conclusions as solver calls. The manifest is a compact report of the local run, not a substitute for the full raw queries, which are reproducible. Historical CI evidence may expire under GitHub artifact retention policies.
