# Manuscript provenance and claim boundaries

Paper baseline: repository commit [f1f324d](https://github.com/wachub/cache-coherence-proof-reuse/commit/f1f324d47c56a7033fe4af4b0539eb23ff3805f1); paper automation checkpoint [9c85483](https://github.com/wachub/cache-coherence-proof-reuse/commit/9c85483bdb4c9fd9057d2e496234a75a052017e8). These contain identical underlying protocol/verifier code. The paper uses the source as the reference semantics, not as a claim that a physical protocol or chip has been fabricated.

| Manuscript claim | Source and evidence | Qualification |
|---|---|---|
| Symbolic control rank, MESI/MOESI line induction and actor-labelled projection | [PARAMETERIZED_PROGRESS.md](../../docs/PARAMETERIZED_PROGRESS.md), [PARAMETERIZED_MULTILINE.md](../../docs/PARAMETERIZED_MULTILINE.md); five-layer [paper CI](https://github.com/wachub/cache-coherence-proof-reuse/actions/runs/52095044436) | 474 solver checks, including two SAT witnesses. Bound is derived in modeled rounds from checked premises, not physical cycles. |
| Backing hierarchy, TSO/PSO, actual payload and buffered publication | [HIERARCHY_WEAK_MEMORY.md](../../docs/HIERARCHY_WEAK_MEMORY.md), [INSTRUCTION_STARVATION.md](../../docs/INSTRUCTION_STARVATION.md) | Resident shared levels, explicit limits on optional and bypass service, operational fragment only. |
| Mini-ISA, eviction, ROB, real speculative misses, direct-mapped capacity | [MINIISA_SPECULATION_EVICTION.md](../../docs/MINIISA_SPECULATION_EVICTION.md), [ROB_SPECULATION_CAPACITY.md](../../docs/ROB_SPECULATION_CAPACITY.md), [verification audit](../../docs/MATHEMATICAL_RIGOUR.md) | Integrated single-command model; capacity audit checks three properties over all 77 normal variants. No full commercial ISA/RTL, timed-trace or side-channel theorem. |
| C26: integrated invariant over all actual variants | [Proof statement and assembly](https://github.com/wachub/cache-coherence-proof-reuse/blob/3f94860eecb2577645654b9204a5e3bb015dd5b9/docs/FROZEN_INTEGRATED_INDUCTION.md), [coverage](https://github.com/wachub/cache-coherence-proof-reuse/blob/3f94860eecb2577645654b9204a5e3bb015dd5b9/proofs/evidence/frozen-integrated-induction/integrated-coverage.json), [fresh 17-module regression](https://github.com/wachub/cache-coherence-proof-reuse/blob/3f94860eecb2577645654b9204a5e3bb015dd5b9/proofs/evidence/frozen-integrated-induction/integrated-regression.json) | 11 init, 957 preservation (87 cases × 11 families), 1 expected SAT witness; 37 decomposition checks. All initial UNKNOWN resolved by exact retry or checked decomposition. |
| C27: constructive actor totality | [Proof statement and assembly](https://github.com/wachub/cache-coherence-proof-reuse/blob/3f94860eecb2577645654b9204a5e3bb015dd5b9/docs/FROZEN_CONSTRUCTIVE_TOTALITY.md), [coverage](https://github.com/wachub/cache-coherence-proof-reuse/blob/3f94860eecb2577645654b9204a5e3bb015dd5b9/proofs/evidence/frozen-integrated-induction/constructive-totality.json) | Every reachable state and every unseen actor has a legal successor; 87 acyclic case witnesses, 106 UNSAT / 2 expected SAT. Idle ticks count; useful progress is separate. |
| C28: integrated end-to-end bounded progress | [Theorems and mathematical assembly](https://github.com/wachub/cache-coherence-proof-reuse/blob/3f94860eecb2577645654b9204a5e3bb015dd5b9/docs/FROZEN_BOUNDED_PROGRESS.md), [coverage](https://github.com/wachub/cache-coherence-proof-reuse/blob/3f94860eecb2577645654b9204a5e3bb015dd5b9/proofs/evidence/frozen-integrated-induction/bounded-progress-coverage.json), [arithmetic/ghost induction](https://github.com/wachub/cache-coherence-proof-reuse/blob/3f94860eecb2577645654b9204a5e3bb015dd5b9/proofs/evidence/frozen-integrated-induction/bounded-progress-budget.json), [resolution and bridges](https://github.com/wachub/cache-coherence-proof-reuse/blob/3f94860eecb2577645654b9204a5e3bb015dd5b9/proofs/evidence/frozen-integrated-induction/bounded-progress-resolution.json), [initial attempts](https://github.com/wachub/cache-coherence-proof-reuse/blob/3f94860eecb2577645654b9204a5e3bb015dd5b9/proofs/evidence/frozen-integrated-induction/bounded-progress-attempts.json) | All 2,492 primary goals covered: 2,475 directly UNSAT, 17 by decomposition; 29 resolution/bridge and 19 arithmetic/ghost checks. Head retire/trap and coherent store publication are separate exact endpoints. No independently kernel-checked concrete theorem, no independent SMT proof-object replay. |
| Multi-TBE/credit backend | [CHI_TBE_EXTENSION.md](../../docs/CHI_TBE_EXTENSION.md) | Independent target; 207 + 63 checks, 27 derived conclusions; not wire-compatible CHI, integrated ROB/VM or bounded pre-credit admission. |
| Virtual memory | [VIRTUAL_MEMORY_MMU.md](../../docs/VIRTUAL_MEMORY_MMU.md) | Independent physical frontend; immutable page tables and finite TLB; dynamic mappings and full timed response remain open. |
| Full proof regression | [Historical CI 49744316493](https://github.com/wachub/cache-coherence-proof-reuse/actions/runs/49744316493), tested commit 5a16fb80b3786b70a97459b852c2c3fa91f0106e; [local replay manifest](evidence/full-replay-2026-12-27.json) | 3,202 final expected SMT answers (3,181 UNSAT / 21 SAT), 27 derived conclusions. The local run encountered one initial UNKNOWN at 10 s/query; retry at 30 s/query passed. No code changes. Recorded historical and current local runs are different. |
| Generic rank/coverage/response proofs | [MATHEMATICAL_RIGOUR.md](../../docs/MATHEMATICAL_RIGOUR.md), [Lean CI](https://github.com/wachub/cache-coherence-proof-reuse/actions/runs/49742324585) | Generic Lean lemmas conditional on concrete premises; concrete SMT-to-Lean instantiation and independent solver-certificate validation not mechanized. |
| Historical compositional client theorem reuse | [HANDOFF_CONTRACTS.md](../../docs/HANDOFF_CONTRACTS.md) and [PROOF_STATUS.md](../../docs/PROOF_STATUS.md) | 12 local client lemmas reused 84 times after fresh gates; fixed 4-core configurations, not proof transfer for arbitrary source. |
| Restricted independent German design policy experiment | [design gate README](../../research/agent_progress/README.md), [results.json](../../research/agent_progress/results.json) | Recorded prior experiment, not rerun for manuscript. Source fetched separately from pinned external repo; N=3 finite oracle and deadline, symbolic proof conditional on specified scheduler and supplied templates. No generalized speedup claim. |

The current manuscript foregrounds the integrated architectural bounded-progress results while retaining the reference architecture and restricted tool experiment. It does not present the prospective general certificate calculus in [CAV_BOUNDED_PROGRESS_WIP.md](../../docs/CAV_BOUNDED_PROGRESS_WIP.md) as implemented. The literature comparison cites original works, not an exhaustive novelty audit. The author field remains anonymous but the repository and artifact link identify the owner; this **public development draft is not a blind submission**. The repository does not currently expose a root LICENSE file: the paper uses “open reference” to mean publicly inspectable source, not a legal open-source license claim.

## Full replay

From the repository root on Linux with Python and libz3.so.4, run:

```sh
bash paper/cav/scripts/run_full_replay.sh
```

This reproduces the final timeout schedule in the replay manifest, writes fresh SMT-LIB queries, raw responses, summaries and source hashes to proof-output/cav-full/, and stops if any module rejects its results. Do not count derived conclusions as solver calls. The manifest is a compact report of the local run, not a substitute for the full raw queries, which are reproducible. Historical CI evidence may expire under GitHub artifact retention policies.

## Frozen integrated proof revision (2026-12-31)

The manuscript branch remains isolated from the proof branch. Controller
source is pinned to `f1f324d47c56a7033fe4af4b0539eb23ff3805f1`. The integrated
proof programs and evidence are available at
[3f94860eecb2577645654b9204a5e3bb015dd5b9](https://github.com/wachub/cache-coherence-proof-reuse/commit/3f94860eecb2577645654b9204a5e3bb015dd5b9)
on `proof/frozen-integrated-induction`. The compare against the controller
commit shows no changes in any `tools/parameterized_*.py` model module.
The paper's five-layer CI build does **not** replay these additional gates.
The counts in the manuscript are the recorded completed C26--C28 runs,
not new solver runs during this manuscript update.

In a separate checkout of the repository, run:

```sh
git fetch origin proof/frozen-integrated-induction
git switch --detach 3f94860eecb2577645654b9204a5e3bb015dd5b9
python3 tools/integrated_induction_gate.py --work-dir /tmp/frozen-induction --jobs 4
python3 tools/verify_integrated_totality.py --output-dir /tmp/frozen-totality --jobs 4 --timeout-ms 10000
python3 tools/integrated_progress_gate.py --work-dir /tmp/frozen-progress --jobs 5
# Verify existing complete exact-query inventories:
python3 tools/integrated_induction_gate.py --work-dir /tmp/frozen-induction --check-existing
python3 tools/integrated_progress_gate.py --work-dir /tmp/frozen-progress --check-existing
```

Use Z3 4.13.3.0 and the recorded solver settings for reproduction.
The complete proof notes document the dependencies, source digests,
per-query manifests, timeout retries and checked decompositions; the
gates bind preceding evidence to the exact source. Replay reports are not
standalone solver certificates. The 3,202-check legacy regression was
freshly rerun for C26; C27/C28 reuse that source-identical regression.
The C28 rank/refinement/eviction and clock checks were fresh.

For arbitrary legal positive finite N, L, D, Q, R, C, P, G, nonnegative K,
valid trap vectors and the modeled mode choices:

- Round ticks: M = N + L + NL + LD (called T in C28).
- Busy backend: B = 8N + 13 rounds.
- Retained replacement wait: W = 13 rounds.
- Nonhalted architectural head to retirement or synchronous trap:
  H M ticks, H = (Q+3)(8N+13) + 17Q + 75.
- Accepted live store ticket to coherent publication even if halted:
  V M ticks, V = Q(K+1)(24N+110).
- Head completing by store enqueue to coherent publication: (H+V) M ticks.

The theorems quantify over maximal initialized legal traces of the exact
symbolic architecture. Scheduler coverage is internal to the frozen
semantics, not extra external fairness. Proof assembly is ordinary finite
induction, constructive witness/case reasoning and quantitative temporal
composition from SMT-checked local premises, including scalar arithmetic
and ghost-count induction. An independent kernel replay would require
certified concrete premise proofs (or independently checked solver
certificates and encoding) as well as a checked temporal assembly.
The result is not a full SC/TSO/PSO trace-refinement theorem or a proof
of the historical fixed-core payload/speculative-write model, virtual
memory/multi-TBE integration, RTL, or physical timing.
