# Scope and status of the archived proofs

This index is deliberately conservative. Each entry describes **what the accompanying recorded proof or checker establishes under the model assumptions**. A result stated as "inductive" refers to a proof of arbitrarily long executions for *fixed* numbers of cores/lines, not a proof for arbitrary sizes.

| Milestone | Checked method | Scope | Important limits |
|---|---|---|---|
| Explicit-state MSI | All reachable states in finite graph | 2–4 cores; single cache line; finite writes | Does not imply generalized parameters or RTL |
| Single-line SMT | Init/step/safety UNSAT induction | Multiple fixed core counts (reported 2–16); symbolic write versions | One line; transaction serialization; no full trace theorem |
| Two-line publication | SMT induction for message passing and mutant | 2 cores; 2 lines; fixed publication pattern | Release-order constraint partly at frontend interface |
| FIFO publication | SMT induction for concrete two-slot store-buffer behavior | 2 cores; three lines including flag; fixed program | Not arbitrary instruction streams or queue size |
| Flush/invalidate | Finite-state exhaustive checking | 2–3 cores; 2–3 addresses; small value sets | Alternative single global lock model, not MESI/MSI proof |
| Four-core MSI+SC | SMT induction of safety and frontend atomic completions; paper-level trace argument for SC | 4 cores; 2/3 lines; one active op/core | Trace-level SC claim not separately mechanized; no liveness |
| Speculative load delta | SMT induction + bad mutant/witnesses | 4 cores; 2 lines; 1 speculative load/core | Abstract version token; no real load queue, no RTL |
| Speculative store delta | SMT induction + two mutants/witnesses | 4 cores; 2/3 lines; 2 queued stores/core | Private writes only until confirmed, strict FIFO retirement, no forwarding |

**Major omitted obligations across the archive**: parameterized cache/line counts; formal complete trace refinement from a real ISA; realistic RTL and physical implementation; progress (deadlock/livelock/starvation); cache replacement, TLBs, coherence bypasses, DMA/GPU traffic, interrupts, power failures, finite-width token wraparound. The model is intended as an incremental proof experiment rather than a validated production hardware specification.

**Recorded results vs newly rerun checks.** The stage-specific JSON files are archived outputs from previous work. `tools/verify_representative.py` reruns a small selection against the locally available Z3 library and reports fresh results. A successful replay does not independently audit the correctness of all modeling assumptions.

## v1.5 progress / deadlock / livelock / starvation analysis

No model transitions changed. `tools/liveness_verify.py` and
`docs/LIVENESS_PROGRESS_ANALYSIS.md` machine-check local transaction-enabledness, persistence of enabled servicing guards,
well-founded rank descent, speculative frontend enabledness, conditional combined
system enabledness, and whole-model rank framing for four cores and two/three
lines. The 4-core rank is positive and at most 24 while a transaction is active.

**Do not claim full starvation freedom or unconditional liveness.** Z3 found
reachable repeating 18-step cycles in **both full combined models** where a
queued request is bypassed indefinitely under weak fairness of *internal*
protocol scheduling. A distinct reachable write-completion stall follows from
the inherited immutable payload-version representation. See the proof report
for assumptions and separate results. The full safety regression and 24 unit
tests passed without modifying historical models.

## v2.0 MESI/MOESI selectable extension

See `../MESI_MOESI_EXTENSION_v2_0.md` for the formal scope, new variants, SMT proofs, witnesses, negative controls, and commands. Safety induction for 4 cores × 2/3 lines passed for MESI and MOESI. 4×2 local progress obligations passed, but no global temporal-liveness certificate or full SC refinement theorem has been produced. **Do not reuse v1.9 MSI proof hashes as proofs of these changed systems.**

## Ownership-handoff contract prototype — 2026-11-13

See [HANDOFF_CONTRACTS.md](HANDOFF_CONTRACTS.md) and
[the release record](results/handoff_contracts_release.json). The new
`experiments/14_handoff_contracts` preserves historical sources and adds an
isolated pairwise acknowledgement-consumption macro to the asynchronous v2.0
MESI/MOESI model. Fresh checks with Z3 **4.8.12.0**, four cores and **two/three
lines**, passed for both unchanged baselines and edited variants. The existing
two speculative stores and one speculative read per core remain unchanged.

Checked: complete initialization/induction, per-line safety, speculative-effect
contracts, nine handoff guarantees, client projection/actual-step bridges, and
each new pair step's expansion to two original steps. Four 26-step successful
handoffs are SAT. All 16 deliberately broken mutant/configuration combinations
have reachable, replayed contract failures. Premature-ack and premature-grant
mutants additionally reach concrete writable/readable conflicts (25 and 21
steps respectively). Early release is claimed only as a contract violation.

Twelve implementation-independent local read/store/CAS lemmas were solved once
and reused 84 times across the other seven accepted backend/configuration
combinations, after fresh applicability checks. This is **narrow compositional
client-theorem reuse**, not transfer of arbitrary old concrete certificates or
a demonstrated verification speedup. Contracts and scenario seeds are authored;
formula comparison, guarantee checking, localization and bounded suffix search
are automatic. Saved solver results are not independently checked SMT proofs.

Fresh 4×2/4×3 original fast-verifier and compositional release checks, including
all required mutants, passed; the full **62-test** suite passed. Global temporal
liveness, full SC trace refinement, arbitrary-core correctness, general
cross-encoding certificate transfer, and production-protocol adapters remain
unproved/unimplemented. The separate atomic hierarchy is not used.

### Selective integration onto the MESI/MOESI branch

The handoff prototype and its standalone Z3-response parser are integrated on
`feature/mesi-moesi-composable` without the hierarchy implementation or tests.
The hierarchy remains on `experiment/hierarchical-cache-width-v2.1`; `main`
and the original handoff branch are preserved. The 62-test result above is the
original development-branch run. This branch's full suite has **55 passing
tests**, including a standalone regression for malformed solver output. See
[the fresh integration record](results/handoff_moesi_integration.json) for
source hashes, release checks and branch provenance.
