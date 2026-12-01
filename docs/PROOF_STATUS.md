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

### Local cache composition rule and acknowledgement progress

The [local rule implementation and scope](CACHE_COMPOSITION_RULE.md) now expose
an explicit solver-checked safety rule and its cache-specific premises in the
GUI. The [fresh result record](results/cache_composition_rule.json) uses Z3
4.8.12.0, four cores, two/three lines, two speculative store slots and one
speculative read per core, for both MESI and MOESI.

- One generic local safety rule is UNSAT; omitting each of its three premises
  produces a SAT negative control.
- Twenty checks show the handoff guarantees supply the next client invariant.
- 120 checks establish local ready-pair enabledness and removal of two wait
  obligations for all configured core pairs and lines.
- 240 local concrete Read/Store/CAS conclusions are derived by substitution
  into the checked rule, with exact dependency artifacts and zero solver calls
  per application. Twelve client lemmas are freshly solved and reused 84 times.
- All 24 baseline/candidate/mutant cases pass their expected checks, including
  reachable successful handoffs and replayed mutant violations. Fresh original
  4×2 and 4×3 safety/compositional regression gates and mutants pass without cache.
- All 78 tests pass, including independent solver checks of composed local
  conclusions, broken-rule/premise/update controls and evidence-integrity checks.

The generic rule is a local logical safety fragment inspired by assume/guarantee
reasoning. It is not a mechanization of the Abadi–Lamport temporal theorem.
The local pair results do not imply global deadlock freedom, starvation freedom
or eventual request completion. Full SC refinement and arbitrary-N correctness
remain unproved. Original model transition formulas and invariants are unchanged.

### Arbitrary finite line count at the abstract client interface

The [symbolic line argument](ARBITRARY_LINE_COMPOSITION.md) uses unbounded
integer indices and array state rather than a sweep over line counts. At four
fixed cores, 51 UNSAT obligations cover initialization, environment preservation,
operation preservation, operation correspondence, result correctness and framing
of other lines. Three SAT witnesses execute initialization, a permission grant
and Read/Store/CAS. An unframed store produces a SAT invariant violation.

Generalization over the arbitrary observer index and ordinary mathematical
induction lift these checked premises to any finite positive number of lines
at the abstract interface. The lifting argument is documented mathematics,
not a separate proof-assistant/temporal certificate. An all-line correspondence
theorem for the concrete MESI/MOESI backend is still unproved.

The GUI accepts any positive line count or list and also provides a standalone
`line-rule` mode. The [fresh record](results/arbitrary_line_composition.json)
includes the general interface checks, passing three-core/four-line concrete
MESI and MOESI compositions, source hashes and the passing 84-test suite, using
Z3 4.8.12.0. Concrete results remain per configuration; global deadlock freedom,
liveness, full SC refinement and arbitrary-core correctness remain open.

### Proof/GUI robustness audit

The [robustness record](results/composition_robustness.json) reruns all 24
four-core/two- and three-line MESI/MOESI handoff cases with fresh checks and
mutants. All pass; eight accepted backends have SAT initialization witnesses,
and no unsafe variant reuses client lemmas. All 51 symbolic-line safety
obligations still pass. Original no-cache safety/compositional release gates
and their mutants also pass at both line counts. All 100 tests pass.

The audit adds exact gate-inventory validation, stale-summary invalidation,
strict solver-output parsing, failed-CAS/ABA tests, and real subprocess tests
for cancellation and I/O failures. Desktop checks exercise proof completion,
incomplete zero-exit runs, captured configuration and close-during-run cleanup.
The scope and outstanding global proof gaps above are unchanged.

### Conditional temporal starvation theorem

The [starvation proof](STARVATION_FREEDOM.md) adds a Lean-kernel-checked general
infinite-trace theorem and state-machine lifting theorem. Under weak fairness
of each line's **combined** servicing/start event, weak fairness of each core's
ask event, and strong fairness of each core's completion event, every issued
architectural request eventually reaches its first completion. The same command
persists throughout the busy interval. There is no bounded execution horizon,
finite payload set or fixed instruction sequence in this theorem.

Fresh Z3 checks instantiate its local premises for four cores, two/three lines,
MESI/MOESI, and baseline/pairwise acknowledgement handlers. Full initialization,
invariant induction and safety are included. A proof-only invariant ties active
grants to CPU operations; initialization, state layout and all protocol
transitions remain unchanged. Positive Read/Store/CAS-success/CAS-failure traces
are initialized and independently replayed. Removing round-robin selection or
the necessary invariant strengthening fails the expected local premise.

The general temporal/state-machine proof and integer-to-natural rank conversion
are independently kernel checked. The actual Python SMT encoding, its
interpretation as the Lean contract fields, and Z3 UNSAT validity remain trusted;
SMT certificates are not kernel replayed. Thus this advances beyond the earlier
one-step/lasso analysis without claiming a native kernel encoding of the whole
concrete model. See [the release record](results/starvation_freedom.json).

The release has **4,444 UNSAT obligations**, **16 expected SAT negative controls**,
and **32 initialized/replayed completion traces** across eight configurations,
using Z3 4.8.12.0 and Lean 4.19.0. All **111 tests** pass with the Lean checks
enabled. Both original 4×2/4×3 no-cache safety/compositional regressions and
their mutant-detection gates pass. A real GUI run checks the theorem, concrete
backend, evidence view and report export.

Unconditional scheduler progress, pre-issue/unconfirmed speculative retirement,
all-size concrete backend correctness and full SC trace refinement remain open.
Earlier reports' statements that they did not prove temporal liveness remain
accurate for those runs. The GUI offers this as a separate `starvation` check;
successful safety composition alone does not establish it.

### Ordinary-path sequential-memory trace refinement

[SC_REFINEMENT.md](SC_REFINEMENT.md) describes the new ordinary-only view of
the unchanged MESI/MOESI backends. It retains all directory/network actions and
ordinary issue/ask/completion formulas, while excluding speculative delta steps.
Fresh SMT obligations check full initialization/induction, a reference-memory
simulation for **every retained step**, cross-line framing, input preservation,
read/CAS results and single-inflight call/return discipline.

Lean checks that invariant-preserving simulations lift every finite execution
to a sequential completion history with matching, per-core ordered calls and
returns. Concrete SMT encoding/validity and its interpretation as Lean premises
remain trusted. This is an ordinary-path operational SC result, with no fairness
premise, rather than the full combined speculative-system theorem. See the
[release index](results/sc_ordinary_refinement.json) for exact sizes and evidence.

The four-core, two/three-line MESI/MOESI baseline/pairwise matrix passes all
**2,132 fresh induction/simulation obligations**. There are **32 initialized,
replayed positive operation traces**, **eight reachable wrong-read controls**,
eight valid two-line publication SAT queries and eight stale-outcome UNSAT
queries. The original four-core/two- and three-line fresh safety/compositional
release gates and mutant detection pass. All **121 tests** pass with Lean enabled.
