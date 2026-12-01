# Auditing handoff assumptions and reusing local client proofs

## Active branch and parked hierarchy

**Branch cleanup, 2026-12-02:** the branch names described below are historical.
Their exact tips and complete reachable history are saved in the verified
`archives/branch-history-2026-12-02.bundle`; see `archives/README.md`. The ongoing
branch is `feature/mesi-moesi-composable`; the hierarchy remains outside its
active model sources.

The active protocol work is on `feature/mesi-moesi-composable`. The handoff
prototype was selectively integrated from commit `1860712` on
`codex/handoff-contract-audit`, together with its small `tools/z3_output.py`
dependency from `adb3aae`. The hierarchy implementation and its verifiers/tests
were not imported. Its existing branch,
`experiment/hierarchical-cache-width-v2.1`, remains available for later work;
`main` and the original development branches are preserved.

The protocol and proof formulas are unchanged by this integration. The original
62-test release record includes hierarchy tests on the original development
branch; the current branch has its own fresh
[integration record](results/handoff_moesi_integration.json) and regression log.

## What the prototype does

The [symbolic line rule](ARBITRARY_LINE_COMPOSITION.md) proves abstract client
safety with no finite upper bound on the number of lines. The concrete backend
projection, bridge and full-induction checks still run at selected counts.

The new [local cache composition rule](CACHE_COMPOSITION_RULE.md) adds a
solver-checked local inference rule, cache guarantee-to-client assumption
checks, pair-ack enabledness/descent checks, and derived conclusion artifacts.
The GUI exposes the rule and its evidence. Global deadlock freedom and temporal
liveness remain open; this is not a formalization of Abadi–Lamport Theorem 2.

`tools/verify_handoff.py` compares the actual SMT transition formulas of a
reference asynchronous MESI/MOESI backend with small protocol edits. It checks
a fixed vocabulary of consumer assumptions as producer guarantees, localizes
violations to transition schemas, seeks reachable counterexamples, and refuses
to apply an old client theorem unless the edited backend passes fresh proof
gates.

The GUI composition choice is the acknowledgement handler. `--candidate baseline`
checks the baseline only; `--candidate batch_ack` (the default) also checks
pairwise acknowledgement handling against the baseline. Read, Store and CAS
remain enabled together and all their client lemmas and bridges are checked.
Backend initialization/induction, all nine producer contracts and the shared
interface projection are mandatory fresh gates. The earlier experimental
`--client-ops` selector has been removed.

Composition results show fresh gates, local rule applications and negative
controls separately. The pairwise candidate now has local ready-handler
enabledness and wait-count descent checks, not a global deadlock/progress proof.
The standalone progress tools cover the original v2.0 backend; their results
must not be transferred to the pairwise candidate automatically.

This is a narrow, runnable proof-reuse prototype. It is **not** automatic
invention of contracts, general semantic transfer of arbitrary old concrete
proofs, or a production-protocol integration. The reused results are deliberately
small local read/store/CAS client theorems. The expensive complete concrete
induction remains a mandatory fresh check for every accepted configuration.

## Explicit contract and assumption drift

`tools/handoff_contracts.py` supplies nine named assertions. They concern:

1. A pending invalidation acknowledgement means the cache has relinquished
   readable permission and has no pending grant.
2. A writable cache or exclusive grant excludes other caches' readable and
   pending permissions.
3. Pending grants carry the current coherent version.
4. Readable copies carry the current coherent version.
5. Current data remains in memory, a dirty cache, an owner response, or a grant.
6. Responses belong to a compatible active transaction.
7. Directory release leaves no handoff messages or wait obligations outstanding.
8. Creating an exclusive grant requires the wait set to be empty.
9. Consuming an acknowledgement requires its active wait obligation and a
   cache that has relinquished permission.

The eighth clause intentionally describes this implementation's serialization
discipline. It is sufficient, not claimed necessary for all coherence
protocols. For example, a future fused last-ack-plus-grant implementation could
be correct while requiring a different contract. The tool must reject such a
contract change until the reference and clients are revalidated.

For each clause `C`, the audit asks:

```text
I_reference(s) ∧ T_candidate(s,s′) ∧ ¬C(s,s′)
```

It never assumes `I_reference(s′)`. That would mask precisely the transitions
we want to detect. Event predicates such as acknowledgement consumption and
transaction release are defined by pre/post state changes, not guessed from
action names. All transitions, all configured cores, and all lines participate
in the aggregate checks. Formula diffs identify additions/removals/changes;
SMT implication checks, rather than the diffs themselves, determine which
consumer assumptions are no longer discharged.

A failed aggregate is localized to changed/added transitions if the invariant
and declarations are identical. If that context changes, all candidate steps
are considered. A changed vocabulary or unsuccessful reference audit prevents
compatibility comparison. Unknown edit names and duplicate transition labels
are hard errors. There is no default classification of an unknown action as
architectural stuttering.

The inferred result is **which authored guarantees hold for the actual formula
under the reference invariant**. It is not discovery of a globally minimal
network-ordering assumption, nor an analysis of prose specifications.

## Exactly what is reused

The abstract client interface contains only:

- Per-core readable/writeable permission and cached version.
- The coherent version and mutable symbolic payload array.
- The acting core's observed value, CAS expected value, desired value and result.

It contains no directory owner, share set, phase, wait bits, messages, protocol
variant, or number of lines. Its invariant `K` states that a writable cache is
readable and excludes all other readable caches, and that every readable cache
holds the coherent version.

For each configured core, three separate SMT lemmas are solved once:

```text
K(x) ∧ ClientRead_c(x,x′)  ⇒ K(x′) ∧ correct_read_result
K(x) ∧ ClientStore_c(x,x′) ⇒ K(x′) ∧ correct_memory_update
K(x) ∧ ClientCAS_c(x,x′)   ⇒ K(x′) ∧ correct_return_value_and_conditional_update
```

CAS compares payload **values**, not versions; distinct versions may carry the
same value. No core-symmetry argument is assumed: there are 12 separate lemmas
for four cores.

For each accepted backend `B`, fresh checks establish:

```text
Init_B ⇒ I_B
I_B ∧ T_B ⇒ I_B′
I_B ⇒ K(project_B(s))
I_B ∧ ActualComplete_B,c,op,line ⇒ ClientOp_c(project_B(s), project_B(s′))
```

The projection and operation correspondence are checked for every concrete
core and line. Substituting the projection into a previously checked client
lemma proves its local postcondition for that backend's corresponding actual
completion. Ordinary induction makes `I_B` available at every reachable state.
This is the composition argument; it does not involve equating old and new
concrete transition formulas.

The runner checks baseline and edited backend safety, all nine handoff
guarantees, client projections, actual-step correspondence, speculative-effect
contracts and per-line safety. For `batch_ack`, it additionally checks all pair
macro expansions and a reachable successful handoff.

Only then does `Evidence.reuse` apply the existing local client lemmas. It
requires exact full query bytes, solver version/options, hashes, an intact
reference query artifact and successful fresh gates. A reused record explicitly
reports `solver_calls: 0`. No client theorem is applied to a rejected mutant.

This combines **semantic applicability across different backend formulas** with
**exact identity of the theorem being reused**. It differs from reusing a cached
old whole-system query: the changed concrete backend is freshly checked against
the stable interface. It also differs from transferring an arbitrary concrete
proof across a changed state encoding; that broader problem remains open.

Saved UNSAT records plus queries are trusted local solver evidence, not proof
objects checked by an independent SMT proof checker. Hashes detect changes; they
do not authenticate a fabricated solver result. The prototype only reuses
results generated within the current invocation and does not import arbitrary
external caches.

## Reachable counterexamples, not just induction failures

The tool includes authored, reproducible prefixes reaching common situations:
two clean sharers, an exclusive request awaiting invalidations, a shared grant
in flight, and a dirty-owner response awaiting acceptance. Each prefix starts
at the actual initialization and uses actual transition formulas.

After the prefix, bounded model checking selects from **all transitions of the
full configured candidate system**. It automatically selects the offending
core/action and a suffix reaching a failed contract. No old invariant is
asserted along a mutant trace. For premature acknowledgements and premature
grants, a further suffix search seeks a concrete writable/readable conflict.

The solver model includes message bits, permissions, versions and payload
values. A strict parser rejects missing values, malformed results and embedded
solver errors. Each selected path and displayed scalar valuation is then
checked by a separate SAT replay query with fixed transition choices.

These are **seeded** bounded searches, not unrestricted counterexample search
from scratch, shortest counterexamples, or completeness proofs. A failure to
find a trace remains inconclusive. `unknown` is never a proof or evidence of
absence. Early directory release is reported as a reachable contract failure;
the prototype does not claim that this mutant necessarily causes architectural
data corruption. Dropped dirty data violates the explicit data-custody property.

## Reproduction and artifacts

```bash
python3 tools/verify_handoff.py --cores 4 --lines 2 3 --variant both \
  --check-mutants --no-cache --output-dir artifacts/handoff_contracts

python3 tools/compositional_verify.py --cores 4 --lines 2 --no-cache \
  --baseline --full-regression --check-mutants --output-dir /tmp/handoff_compositional_4c2l
python3 tools/compositional_verify.py --cores 4 --lines 3 --no-cache \
  --baseline --full-regression --check-mutants --output-dir /tmp/handoff_compositional_4c3l

python3 tools/fast_verify.py --cores 4 --lines 2 \
  --verify-baseline --full-regression --check-mutants --no-cache
python3 tools/fast_verify.py --cores 4 --lines 3 \
  --verify-baseline --full-regression --check-mutants --no-cache
python3 -m unittest discover -s tests -v
```

The environment requires Python 3 and `libz3.so.4`; no Python Z3 package is
needed. `--no-cache` makes the fresh-check policy explicit. All backend checks
are always fresh; the measured, within-run application of client lemmas is
intentionally retained. This is not an on-disk solver-result cache.

The output directory contains:

- `REPORT.md`: readable findings and precise proof scope.
- `summary.json`: configuration, full results, source SHA-256 manifest,
  transition/invariant hashes, timings, reuse provenance and traces.
- `client_reference/*.smt2`: standalone abstract client theorem queries.
- Per-configuration `audit`, `full`, `bridge`, `macro` and `localize` queries.
- `counterexample/trace.json`, `model.smt2`, `model.stdout` and `replay.smt2`.
- Positive handoff and concrete permission-failure traces with the same format.

Queries are large, regenerable artifacts ignored by Git. A compact release
record belongs under `docs/results/`. Reported timings include fresh producer
work and distinguish solver reuse from queries actually solved. Process RSS is
a whole-run high-water mark, not per-obligation memory.

## Boundaries and practical next step

The release configurations are four cores and two/three lines, with two
private speculative stores and one speculative read per core, one active
architectural command per core, and one directory transaction per line. Data
and freshness versions are symbolic unbounded integers with mutable payload
arrays. No fairness assumption is required for the proved safety properties.

Abstract message slots do not model message loss/duplication, finite transaction
identifier reuse, finite capacity, arbitrary interconnect queues, or asynchronous
traffic between hierarchy levels. The atomic v2.1 hierarchy is not used.

There is no new global liveness theorem, full SC trace refinement, arbitrary-N
result, hardware implementation claim or performance gain. Current client
lemmas are cheap; fresh bridge checks may cost more than simply reproving them.
The result demonstrates a sound, auditable reuse boundary, not a speedup.

The immediate use is a CI check on this abstract protocol model. Deployment on
an independently maintained simulator or production protocol specification
requires an adapter whose state/event correspondence is validated. The next
useful experiment would be a second independently encoded backend and a larger
client property, preserving this contract and measuring total verification
cost against fresh checking and exact-query caching.
