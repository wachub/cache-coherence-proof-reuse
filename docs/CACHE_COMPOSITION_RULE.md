# Local composition rules for cache clients

The [arbitrary-line client extension](ARBITRARY_LINE_COMPOSITION.md) adds a
symbolic-index safety argument and a standalone GUI mode. It is general over
finite line counts at the abstract interface; concrete backend checks below
remain per selected configuration.

This is a first safety fragment of assume/guarantee composition for the
asynchronous MESI/MOESI models. It is inspired by Abadi and Lamport,
[Composing Specifications](https://lamport.azurewebsites.net/pubs/abadi-composing.pdf),
especially the separation of component assumptions, guarantees and compatibility.
It is **not** a mechanization or full instantiation of their temporal Theorem 2:
agent ownership, realizability and circular temporal reasoning are not formalized.

## The checked local rule

For a concrete completion and its abstract client operation:

| Symbol | Meaning |
|---|---|
| I | Concrete backend invariant in the pre-state |
| B | Actual backend completion transition |
| K | Abstract client permission/value invariant, projected to the backend |
| A | Abstract Read, Store or CAS step, projected to the backend |
| P | Correct result/update and the next client invariant |

The rule is:

```text
I => K                     checked backend projection
I & B => A                 checked operation bridge
K & A => P                 previously checked client lemma
-------------------------------------------------------
I & B => P                 derived local completion result
```

`tools/cache_composition.py` encodes the negation of this rule with five
unconstrained Boolean constants. UNSAT checks validity for every assignment
of truth values, so the rule allows arbitrary formulas to replace its symbols.
For each of the three premises, omitting that premise yields SAT. These
countermodels ensure that the checker detects the loss of an essential link.
These are solver-trusted results, not independent proof-assistant certificates.

The client lemma is proved over an implementation-independent interface.
Substitution of concrete expressions for abstract state symbols preserves its
validity. The exact projected precondition and operation in each application
are the ones checked by the backend projection and bridge. The existing
backend initialization and full induction make I available at reachable states.
The rule then supplies the local postcondition for the corresponding completion.
It does not establish that all backend steps refine an architectural trace.

Each core, line and operation receives a separate derived application record.
No core symmetry or arbitrary-N inference is used. Each application records
the full substitution, its concrete conclusion, exact rule/projection/bridge/client
query hashes, and fresh applicability gates. The application has status
`derived`, with `solver_calls: 0`; it is not reported as another solver UNSAT.
The tests independently solve the concrete conclusions without assuming the
rule's premises as extra axioms, as a separate validation of the construction.

## Cache-specific guarantee supplies the client assumption

For every configured line, the verifier separately checks:

```text
all nine handoff guarantees(s,s') => K(project(s'))
```

This query does **not** assume I(s') or K(s'). The guarantee of fresh readable
versions and exclusive writable ownership supplies the client permission/value
invariant. The check runs over symbolic state and payload values for both MESI
and MOESI. Dropping readable-data freshness produces a SAT negative control.
The actual producer guarantee checks and full backend induction remain fresh.
No old MSI safety certificate is transferred to a changed protocol.

## Local progress of the pairwise acknowledgement handler

For every line and unordered core pair, two additional obligations check:

1. If both acknowledgement and wait bits are set, assigning the specified
   next-state updates satisfies the **actual full pair transition**. Unchanged
   fields are explicitly framed. This constructs a successor rather than
   assuming that a guard alone establishes enabledness.
2. Every pair transition decreases that line's count of wait bits by exactly two.

The enabledness query does not assume the state invariant. The rank query
uses the actual transition. A broken update that retains one wait obligation
yields a SAT rank violation. Existing positive handoff witnesses start at
initialization, reach a successful pair handoff and complete a store. Existing
mutants still require reachable, replayed failures and never receive client
proof reuse.

These facts rule out a stall at a **ready pair handler** and show finite descent
for pair-consumption steps. They do not establish that a pair becomes ready,
that the handler is eventually scheduled, or that another action cannot add
work. They therefore prove neither global deadlock freedom nor eventual request
completion, and require no fairness premise for the local statements themselves.

## GUI and reproduction

The GUI's **Composition rule & evidence** tab explains the rule and lists its
SMT queries, negative controls, cache premises, local progress checks and derived
application artifacts. The **Proof results** tab distinguishes fresh gates,
local conclusions, local progress and unproved global temporal properties.
Historical run summaries without the new evidence are not presented as having
checked the rule.

```bash
python3 tools/verification_gui.py
python3 tools/verify_handoff.py --cores 4 --lines 2 3 --variant both \
  --candidate batch_ack --check-mutants --no-cache \
  --output-dir /tmp/cache_composition_release
python3 -m unittest discover -s tests -p test_cache_composition.py -v
```

The core/line results are fixed-configuration results. Every core retains two
private speculative stores and one speculative read. Proofs assume the current
abstract asynchronous backend, symbolic integer payload/version representation
and architectural interface. Full SC trace refinement, concrete global temporal
liveness, arbitrary-size correctness, hardware correctness and a mechanized
temporal composition theorem remain open. No verification speedup is claimed.

The [recorded four-core matrix](results/cache_composition_rule.json) reports
20 contract-supply checks, 120 pair-progress checks and 240 derived local
conclusions across two/three lines, both protocols and baseline/pairwise backends.
Twelve client lemmas are solved once and reused 84 times. All four-core mutant
checks pass their expected reachable-failure criteria. The full 78-test suite
and original fresh four-core/two- and three-line regression gates pass.

## Robustness checks for proof evidence and execution

Composition validates the complete expected gate inventory, including exact
backend initialization and induction formulas, every contract and bridge,
macro/local progress premises when applicable, and the symbolic-line checks.
Missing or duplicate gates and client lemmas, unrelated UNSAT queries, altered
artifacts, unknown results and solver-context mismatches block composition.
Accepted backends also require a SAT initialization witness to reject vacuous
safety from an impossible initial state.

Each proof run atomically records a running state before checking. Failed or
interrupted reruns cannot leave an old successful summary exposed as the new
result. The MESI/MOESI runner now rejects extra solver error output rather than
reading only its first line.

The GUI distinguishes failed, cancelled, incomplete and completed runs. A zero
process exit code without the expected proof summaries is incomplete. Unit tests
use their process exit code, since they do not emit proof summaries. Witness and
negative-control summaries have their own supported formats.

Cancellation is remembered between jobs. The Linux runner terminates the process
group and escalates to a forced kill if necessary. Closing an active window waits
for cancellation and records the outcome. Log-file and launch failures also
produce a terminal result. Live rendering keeps the last 10,000 lines; full output
remains in `gui.log`, and saved logs are loaded using a bounded tail.

Regression tests exercise these failures with actual subprocesses, including
termination-resistant children/descendants, invalid output bytes, log creation
failures, omitted induction gates, malformed solver output and CAS success,
failure and equal-payload version cases. See the robustness result record under
`docs/results/` for the fresh run and source hashes.
