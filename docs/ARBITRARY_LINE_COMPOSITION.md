# Arbitrary finite line composition at the client interface

The GUI accepts any positive concrete line count, or a comma/space-separated
list such as `2, 4, 8`. Each count requests separate concrete verification;
solver time and memory limit practical runs. Duplicate counts are removed.

The **line-rule** workflow proves abstract client safety using symbolic line
indices, with no chosen line count or protocol. Normal composition also runs
these obligations before checking the chosen concrete backend. This generalizes
client-interface composition; the concrete MESI/MOESI implementation remains
checked per selected configuration.

## Statement and assumptions

Fix the core count C used to generate the client interface. For every finite
N >= 1, represent line fields by arrays indexed by integer line number.
`payload` is an array of arrays: line -> version -> integer value. Let K(l)
be the existing client's permission/value invariant on line l. Define:

```text
K_N(s) = for every l with 0 <= l < N: K(s,l)
```

The abstract system contains Read, Store and CAS completions on a chosen
active line with the existing client operation's permission/data semantics.
It also permits environment steps that change permissions/cached versions on
the active line while guaranteeing K(active) afterwards. Environment steps
frame memory data and all other lines and may supply new expected/desired
operation arguments. This is an assumed contract, not a cache implementation.

Initialization gives no core readable or writable permission on any line.
Environment permission grants let initialized executions perform operations,
so this is not a completion-only system stuck at initialization.

The safety statement is: every finite execution of these abstract steps from
initialization preserves K_N, and every completion satisfies the existing
Read/Store/CAS postcondition. C is fixed and each actor is checked separately;
there is no inference over arbitrary core counts.

## Symbolic proof

`tools/line_composition.py` declares N, active and observer as unconstrained
integers with `N > 0`, `0 <= active < N`, `0 <= observer < N`. It does not
bound N or enumerate line indices. For every actor and operation, Z3 checks:

```text
K(active) & K(observer) & Step(active) => K_next(observer)
Step(active) => ExistingClientOperation(active)
K(active) & K(observer) & Step(active) => ClientPostcondition(active)
active != observer & Step(active) => all observer line fields unchanged
```

Initialization, environment preservation and environment framing are checked
at the same arbitrary observer. Completion preservation does not assume the
next-state invariant. Operation correspondence does not assume K. The result
checks cover payload values as well as permissions; CAS compares data values.

Array store/select semantics cover observer equal to active and observer
different from active. Since observer and N are arbitrary, generalization over
observer gives K_N after any step from K_N. Initialization supplies the base
case. Ordinary mathematical induction on execution length gives the stated
safety result for every finite N. The local induction premises are solver
checked; the lifting argument is documented mathematics, not a separate
proof-assistant or temporal model-checker certificate.

For four fixed cores there are **51 UNSAT obligations**, regardless of N.
Three SAT witnesses start from initialization, perform a contract-conforming
permission grant, and execute Read/Store/CAS. A deliberately unframed store
that overwrites other lines' version metadata yields a SAT invariant violation.
Tests also use observer index 1,000,000 to detect accidental small-index bounds;
these witnesses are sanity checks, not the basis of the parameterized result.

## Concrete cache connection and limits

The handoff runner still checks concrete projections, bridges, initialization,
full induction and contracts for each selected MESI/MOESI configuration.
An all-N implementation theorem would also have to prove that every concrete
backend/frontend transition implements the abstract environment/completion
contract, including shared CPU state and speculative queues. This correspondence
is currently checked only for selected concrete line counts.

Global deadlock freedom, eventual completion and full SC trace refinement do
not follow from this safety result. The abstract environment can choose never
to grant permission and has no progress promise. Two private speculative store
slots and one speculative read per core remain fixed in the concrete model.

## Reproduce and use the GUI

```bash
# General interface proof: no concrete line count is instantiated.
python3 tools/line_composition.py --cores 4 --timeout-ms 30000 \
  --output-dir /tmp/any_line_proof

# Concrete four-line example with fresh backend checks.
python3 tools/verify_handoff.py --cores 3 --lines 4 --variant both \
  --candidate batch_ack --no-cache --timeout-ms 30000 \
  --output-dir /tmp/cache_composition_four_lines

python3 tools/verification_gui.py
```

Select **line-rule** or the **Any-line client proof** preset for the general
interface result. Use **compose** for a handler change at chosen concrete
counts. The evidence tab and exported reports distinguish both scopes.
