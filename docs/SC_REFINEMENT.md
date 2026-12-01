# Ordinary-path sequential-memory trace refinement

This extension addresses the non-speculative Read/Store/CAS path first. The
reference machine is a sequential memory plus one outstanding command per core.
Concrete completion events, in their global transition order, form the reference
memory history. Each completion matches its core's outstanding command and its
result agrees with the reference memory at that point.

The checked result consists of a Lean general trace theorem and fresh concrete
SMT simulation obligations. The concrete Python encoding, Z3 validity and the
interpretation of the SMT laws as the Lean `Step` relation remain trusted. There
is no native encoding of the complete MESI/MOESI state machine in Lean and no
kernel replay of Z3 proof objects. This is the same explicit trust boundary used
by the conditional starvation extension, now applied to a safety/refinement
property rather than eventual completion.

## Scope of the concrete execution

`OrdinarySpec` in `tools/sc_refinement.py` is a restricted view of `HandoffSpec`.
It retains every directory/network step, including pairwise acknowledgements,
and every ordinary issue, ask and completion step. It removes the speculative
delta actions. Every retained transition formula and initialization must match
the original backend exactly; historical experiment sources are untouched.

The dormant speculative state is initialized as before. Complete invariant
induction is rechecked using only the retained transitions. The result is for
ordinary instruction streams, not the full system that can stage, confirm,
squash, forward, fast-retire or replay speculative work.

Concrete release configurations are four cores and two/three lines, MESI/MOESI,
and baseline/pairwise acknowledgement handlers. Values and CAS arguments are
arbitrary integers; versions may have equal payloads. The theorem is unbounded
in finite execution length, not parameterized concrete core/line counts. No
fairness premise is needed: even an execution that delays a request forever
must have a legal sequence of the operations that do complete.

## Projection and event interpretation

For each modeled address `l`:

```text
reference.memory[l] = select(payload_l, latest_l)
reference.pending[c] = none                       if busy[c] is false
reference.pending[c] = Read(target[c])             if op[c] = 1
reference.pending[c] = Store(target[c], newval[c]) if op[c] = 2
reference.pending[c] = CAS(target[c], expected[c], newval[c]) if op[c] = 3
```

The invariant and a separate domain check ensure that busy commands have legal
operation codes and in-range targets. Initial reference memory is the projected
initial memory, whose payloads need not be zero; the initial pending commands
are all absent.

Events are interpreted as follows:

- Ordinary issue: a `call` event whose command captures the **next-state**
  arbitrary input arguments. The actor must be idle before issue and busy after
  issue. It cannot replace an older unfinished command.
- Ordinary completion: a `complete` event carrying the **pre-state** outstanding
  command and next-state read/CAS result. The actor must be busy with the matching
  operation and target, and becomes idle.
- Ask and directory/network actions: reference stuttering. Their actual SMT
  formulas must preserve all reference-memory values and pending commands.

Every transition has its own checked law. A read returns the current reference
value and preserves memory. A store changes only its target to the requested
value. CAS returns the current value, compares payload data against `expected`,
and changes only its target, only on success. All other memory locations are
explicitly framed. Non-actor commands are framed, and each outstanding command's
arguments survive all intermediate steps. Calls and completions cannot fabricate
read/CAS observations on unrelated steps.

These obligations are **additional** to initialization and full invariant
induction; next-state invariants are not assumed when proving a step.

## Kernel-checked trace result

`proofs/SequentialConsistency.lean` defines:

- `MemoryOp`: exact sequential Read/Store/CAS semantics over integer memory.
- `Step`: internal stuttering, single-inflight invocation and matching completion.
- `Run`: execution of that reference interface.
- `MemoryHistory`: a single sequence of completed operations with sequential
  memory semantics. Calls and internal steps erase from that sequence.
- `WellBracketed`: calls start only on an idle core and completions match the
  exact outstanding command, including its address and CAS arguments.

`simulation_lifts_finite_run` proves that an invariant-preserving concrete
execution whose steps satisfy the simulation law yields a reference `Run`.
`every_finite_execution_has_sc_history` proves that its completion sequence is
a `MemoryHistory` and its calls/completions are `WellBracketed` starting with no
pending commands. No bound on the list length or extension to an infinite run
is assumed. Per-core single-inflight calls therefore complete in their modeled
call order. This is an operational SC argument for these modeled command streams,
not an ISA/program-counter correspondence proof.

The source has no unfinished proof placeholders or added axioms. The checked
dependencies are Lean's standard `propext` and `Quot.sound`; the general finite-run
simulation-lifting lemma has no axiomatic dependencies.

## Positive and negative controls

Each concrete case has initialized, independently replayed SAT traces for Read,
Store, successful CAS and failed CAS. A mutant that returns current data plus one
has an initialized, replayed wrong-read execution. Tests also ensure the local
simulation gate detects corruption of an unrelated line and replacement of an
already-busy core's command.

For two or more cores/lines, an additional 32-step fixed-path sanity check starts
with both locations zero, executes `data := 42; ready := 1` on core 0, then reads
`ready` and `data` on core 1. The outcome `ready = 1, data = 42` is SAT, and
`ready = 1, data = 0` is UNSAT. These bounded queries check an initialized
cross-line example; the unbounded argument comes from the separate simulation
obligations and Lean theorem, not from this one litmus scenario.

## Reproduction and remaining work

Lean 4.19.0 and the installed Z3 shared library are required. Set `LEAN_BIN`, put
Lean on PATH, or supply `--lean /absolute/path/to/lean`.

```bash
python3 tools/sc_refinement.py --cores 4 --lines 2 3 \
  --variant both --candidate both --output-dir /tmp/sc_ordinary_checks
python3 -m unittest discover -s tests -p test_sc_refinement.py -v
```

The runner emits standalone SMT-LIB queries, results and hashes, source hashes,
Lean dependency output, exact transition inventories and replayed witness paths.
It requires Lean for a passing combined result; unknown/timeouts or source edits
during a run cannot count as success. It uses fresh solver calls without caches.
The compact release index is [results/sc_ordinary_refinement.json](results/sc_ordinary_refinement.json).

The **full combined speculative-system SC theorem remains open**. It needs an
architectural-history interpretation of private staged stores, squash, forwarding,
confirmation, FIFO issue, validated fast read retirement and replay, with a
checked relation to original per-core program order. Ordinary-path gates must
not be transferred to those omitted actions. Arbitrary concrete sizes, native
kernel replay of SMT validity, RTL and physical timing are also outside this
result.
