# Parameterized linear bounded waiting

## Status

The symbolic-size version-token controller and its actor-labelled simulation
to the progress abstraction have passed Z3 4.13.3.0 checks with **N an
unconstrained positive integer**, and MESI/MOESI selected by a symbolic Boolean.
No finite cutoff or enumeration of core counts is used in these checks.

| Layer | UNSAT | Expected SAT |
|---|---:|---:|
| Symbolic progress control and rank | 195 | 1 |
| Concrete-style guard/ownership implications | 13 | 0 |
| Version-token controller initialization and induction | 26 | 0 |
| Actor-labelled simulation, initialization, rank and need agreement | 35 | 0 |
| Total | 269 | 1 |

All these queries were executed locally; the seven previously checked generic
round induction lemmas are separate. A result of UNKNOWN is never accepted.

The theorem concerns the **symbolic-size translation of the source controller**.
The translation-to-original-generator correspondence is a source-schema
argument below, not a machine-checked compiler/refinement certificate for the
entire original multi-line Python implementation. Full payload and speculative
memory-ordering refinement remain outside this result.

## The theorem

For every positive N and L, in the parameterized version-token controller
with N cores, any fixed line, and the bounded-round arbitration architecture,
an issued command that remains busy must complete within 8N+13 round lengths.
A pending coherence request receives its grant within 8N+9 round lengths.
The result applies to all legal actor orders in a round and arbitrary competing
requests. It is not a hardware-cycle latency theorem.

The bounded-round assumption is the same as in the earlier scheduler:
each directory, logical receiver lane and CPU has one tick per round, and
bulk acceptance of ready invalidation acknowledgements consumes one directory
tick. A CPU can have only one architectural command in flight globally.
The theorem does not cover waiting before architectural issue.

## Layer 1: quantified control transition system

[tools/parameterized_progress.py](../tools/parameterized_progress.py)
uses integer N, arbitrary core indices c,u,j, and Boolean arrays indexed by
integers. Quantifiers are restricted to 0 <= i < N. The state consists of
busy and queue sets, invalidation and ack sets, an optional unique recall
and owner response, transaction owner, phase and RR pointer.

Each rule is a family indexed by an arbitrary acting core, not by a fixed
enumeration of cores. The directory may start any minimum-distance queued
request, producing arbitrary disjoint victim and owner-recall sets. This
overapproximates the concrete invalidation choices. The CPU must complete a
held grant; otherwise a busy CPU without a pending request asks or completes.
The abstract system allows either outcome without requiring payload values.

The solver checks initialization and inductiveness, pending persistence and
protected departure, bounded rank and nonincrease, nonempty need, no new need
at constant rank, discharge of the selected actor's need at constant rank,
and the busy/ask/completion obligations.

Use the previous phase rank P in 0..7 and cyclic distance d in 0..N-1.
For a queued target c, rho=8(d+1)+P; otherwise rho=P. For any pending c,

    0 <= rho <= 8N+7.

A complete grant-free round without a rank decrease would have constant rho.
After an actor ticks, its need is false and stays false. At the end of a
complete round every actor has ticked, hence no actor is needed, contradicting
the nonempty-need property. Thus each complete grant-free round decreases
rho by at least one. A nonnegative rank bounded by 8N+7 admits at most that
many full grant-free rounds. Including the first partial round gives 8N+9
round lengths to the grant, and the frontend ask and post-grant CPU tick
allowances give 8N+13 to architectural completion.

## Layer 2: version-token controller induction

[tools/parameterized_line.py](../tools/parameterized_line.py) retains the
actual MESI/MOESI modes, owner, sharers, wait bits, request queues, message
bits, transaction kind and phase, version tokens, round-robin pointer, and
held acknowledgement. It retains a per-line projection of architectural
busy and operation kind. It removes payload values; a CAS can succeed or
fail nondeterministically. Successful writes increment the version token
exactly as in the original backend.

The original line invariant clauses needed for progress are transcribed
into quantified formulas in [tools/parameterized_bridge.py](../tools/parameterized_bridge.py)
and extended with ownership and version-token consistency in the line model.
The line model freshly proves their initial establishment and preservation
for every transition schema. Both protocol variants are checked in the
same queries: moesi is a free Boolean, not a selected constant.

The separate guard implication checks establish the required owner
message uniqueness, pending representation, network opcode enabledness,
no outstanding messages implies no wait, the MOESI read grant's forwarded
version condition, CPU ask/completion coverage, and grant/op compatibility.

## Layer 3: actor-labelled simulation

[tools/parameterized_refinement.py](../tools/parameterized_refinement.py)
maps a line state to the rank model:

- q[i] = rqR[i] or rqW[i]
- iv[i], ak[i], busy[i] are the projected flags
- rec/wb are owner if the corresponding message set is nonempty, else -1
- ph distinguishes idle, revocation, grant in flight, held grant, ready gack
- tx and RR pointer are preserved.

The map masks all array indices outside the valid core domain. SMT checks
initialization, abstract invariant, exact pending, stage, rank and each
actor-need equivalence, and the projected transition for every scheduled
action class, including all actor idle cases and unrelated line activity.

One elementary mathematical lemma is supplied to the directory-idle
simulation: a nonempty finite set of queued cores has a minimum cyclic
distance. Since cyclic distances lie in 0..N-1 and are distinct for distinct
cores, the selected minimum is unique. This is a finite minimum argument,
not an unproved hardware fairness assumption.

## Source-schema correspondence and multi-line lifting

The source translation was manually audited against these files:

- experiments/12_mesi_moesi/extended_protocol.py
- experiments/12_mesi_moesi/extended_system.py
- experiments/09_combined_speculative_reads_writes/sc_msi_4core_verifier.py
- experiments/09_combined_speculative_reads_writes/combined_speculative_model.py
- experiments/10_fair_progress/fair_progress_model.py
- experiments/14_handoff_contracts/handoff_model.py
- tools/local_bounded_arbitration.py
- tools/linear_bounded_arbitration.py

The pointwise correspondence argument is independent of N. Each source
loop over range(N) becomes an array quantified over 0..N-1, and an update
to core u becomes a store at u with every other valid index framed.
Bulk and broadcast patches become pointwise lambda expressions. Outside
the valid index range values are immaterial and can be extended to satisfy
the symbolic successor; all observable predicates restrict indices to the
valid domain.

| Original transition family | Symbolic line case |
|---|---|
| Raw protocol issue/write | Filtered out by System.steps, not scheduled |
| dir:start_rqR/W | start_rqR/W, quantified RR minimum and victim mask |
| dir:grant_E/S/M | grant_E/S/M, same guard and version-token patch |
| net:deliver_inv | invalidate |
| net:deliver_recall* | recall_dirty_read/E_read/M_read_MESI/write |
| dir:accept_wb* | accept_wb_E/O/drop |
| dir:accept_ack* | single/pair base rules replaced by bulk in linear scheduler |
| bulk_ack | bulk_ack, pointwise clearing ready ack/wait/share bits |
| net:deliver_grS/M | deliver_grS/M, sets held recipient |
| dir:accept_gack | accept_gack, blocked until hold clears |
| core:issue*, issue_confirmed_store, spec_replay | issue with projected op |
| core:ask_read/write | ask_rqR/W |
| core:complete_read/store/cas | complete_read/write/cas_fail; erase data |
| Other speculative actions | stutter on projected fields |
| Idle actor / unrelated-line activity | actor-preserving idle / other_line |

For RR selection, the source enumerates the current pointer and rejects
any queued core before the candidate. The pointwise minimum-distance
predicate is equivalent because the distance orders those same cyclic
positions. For bulk acceptance, the source's constructed disjoint
single-ack updates clear precisely the same three bits for each ready
recipient. The ready-ack priority is included in the simulation checks.

For a fixed line l, project CPU busy to global busy AND target=l and
project op to the global operation if that projected busy is true, else
zero. Source issues require global not-busy; the projected line allows
any such issue. Source completion clears busy on the targeted line only.
Speculative staging/forwarding/confirmation/squash/fast retirement frame
the retained line fields; confirmed-store issue and replay are projected
issues. The target cannot change while a global command is busy: the
only source target-changing actions are issue/replay, which require
not-busy. This also identifies the completion as that of the original
command rather than a later one.

Every directory and network action touches only its own line. In a trace
of an L-line system, unrelated directory/lane ticks therefore stutter on
the fixed line. A CPU tick for unrelated work projects to the appropriate
CPU idle case (not an unrelated-line actor); if the CPU is busy targeting
this line, it cannot issue elsewhere, and priority of the managed ask or
completion excludes a skip. A hold on a different line belongs to a
different busy target, so it cannot obstruct a busy command on the
projected line. The invariant induction is per line; the same argument
applies to each line independently, with the shared CPU tick preserved.

Source managed steps are explicit guarded assignments and full frames.
In particular, the mutable ghost payload store removed the former data
representability guard from store/CAS completion. Thus an enabled
managed transition has a successor; its payload choice is erased by the
projection. If no managed guard is enabled, an idle step is available.
Optional input/speculative choices are not required for progress.
This establishes why the source schema matches the model and why its
extra data and speculative guards cannot block required local service.

The preceding correspondence is a hand-written proof over the current
transition schemas. It has not been mechanically checked against the
Python generator at symbolic N and L. The previous eight concrete
CI cases remain an independent check on the original generated model.

## Reproduction

From the repository root, with libz3.so.4 available:

    python3 tools/parameterized_progress.py --output-dir /tmp/param/progress
    python3 tools/parameterized_bridge.py --output-dir /tmp/param/bridge
    python3 tools/parameterized_line.py --output-dir /tmp/param/line
    python3 tools/parameterized_refinement.py --output-dir /tmp/param/refinement

Each runner emits its exact SMT-LIB queries, solver output, and a JSON
summary. The symbolic checks do not replace the existing finite concrete
suite or establish full payload/SC/speculative correctness at arbitrary
size. No new RTL or physical network/timing claim is made.
