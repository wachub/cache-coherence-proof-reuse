# P2 proof engineering audit — effect quotient and split completion/retirement

2027-01-02 IST. Proof-only experiment on the unchanged C34 main baseline
`078a452637c0ce204f2054795424db2f25dc936f`. No production transition was changed.
This is not a claim that P2 is closed.

## Why P2 has taken several iterations

The backend has long had a symbolic multi-TBE implementation
(`parameterized_tbe.py`, `parameterized_tbe_clock.py`). The bottleneck is
not obtaining a finite array of slots, and the fresh conclusive SMT
queries themselves are inexpensive. The problem is the **interface**:
`parameterized_weak_memory.py` attaches buffer publication, result
delivery and reorder restrictions to one per-core `g_busy/g_op/g_target`
triple. The store drain remembers a positional `w_slot`.
`parameterized_instruction.py` couples one pending architectural offer and
one active instruction to that triple. `parameterized_miniisa.py` equates
stage 2 to active read/CAS and uses that command's completion to retire;
`parameterized_rob.py` explicitly treats younger results as candidates and
revalidates at the architectural head. C28 episode budgets use precisely
these old resource states; C29 independently specifies abstract
publication and retirement.

C32 retained the authoritative lane and added read-around; C33 added real
allocating permission acquisition at a quiescent cut; C34 removed global
quiescence during service via leases. Every step preserved a strong
baseline, but the extra requests still do not themselves supply an
authoritative load retirement or an independently prepared store's
publication. Repeatedly wrapping the original lane is not the shortest
path to a general demand implementation. Conversely, replacing it wholesale
would change the existing reference and progress interface needlessly.

**Do not require physically simultaneous architectural commit events.**
Multiple demand transactions can be in flight and complete independently;
atomic architectural retire/publication events may remain serialized and
constrained by TSO/PSO. A proof of independent response consumption, rather
than multiple independent publishing agents, is the important missing
contract.

## Technique 1 — Source-derived exact effect quotient

For a relation T and a footprint F of post-state fields, extract only
mandatory positive conjuncts. At AND use union; at OR use intersection.
Treat quantified formulas, implications and negations as opaque. Every
extracted formula is a consequence of T by elementary Boolean induction.
Reject missing or conflicting assignments and require exact structural
coverage of the catalogue. Group labels with identical mandatory
assignments on F; derive any necessary guards by intersection as well.
A lemma proved under the resulting weaker grouped relation transfers to
every original label in that class. No case is dropped, and equal-looking
labels or similar write sets alone are not sufficient.

For `i_tags_n, w_addr_n, w_data_n, w_len_n, w_skip_n`, actual C34's 127
catalogue labels reduce to exactly three effects:

| Effect | Actual labels |
|---|---:|
| Frame | 116 |
| Remove (publication) | 10 |
| Append (enqueue) | 1 |

For the four common ticket properties (identity, first-at-address,
head-stability and quantitative PSO rank), this reduces 508 per-label
obligations to 12 class obligations. **42.3x fewer obligations in this
specific family**, not a claimed wall-clock speedup of the entire project.
Four remove/append-specific checks also pass. This is a fail-closed
generalization of C32's historical-data assignment grouping. No original
source changed. Future P2 or P3 disjuncts can reuse the same certificate if
their mandatory projections and guard premises match.

## Technique 2 — Stable identity vs transient buffer position

Track the store by its persistent ticket (core, ticket ID), not by a
buffer index or the old single-command slot. If position j survives
publication of index k on the same core, its new position is j-1 if k<j,
otherwise j. An exact inverse map for every live post-buffer index proves
that the removed ticket is absent, using existing strictly increasing
ticket IDs. It carries the original address/data on all unaffected and
shifted positions. Appending cannot change a live ticket. An oldest
same-address ticket remains oldest if another ticket publishes. The
head remains head while it survives. The PSO ticket rank
(K+1)*position + K-skip is preserved by non-publication and strictly
decreases on another publication of that core.

Two expected SAT controls are important. A compacted slot can have a
different ticket after publication; a cached positional association is
wrong. Under PSO, a ticket that was selectable can become temporarily
unselectable when a different non-head store spends the bypass credit,
even though the ticket remains first at its address. Therefore permission
preparation must not cache the publication-eligibility predicate. Resolve
the ticket and test actual current selection at commit. The controls are
local effect-context witnesses, not counterexamples to initialized C34.

## Technique 3 — Versioned receipt and physically witnessed revalidation

The actual C34 allocating read-completion step (with its leased-line
coherence/pool and latest-history bridge premises) yields a valid local
version equal to that line's current version, hence the correct payload.
The existing event carries matching slot, generation, origin and line.
It does **not** currently persist a returned data receipt for retirement.

Proposed interface: store an immutable receipt with generation, dynamic
ROB ID, address, version and value. Bind it to the matching consumer only
on exact completion; discard a squashed/retired ID. At retirement require
matching head identity and recomputed architectural address, no matching
buffered store, and a current physical validation. A coherent local
private tag/mode hit whose actual local version equals the receipt version
implies equality to the latest version (checked separately on leased and
unleased C34 line representations). This is a physical certificate, not an
architectural-memory oracle. Receipt payload integrity, from capture and
immutable version history, is an invariant rather than a runtime oracle
comparison. If validation fails, use ordinary reissue/forwarding.

A prospective unleased ready-head consume macro uses existing mini-ISA
ret/wr, actual ROB advance, optional-credit spend, speculation-used reset,
source CPU actor clock, and frames other old/new state. Fresh checks prove:
all six C26 core invariant components, exact retirement and unchanged
buffer size, nonempty-buffer credit expenditure, and clock invariant.
Separately the architectural projection realizes all six effects/guards
and exact value event of the independent C29 load_memory rule. This is a
**local proposed macro contract**, not an installed transition or a
constructive totality/progress proof for a new architecture. In particular
receipt capture/storage, persistence, fallback selection, C30/C31/C32
wrapping and full integrated progress still need the exact source gates.
The stale-version SAT control demonstrates why mere ID/address matching
cannot justify architectural retirement when the data changed.

## Technique 4 — Individual admitted-request progress without global drain

Do not use the size of an entire ever-growing TBE pool as a progress rank.
Track the particular occupied slot by identity and the line's rank/Need
contract. In the independent actual round-scheduled multi-TBE backend,
check all 27 action labels for mandatory issue on the matching credited
CPU actor and occupied identity preservation (except that slot's exact
completion); verify exact completion release, that fresh credit frames all
line state, cannot steal any already occupied line/core actor, and cannot
overwrite an occupied slot's identity. All 60 checks pass. The local
noninterference is compatible with continued credit on other resources.

The old busy-command rank/Need theorem already allows other requests;
credit does not change those line fields, and cannot steal a busy/credited
actor. Under that pinned line-rank bound and complete actor-round premise,
a credited request needs at most a further matching CPU visit, then the
inherited busy-command budget (one can conservatively use
(8N+15)L(2N+1) modeled backend steps, including partial-round slack).
This is an admitted-request bound on the **independent online backend**
by mathematical composition, not a C34 online-admission theorem.
Uncredited optional offers need a separate bounded admission rule.
The global C34 snapshot/copy/join and its physical tag exclusions cannot
simply be removed: a future line-local ownership handoff must establish
finite reservation and response lifetimes under overlap.

## Next integration (freeze the target)

1. Keep existing C29 TSO/PSO reference and one architectural publication
   arbiter. Avoid introducing a second independent architectural memory.
2. Add persistent data receipts to actual allocating completion, using
   exact consumer/ticket tags. Apply the effect quotient to the actual
   new source cases and prove physical/authority and historical payload
   invariants; avoid proving the architectural core for each backend
   network action.
3. Consume a valid receipt through the checked local retirement shape;
   fallback to the original authoritative path when stale, invalid,
   aliasing, or conflicting. Select stores by live ticket and current
   ordering eligibility, not original index. Ensure old store-credit
   service is not starved.
4. Replace global epoch admission/drain only after proving per-line
   reservation/hand-off plus individual admitted-request progress, with
   explicit bounds for old architectural head and publication. Check
   initialization, full actual-case induction, constructive totality,
   reference refinement, initialized multiple independent demand
   receipts consumed, and source-clock/rank bridge. Do not begin P3
   or add features before closing this target.

## Replay

```sh
python3 tools/p2_completion_contract.py --output-dir /tmp/p2-contract --jobs 6
```

99 fresh expected SMT outcomes, 96 UNSAT and 3 intentional SAT, Z3
4.13.3.0. The proof-only gate binds C34 evidence and sources, checks exact
generated formulas and all causal case groups, and records source/query
hashes. [Manifest](../proofs/evidence/p2-completion-contract/p2-completion-contract-coverage.json).
The gate does not independently kernel-check SMT proof objects; no full
P2 claim, architecture change, physical timing, or novelty claim.

## Follow-up proof-only interfaces

[Local composition](P2_LOCAL_COMPOSITION.md) supplies the next checked receipt-lifetime, disjunctive projection and per-line ownership handoff contracts (91 expected SMT outcomes). Actual consumption/fallback, online admission and integrated bounded progress remain open.
