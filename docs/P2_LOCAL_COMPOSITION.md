# P2 local composition: eliminate global drain and cross-product proofs

**Status (2027-01-02 IST): proof-only, source-bound SMT interfaces.** C34 is
unchanged. This follows the [P2 completion contract](P2_COMPLETION_CONTRACT.md).
It does not establish full P2, change the operational scheduler, add a feature
to the frozen architecture, or start P3.

## Why this matters

The remaining P2 bottleneck is not acquiring permission for several lines:
C34 already demonstrates permission/foreground overlap with a batch boundary.
The missing pieces concern actual use of completed requests, safe movement of
physical ownership between the old foreground and permission engines, and
bounded progress without globally stopping admission. Re-proving all
foreground transition cases in every new context needlessly multiplies the
work. The following interfaces separate the concerns.

## 1. Disjunctive footprint projection

The previous mandatory-atom quotient intersected facts across disjunctions.
That loses the alternatives in the actual ROB work relation: fetch, execute,
idle, retirement/trap and squash. Project **all positive Boolean alternatives**
onto a small tuple of state-update fields instead.

- Opaque non-assignment atom: true (empty conjunction).
- Target post-field equality: singleton assignment.
- AND: Cartesian union of conjunctions, deduplicating at each node.
- OR: union of alternatives.
- Fail closed if any alternative lacks a target field, has conflicting
  assignments, or exceeds the explicit alternative budget. Never inspect an
  implication, negation or quantifier as if it were a positive conjunction.

Structural induction on these cases establishes that the source relation
implies the disjunction of projected effects. The SMT obligations are checked
under these weaker projected effects plus the cited local invariants. Each
one is consequently reusable for every source alternative in the group.
The catalogue equality and completeness of the footprint are checked
against the actual C34 disjunction, not a manually chosen list.

The ROB footprint (length, ID array, next-ID frontier) yields just three
distinct assignments across all 127 labels: frame (127 memberships), fetch
(60), advance (58). A label can inhabit several groups. The source history
footprint (latest version and payload map) yields four: frame (115),
store publication (10), successful CAS (1), and join (1).

### Identity lifetime without a temporal state explosion

For a core c let F be its next-ID frontier. In every ROB effect F' >= F.
For any live post-entry j whose ID is below F, an explicit old preimage
exists: j for frame/fetch/other cores and j+1 for the acting core's retained
suffix on advance. A flush/restart instead creates the fresh ID F. These
three cases are checked under the actual ROB invariant.

Thus, by ordinary induction, an ID below the frontier that is no longer
live cannot ever become live again. No cross-trace quantifier or enumeration
of ROB capacities is needed. Precise scope: mathematical integer identities,
not fixed-width wrapping IDs.

### Historical payload prefix

For every valid address a, latest'(a) >= latest(a), and a historical payload
at 0 <= v <= latest(a) is unchanged. Store/CAS writes only the fresh next
version. Join uses the already established lease/latest bridge. The eight
local SMT checks are for arbitrary a and v. Compose with the frontier lemma
instead of proving all pairs of history and ROB effects.

## 2. Separate transaction lifetime from optional receipt lifetime

A TBE is a scarce progress-critical resource, whereas the completed result
of a speculative read is an optimization. Keeping a TBE until the instruction
retires can let younger results occupy every slot, preventing the head from
making progress. Instead, allow the existing TBE completion to free its slot
and optionally record a disposable receipt.

The candidate wrapper has H >= 0 entries per core; H=0 disables it. Record
the successful, non-stale ROB read's ID, completion epoch, address, version
and value at ID mod H, overwriting without a space-available guard.
The record uses the actual C34 completion event and read-version under its
line/pool/latest premises; the payload is the version-token interpretation,
not a proposed new physical memory-data source.

At an arbitrary valid receipt cell, show:

- actual read capture records its exact historical payload, event and a live
  ID below the frontier;
- other cells frame; H=0 frames everything;
- from the frontier and historical-prefix interfaces a non-overwritten
  record remains historically valid without a product of transition cases.

A tiny SAT control demonstrates that two different IDs collide at H=1;
another confirms that the actual C34 read-completion formula and the receipt
capture premises are jointly satisfiable. These are local satisfiability
checks, not initialized traces.

A receipt is **not** a permission, a TBE, a promise of current data, or an
architectural completion. At consumption check the full current head ID,
recomputed address, actual coherent cache hit/version and store-buffer
alias/ordering guards, using the previous contract. Epoch is recorded for
completion provenance; the monotone full ROB ID, rather than a recycled
slot number, is essential for consumer identity. The fallback is mandatory:
absence/overwrite/staleness must leave the old architectural path available
with a proved bound, independent of H. This fallback and actual consume path
are not implemented by this module.

## 3. Line-local ownership transfer instead of global batch drain

Define an observational view of each coherence line: overlay fields if its
lease is set, source fields otherwise. Define the physical private tag
from the protected overlay or source tag. Current C34 joins all leased
lines after a global quiet test; a proposed pair of microsteps uses the
same physical representation and transfers just one line.

**Take a:** a is unleased; the old source line is quiet (no old active
transaction, eviction or backend wait targeting it). There is no TBE reverse
binding for a. Any source tag for a that becomes protected must have a
nonbusy/nonwaiting private slot. Existing protected slots are retained;
the entering line copies the source fields and initializes its inactive
overlay busy/op entries. The tag-domain and old-tag-protection interfaces
are explicit premises.

**Return a:** a is leased; its overlay directory has no transaction, and
for all valid cores its reverse binding is NONE and its overlay busy/op are
idle. Transfer a's coherence fields and escrowed memory version to the
source/RAM; update matching resident WT shared cache cells and protected
private tags for a. Clear only a's lease; all TBE arrays and other source
fields frame. No global pool-emptiness premise.

Checks establish both directions' neutral physical line (all non-busy/op
fields) and tag views, and private capacity and pool invariants.
For take: snapshot coherence, separation, tag domain, old tag protection,
latest-history bridge and reference frames. For return: old coherence,
remaining separation/leases, RAM payload, shared-cache coherence,
old-tag/source-tag domain, busy/wait slot and active foreground line
frames, old five core components, eviction interface and reference memory.
They use the stated source invariants and local guard; they are not a
complete integrated induction of a new scheduler.

The two small satisfiability controls include a different line with an
active TBE while a is taken/returned. For take, supplying a concrete local
array witness avoids quantified model-finding timeouts. Neither is a
claim of initialized reachability.

### Commuting returns

If distinct a and b are both locally returnable, returning a keeps b's
local-ready guard true. Explicit symbolic composition of the two actual
candidate patch maps is equal in either order on every modified field:
line arrays, lease bits, RAM version/data, private tag slots, shared
cache version/data. All other fields frame by construction. Checked at
arbitrary observation indices, not bounded enumeration. This is an
important partial-order reduction and construction interface; it is
**not** a claim that arbitrary take or protocol transitions commute.

## 4. Use these contracts to finish, rather than expand, P2

1. Implement just the receipt wrapper and checked consumption/fallback on an
   isolated candidate. Retain the authoritative architectural publication
   arbiter; acquiring RFO early is not publication.
2. Replace C34 batch-boundary take/return with the local patches where their
   guards hold; interleave existing source actors and TBE actors. Prove an
   actual full catalogue, initialization, totality and physical resource
   exclusion. Do not assume the outer controller refines the old global
   batch scheduler.
3. Establish **admission fairness by resource-local priority/reservation**:
   older architectural head/publication claims block younger *conflicting*
   new acquisitions, without pausing unrelated lines. Drain only the finite
   older reservations; use the previous admitted-TBE rank to discharge them.
   Distinguish wait-to-admit, admitted service and checked consumption. If
   admission still depends on globally empty pools, the P2 progress claim
   has not been achieved. This arbitration and its bound remain unproved.
4. Compose the old per-head/old per-store ranks with verified new service and
   admission bounds and actual scheduler ticks. Prove the same architectural
   TSO/PSO refinement (including all old reference cases), deadlock freedom
   and end-to-end bounded progress under continuous unrelated arrivals.
   Require an initialized overlapping multi-demand/write witness, stale
   receipt/eviction/saturation controls, and exact source-bound proof gate.
   Then freeze P2. No new cache hierarchy modes, instruction features or P3.

Do not count a mere count of outstanding requests, a local lemma, or a
successful SAT trace as full P2. A local footprint proof establishes
preservation only under the displayed premises; those premises must be
proved at all actual new transitions.

## Evidence and replay

```sh
python3 tools/p2_local_composition.py --output-dir /tmp/p2-local --jobs 6
```

91 checks with expected results (87 UNSAT, 4 SAT controls), Z3 4.13.3.0:
identity 9, history 8, receipt 6, return 24, take 10, commute 30 UNSAT.
The file is a proof-only executable prototype, not an installed controller.
The [coverage manifest](../proofs/evidence/p2-local-composition/p2-local-composition-coverage.json)
binds the earlier P2 completion contract, all recorded C34 source hashes,
the generated query index and exact solver. The gate regenerates and
matches every query and its outcome; CI replays them. An earlier local SAT
search for an active-other-line take returned unknown; the explicit local
array witness resolves the satisfiability check, not an unproved safety
obligation. The final replay has no unknowns. No kernel proof-object
certificate, full P2 verification, RTL timing or measured end-to-end
speedup is claimed.

## Integrated successor (C35)

[Online allocating requests](ONLINE_ALLOCATING_REQUESTS.md) implements the local handoff and receipt/fallback contracts in an actual four-stage controller. Its bounded admission-charge policy and source-bound progress composition provide scoped P2 closure, not arbitrary independent publishing agents or P3.
