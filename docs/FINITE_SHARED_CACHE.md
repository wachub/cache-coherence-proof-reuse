# C30 — Finite shared cache hierarchy via tick-preserving refinement (2027-01-01 IST)

**Scope:** separate concrete extension of the frozen C26–C29 mini-ISA. No existing controller, proof generator or recorded evidence changed. The new extension is defined in [finite_shared_cache.py](../tools/finite_shared_cache.py), with one generic finite cache-level macro at arbitrary depth. It realizes the **all-write-through shared-level configuration** of the previous model; the private L1 can still use either WB or WT, and MESI/MOESI and TSO/PSO remain selectable. The old resident hierarchy and its shared WB modes remain untouched.

## Architecture and actual state

Fix original admissible N,L,D,Q,R,C,P,G positive, K nonnegative and valid trap vectors. Each shared level h in 0..D-1 has arbitrary independent positive capacity sc_capacity[h]. D is symbolic. Slot(a,h)=a mod sc_capacity[h]. Each physical slot has a valid bit, tag, version and payload. Main memory has one version map and one data map. A valid slot is a clean copy of the respective RAM version/payload, and its tag maps to that very slot. Outside the finite slot domain nothing may be read or allocated. The full per-line directory is independent of shared residency; dirty private L1 authority is unchanged. There is no inclusion requirement and no shared dirty victim.

The old g_mem and hv are **not declared as physical state** in the concrete transition system. The old resident chain is reconstructed as a projection from sc_ram_v, with a canonical zero for out-of-domain hierarchy levels. Temporary raw version/grant arrays and two existing eviction-prelude arrays are combinational witnesses only. The existing version-token payload-history map remains the original proof abstraction of coherent payloads; a new physical shared hit or RAM miss does not look up data in it.

- On an ownerless directory grant (E/S/M), look up the line from the nearest valid matching shared level or RAM if none hits. Both existing private-eviction preludes are inactive because the grant's directory transaction is active. Return actual selected version and payload, and fill only levels missed above the hit. A direct-mapped conflicting victim is discarded. The actual grant token g_grv_n consumes the selected lookup version; sc_reply_d is the physical backing reply payload, checked against the inherited token interpretation. Grants with a private owner retain the existing authority/recall path.
- On an actual backing-version change (private eviction, writeback acceptance, or private WT publication), the existing coherent interface supplies the authoritative new version and payload. Update all matching resident slots and RAM atomically; do not allocate on write. A private WB store may change coherent latest yet leave backing RAM unchanged.
- All other actors leave the finite hierarchy unchanged. Original shared-level link actors remain present for the exact old clock, but all-WT links are idle.
- One complete finite-cache traversal/fill or write-through propagation is one abstract macro *inside* the inherited actor tick. No new wait, resource or scheduler actor; this is not a physical latency or port-contention model.

The implementation selects first hit using a finite prefix (D denotes RAM). The symbolic checks prove base, extension and finish of the constructive minimum scan for all positive depths. The actual macro defines every new next field in an acyclic order from this witness, the old successor's raw backing map, and the inherited coherent write payload. All-WT static context, finite positive capacities, and the original scheduler are the only additional configuration choices. No arbitrary shared-level access timing or lower-level service assumption is introduced.

## Projection and proof assembly

Let S be the unchanged frozen C26–C29 system with all shared WT links. Project the extension to S by retaining all other state, mode choices, actor labels and architecture-visible observations, interpreting g_mem as sc_ram_v and hv[line][h] as sc_ram_v[line] for 0<=h<=D (zero elsewhere). The original source is imported directly; all 87 cases are generated from its exact source catalogue. Three grant cases redirect the real grant version to the selected physical reply; the original proposed grant map is a temporary raw comparison. The extension forms its physical RAM version map by updating only the affected line of the old successor's raw map. No extra transition disjunct or stuttering tick.

For the original source, symbolic checks establish for **each of 87 cases**:
1. Valid affected line and full other-line backing version frame (including indices outside the modeled line domain).
2. Pointwise preservation of the canonical resident all-WT chain, over arbitrary integer line and level indices.
3. Changed backing version equals the new latest version; C26's post payload invariant then entails the coherent interface data equals the historical payload of that version.
4. Unchanged backing version has unchanged payload interpretation, even if a newer version is published.
For the three ownerless grant cases, check the exact proposed source grant token is the backing version and backing RAM is unmodified. No reference guard is assumed. Component queries establish valid-slot invariant induction, no simultaneous read/write, exact read reply, fill, clean eviction, no write allocation, exact RAM write and idle framing; bridge queries establish whole-map equality of raw and actual RAM by extensionality, whole-map grant equality by exact physical reply, and payload identity.

**Forward simulation:** an actual step first satisfies the original case with raw RAM/grant outputs and projected input. Source frame plus the finite macro implies raw RAM equals actual successor RAM. For an ownerless grant the lookup contract and source grant check imply raw grant equals actual grant; otherwise the assignment is identity. Congruence substitutes equal outputs in the original formula. Every actual generated case has an explicit SMT projection check (83 direct, four via exact AST equality substitution; the 4 initial UNKNOWN cases are not dropped). Component induction and old post-C26 invariant imply physical slot and RAM-payload invariants after the step. Initialization is the exact projected C26 initialization plus all slots invalid and RAM zero. Induction gives all initialized traces with exactly one corresponding old tick per concrete tick, identical actor labels, architectural events, store tickets and deadlines.

**Constructive lifting:** from a reachable concrete state, project to the C26 invariant. C27 gives an old successor for every valid unseen actor, with same old actor label. Canonical hierarchy is preserved by the per-case source checks. If a backing read is needed, select the least hit in the finite prefix or RAM; otherwise choose D. The source grant check ensures backing read and version change are disjoint. Choose physical reply from the selected slot or RAM, compute the explicit finite slot/RAM next terms, and choose the raw RAM/grant maps from the old successor. The frame and grant bridges imply that physical next maps equal old projected maps; no old guard or output is lost. This is a concrete extension of every old legal step, not a fairness assumption or forward-only simulation. All new assignments are total under positive capacities. C27 totality thus transfers, including idle ticks; it is not a physical resource deadlock theorem.

**C26–C29 transfer:** C26 invariants hold on the projection plus new finite-cache invariants; C27 constructive deadlock freedom holds by lifting; C28 head and store-ticket bounds unchanged because each new tick maps to exactly one old tick and no endpoint is erased/relabeled; C29 trace inclusion follows transitively on the same mini-ISA with the original event mapping and speculation erasure. No new assumptions about accepted request lateness, scheduling, or retirement beyond the frozen model. This is a source-linked SMT certificate and explicit mathematical lifting, not independent kernel proof.

The existing bounds are in abstract actor ticks:
```
T = N + L + N*L + L*D
backend busy command: T*(8N+13)
architectural head retire or trap: T*((Q+3)*(8N+13)+17Q+75)
accepted live buffered store ticket: T*Q*(K+1)*(24N+110)
```
Read and fill depth is abstracted inside a tick, so these are not physical latency bounds and do not imply performance improvement.

## Evidence and replay

Z3 4.13.3.0: 479 symbolic/bridge/component/control queries, 475 UNSAT and 4 intended SAT witnesses (initialized component state, initialized actual state, stale-write and lost-fill mutants). 87 actual source cases, no unresolved. Component initialized exact macro path exercises cold RAM reads, L2 hits, L3 hits, conflicting fills, nonzero write-through updates, write-no-allocate, and RAM refill.

A separate initialized legal execution of the actual integrated model (one core, five lines, two shared levels capacities 2 and 4, private L1 capacity 1, ROB 1, 8 instructions) reads addresses 0,1,0,2,0,4,0 and halts in 862 modeled ticks. Actual directory grants select RAM,RAM,L2,RAM,L3,RAM,RAM respectively. The final line-0 RAM read demonstrates a capacity-induced lower-level eviction. The address 0 element is initialized to zero; nonzero shared writes are separately checked in the exact component trace. The finite evaluator only chooses a witness, not proves it; 919 conclusive full-SMT witness queries, including initialization, selected disjuncts, arbitrary-index array extensionality and exact conjunction-decomposition for directory starts, independently establish every chosen step. This is an initialized execution witness, not a coverage or parameterization argument. Trace continuity follows from feeding each checked concrete physical/source poststate to the next actual tick.

Combined 1,398 fresh obligations, 1,394 UNSAT and 4 expected SAT; no unresolved. The gate pins the exact old C26–C29 coverage files and all frozen source/proof hashes, and validates exact regenerated SMT formula bytes, expected results, coverage and actual trace records. Raw SMT files are regenerated rather than committed. Earlier attempts are recorded separately, including UNKNOWN and an underconstrained conflict query corrected by the exact slot equality implied by the invariant.

```sh
python3 tools/finite_shared_cache_gate.py --work-dir /tmp/c30 --jobs 6
python3 tools/finite_shared_cache_gate.py --work-dir /tmp/c30 --check-existing
```
Use the same exact Z3 shared-library setup as C26–C29. Evidence under [proofs/evidence/finite-shared-cache](../proofs/evidence/finite-shared-cache). The 4 earlier certificates were not freshly rerun and are bound, not replaced.

## Explicit limitations

This is the simplest finite-capacity *shared* hierarchy, with direct-mapped non-inclusive, non-exclusive clean write-through shared levels and always-resident directory metadata. It does not extend shared-level write-back to finite capacity, prove inclusive invalidations, set associativity, separate miss latency, port sharing, credits/backpressure, multiple backend transactions per core, commercial ISA/RTL, security, or physical time. Coherent publication remains distinct from actual DRAM update under private L1 WB. P2/P3 remain open. Do not silently promote this extension into the frozen baseline or claim verification of a new timing architecture.
