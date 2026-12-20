# Source-derived quantitative certificates and repair under policy change

**Date:** 2026-12-20 IST  
**Candidate C22:** automatic target-relative credit certificates from symbolic coherence-control transition templates.  
**Baseline source commit:** 5b0d536da3e3dfc7c57129a4ad82de5a608ba7de.  
**Status:** executed research prototype in the existing repository. Symbolic source-level bulk-policy premises checked; single-ack policy repair in the isolated control abstraction only. No main implementation modification.  
**Paper:** [CAV WIP](../../docs/CAV_BOUNDED_PROGRESS_WIP.md); builds on [C21](../target_sliced_progress/RESEARCH_NOTE.md).

## 1. What is automatic (and what is not)

The implementation reads the actual guarded assignments from tools/parameterized_progress.py (all 16 families), not a separately rewritten transition system. The user supplies the existing source vocabulary: pending request, RR distance, queue flag, finite phase labels from stage(), actor Need and service-clock semantics. The extractor does NOT call rank() or use the numeric ordering of labels to choose phase weights. A checker rebuilds the original guarded assignments, including explicit frames, and tests the candidate certificate independently of discovery data. For comparison only, a separate baseline calls the existing goals() with rank().

Concrete candidate discovery uses N=4. An initial symbolic-N SAT edge-enumeration attempt encountered UNKNOWN on deliver_inv, and a quantified-array model sometimes returned symbolic rather than numeric stage values. The implementation now uses bounded candidate discovery and, when get-value is not numeric, verified finite partition queries to locate a pair. Neither a missing edge at N=4 nor a returned model is trusted in the symbolic checker. Every required transition property is checked for unrestricted symbolic N≥1, arbitrary valid core/actor indices and the actual source invariant. UNKNOWN is failure, not proof. This is template-based certificate synthesis, not arbitrary source-code invariant discovery.

## 2. Extracted two-resource budget

For target pending request c, let Q be the queue credit

    Q(s) = if queued(c) then cyclic_distance(rr,c)+1 else 0.

Use abstract stage labels σ; their height h(σ) is unknown initially. Discover distinct edges σ→σ' on still-pending transitions with Q'=Q. Collapse SCCs and compute longest-path height on the condensation DAG. Equal-height SCC cycles are permitted only if the separate actor discharge check succeeds. For the current source, the N=4 discovery found

    7→6, 7→5, 6→5, 5→4, 4→3, 3→2, 2→1, 1→0.

The extracted heights are h(i)=i, H=max h=7. The graph contains a length-7 path and this unit-edge height is minimal for the discovered graph with nonnegative heights and strictly descending inter-SCC edges. We do not rely on the graph being complete for symbolic N.

Fresh checker premises, for each actual still-pending family:

- 0≤Q≤N, 0≤h≤H; source invariant inductive, and unmatched pending departure impossible.
- Q'≤Q; if Q'=Q then h'≤h.
- Define event e_Q=1 iff Q'<Q; e_h=1 iff Q'=Q and h'<h; both zero otherwise. If both events zero, no actor becomes newly needed and a selected needed actor loses Need. Some actor is always needed when pending.

Let x_Q,x_h be the two cumulative event counts, started at zero at an arbitrary observed pending state. Define

    z_Q = Q_initial − x_Q
    z_h = h_initial + H x_Q − x_h.

**Lemma (source-derived local ledger).** z_Q≥Q, z_h≥h at every continuing pending prefix. At the initial state equality holds. Q is nonincreasing and drops by at least one on e_Q. On e_Q the height can rise by at most H, since both heights lie in [0,H]. Otherwise h does not rise and drops by at least one on e_h. By induction each event preserves both inequalities. The solver checks the scalar lifting separately. Notice the event classification is based on the transition's observed effects, not its opcode spelling.

This instantiates C21 with

    b=(Q_initial,h_initial),  A=[[0,0],[H,0]],  z=b+Ax−x.

The event budgets are real source-local nonnegative ghost credit balances; no prefix count or queue budget is assumed without the preceding induction obligations. For a normalized unit charge per event, dual λ=(H+1,1) satisfies λ=g+Aᵀλ with g=(1,1). It reconstructs (H+1)Q+h, exactly the existing hand-written rank when H=7, but as independently validated event ledgers.

## 3. Source clock and sharper quantitative composition

Work at the existing symbolic version-token multiline level, with one directory and N receiver lanes per line, plus N shared CPU actors. There are M=N+L+NL scheduled actors. Every tick marks one previously unseen actor, and the masks reset exactly when all actors have visited. The source clock and joint actor correspondence obligations establish this; constructive guarded assignments and choice totality exclude a finite pending terminal run. These are abstract serialized ticks, not physical cycles; the source still uses bulk acknowledgements and logical lanes.

Let r be the number of unseen actors (1≤r≤M). For a currently needed actor a define its deadline d_a=r+M if it is already seen, or r otherwise; all other deadlines are zero. D=max_a d_a, equivalently D=r+M·1[there exists a seen needed actor]. Coverage guarantees D≥1, and D≤2M−1 since an already seen actor implies r<M.

**Theorem (common-clock amortized refresh).** On a continuing tick without a charged event D'+1≤D. Indeed a successor needed actor was already needed and was not selected, by no-new-Need and selected-discharge. If the clock does not reset, its seen bit is unchanged and r decreases by one. If it resets, every such unselected actor was already seen, r=1 and its old deadline M+1 decreases to M. Taking a successor maximum proves the inequality. On any charged tick, even if useful actors change, D'+1≤D+M: without reset r'=r−1 and the seen-Need indicator can rise by at most one; with reset D'=M and D≥1. Thus although an actor's full service window can be 2M−1, a shared clock limits the extra delay per charged event to M. This improves the direct C21 use of a full-window charge of 2M−1, not the existing rank/round baseline.

Apply C21's potential argument with g=(M,M), λ=M(H+1,1) to obtain

    Φ = D + M[(H+1) z_Q + z_h]
    Φ' ≤ Φ−1  on every grant-free pending tick

and, from the observed initial state,

    B_grant = D_initial + M[(H+1) Q_initial + h_initial].

Since D≥1 while pending, the matching grant is reached by B_grant serialized ticks. For arbitrary N,L and H=7:

    B_grant ≤ (8N+9)M−1.

At a round boundary D_initial=M; at other states the exact seen-Need/remaining clock supplies the sharper state-local bound. This matches the old bound (8N+9)M up to a one-tick endpoint convention; it does not constitute a substantial new worst-case latency improvement. E.g. N=4,L=2,M=14 gives ≤573 ticks vs the documented 574 round-length bound. An already-started target has Q=0, so the state-specific certificate can use its actual current h rather than the worst queued bound, as was also possible in principle with the old rank.

The proof is a mathematical lifting of freshly checked source and scalar premises, not a separately kernel-checked temporal theorem. Local equations are checked with Z3; no independent solver proof-object replay.

## 4. Actual implementation correspondence

Unchanged source modules freshly run: parameterized_line.py (per-line version-token safety), parameterized_refinement.py (actor-labelled bridge to the exact control abstraction), parameterized_multiline.py (projection, global CPU identity, idles, clock, joint actor labels). The bridge's finite RR minimum relies on the established finite-set mathematical argument; no solver proof of a quantified well-ordering is claimed. The shared source has unconstrained moesi Boolean in those obligations, covering both MESI and MOESI modes. The abstraction of request/grant is checked on the source; projected unrelated line effects and CPU identity are handled by the existing checked projection conditions. We do not touch or reverify the larger capacity/ROB/weak-memory frontend.

Fresh proof gates: 26 line, 35 refinement, 204 multiline = 265 obligations. Initial 8-second-timeout run returned UNKNOWN for line/grant_M and refinement/dir_idle. The exact emitted queries were retried after changing only timeout to 60 seconds; both returned UNSAT. A second collection/retry reproduced that resolution. Final expected outcomes: 264 UNSAT and one SAT initialization; no unresolved UNKNOWN. Archived source-gate manifest includes initial/final outcomes, hashes including retries and source SHA-256. No full integrated CI run is claimed.

The separate source_witness.py unrolls 25 actual guarded source transitions with N=2 from initialization, requiring invariants at every state and applying the directory bulk priority. Core 0 reads exclusively, core 1 reads/shared ownership, core 0 invalidates the other sharer and writes. Both moesi=false and true traces returned SAT, with version 1, owner 0 in M mode, other core invalid and neither busy at the end. These are actual symbolic source traces, not scheduled-timing tests or RTL simulations.

## 5. Automatic repair under changed acknowledgement policy

This is the strongest discrimination experiment in this iteration. Replace the abstract bulk_ack transition in memory (not the repository source) with an action consuming a single ready ack bit per directory tick. Retain the actor, all other guarded assignments and invariant. The old two-resource certificate fails: with at least two ready ack bits, single acknowledgement can leave stage and queue credit unchanged while the selected directory remains needed. The checker finds SAT for precisely the changed selected-discharge obligation. The initialized N=3 abstract-control trace exercises this case after two invalidation deliveries. It does NOT demonstrate starvation: the changed policy may simply require a finer certificate.

The repair algorithm tries a small explicit resource-mask vocabulary, checking all 16 changed-control families for each:

1. Invalidation-in-flight mask iv alone.
2. Ready acknowledgement mask ak alone.
3. Union mask iv OR ak.

For each, prove pointwise noncreation at equal Q, and no-new-Need/selected-discharge when Q, h and mask cardinality are all unchanged. The no-loss predicate is checked as absence of a valid index where an old true bit becomes false. Pointwise noncreation and finite index cardinality imply that loss is exactly a strict decrease in token count. No SMT summation over an unbounded array is assumed.

Actual results:

| Candidate | Queries | Result | Diagnostic |
|---|---:|---|---|
| iv | 48 | rejected | single ack leaves required directory active at zero charge |
| ak | 48 | rejected | delivering an invalidation creates ack at equal Q |
| iv OR ak | 48 | accepted | token migrates without creation, then is consumed |
| independent replay of selected mask | 48 | all UNSAT | regenerated obligations |
| same selected mask, original bulk policy | 48 | all UNSAT | reuse across the two control policies |

The repaired certificate adds T=cardinality(iv OR ak)≤N, e_T=1 iff Q,h equal and a token is lost. The new ledger is

    z_T = T_initial + N x_Q − x_T ≥ T.

Proof is pointwise noncreation at equal Q plus cardinality lifting. When Q drops, at most N tokens are created; otherwise there is no gain and e_T removes at least one token. Scalar induction and the dual identity are freshly checked. The enlarged credit matrix has entries A_{h,Q}=H and A_{T,Q}=N, others zero. The normalized dual is (H+N+1,1,1). Using the same clock premises hypothetically for this isolated control variant,

    B_single ≤ D_initial + M[(H+N+1)Q_initial + h_initial + T_initial],
    hence B_single ≤ M(N²+9N+9)−1 for H=7.

This is an automatically repaired parameterized control-level bound using a declared feature template family, not an installed single-ack controller or fresh refinement theorem for the single-ack version-token implementation. The repair rechecks common source premises and the changed rule; unchanged 15 transition families retain the phase-height candidate but are checked for the new mask obligations. A genuinely new variant must establish its own actor-labelled bridge, actual model/scheduler correspondence and costs. The coarse quadratic estimate is not claimed optimal. A future refinement should exploit victim exclusivity and distinguish individual event costs.

## 6. Quantitative evidence and comparison

All results on Python 3.12.16 with Z3 4.13.3.0, same host; transient timings are solver-call elapsed time (not end-to-end or fair performance benchmarks).

| Experiment | Checks | Outcome |
|---|---:|---|
| N=4 phase discovery | 45 | 31 UNSAT, 14 SAT; 8 distinct edges |
| symbolic source control checker | 105 | 104 UNSAT, 1 SAT init |
| comparison: old hand rank-specific checks | 49 | all UNSAT |
| changed bulk_ack proof delta | 6 | 5 UNSAT, expected SAT discharge violation |
| initialized abstract traces | 2 | both SAT |
| certificate-only recheck | 105 | 104 UNSAT, 1 SAT |
| tampered all-zero valid-shape heights | 105 | 8 unexpected SAT violations, rejected; init SAT remains expected |
| unchanged actual source/clock gate | 265 | all expected after two retried UNKNOWN |
| actual 25-step source witnesses | 2 | both SAT |
| policy repair complete run | 353 | 349 UNSAT, 4 SAT (two nonvacuity/known failure in base gate and two failed mask candidates); no UNKNOWN |

The first extractor run's symbolic SAT-discovery UNKNOWN is recorded as an unsuccessful search attempt; it does not establish the graph. All final symbolic checker results are conclusive. Source gates retain both original UNKNOWN and retry statuses. Tampering passes shape/hash checks but fails semantic checks; the checker is not just a signature validator.

Rank-specific auto verification comprises 65 queries (0.772 s) versus 49 for the manual rank (0.725 s); candidate discovery 45 queries (2.421 s), complete checker 105 queries (1.504 s), independent replay 105 (1.598 s). No runtime advantage shown. The comparison demonstrates removal of manual phase ordering/weight selection, reuse of the candidate on a policy change, failure localization, automatic resource-mask repair and separate regeneration. Source-specified features, existing invariant, bridge and Need predicate still require substantial human effort. Do not infer general automation or publication novelty from those numbers.

## 7. Reproduce and inspect

Run from repository root (Python 3 plus libz3.so.4):

    python3 research/source_progress_extraction/extract.py --output-dir /tmp/c22 --timeout-ms 12000
    python3 research/source_progress_extraction/extract.py --certificate /tmp/c22/certificate.json --skip-baseline --skip-mutant --output-dir /tmp/c22-check --timeout-ms 12000
    python3 research/source_progress_extraction/refine_policy.py --certificate /tmp/c22/certificate.json --output-dir /tmp/c22-repair --timeout-ms 12000
    python3 research/source_progress_extraction/source_gates.py --output-dir /tmp/c22-source --timeout-ms 8000 --retry-ms 60000
    python3 research/source_progress_extraction/source_witness.py --output-dir /tmp/c22-witness --timeout-ms 30000

To reproduce certificate tampering, set all phase_height values and maximum_height in the emitted JSON to zero without changing its source hash; checker-only execution must exit nonzero. The optional --check-mask iv+ak parameter in refine_policy.py bypasses mask selection but still generates and checks all required obligations.

The generated folders contain exact SMT-LIB inputs, statuses, and SAT model values where requested. Archived machine-readable [certificate](certificate.json), [extraction results](extraction_results.json), [policy repair results](policy_results.json), [source gates](source_gates.json), [replay/tamper results](recheck_and_tamper.json), [source witnesses](source_witnesses.json) record hashes and outcomes. They are evidence, not independently checkable UNSAT proof objects. The source hash binds the certificate to the actual control file; source gate hashes bind the implementation adapter sources.

## 8. CAV positioning and remaining gates

This is a credible first implementation of automatic reuse for our actual symbolic controller, rather than another isolated toy theorem. The common-clock refresh result and mask-refinement certificate make the prior C21 algebra operational. The decisive experiment is **certificate failure and repair on a real transition schema**, including causal token migration iv→ak, not simply proving the same hand-picked weighted sum again. However, the two-policy experiment remains a single control family with one isolated variation. Phase-graph abstraction, SCC height, potential synthesis, amortized bounds and finite-template refinement are standard techniques, and Coachman's quantitative rely-guarantee is particularly close (see [adversarial prior-art audit](../../docs/COMPOSITIONAL_PROGRESS_NOVELTY_AUDIT.md)). No external tool head-to-head or independent benchmark has been run; the measured comparison is internal to our project. No claim of originality, accepted paper, or guarantee of CAV acceptance.

Next submission-critical steps, in order:
1. Build a second independently sourced shared-resource benchmark (e.g. the reduced Apple reordering-queue path already proposed, independently justify bounded arbitration); show the same extractor with declared adapters and unchanged checker, not another custom rank.
2. Extend policy repair to source-faithful single-ack version-token backend in an isolated adapter, prove real actor/cost correspondence for serialized network messages, and compare fixed/changed policy on matched tick semantics. Current logical lanes/bulk macros are not a real network arbitration model.
3. Compare matched bounds/checking effort against a monolithic rank synthesis or bounded-response monitor and Coachman-style quantitative rely-guarantee; include failures. Measure human annotations, successful transfer, bound precision and checking/runtime separately on multiple protocols. Rank-specific timing above is a preliminary control, not a novelty claim.
4. Reduce manually prescribed Need and phase features by deriving candidate obligations from actual actor enabledness/state predicates; implement proof-impact analysis and a minimal checker independent of synthesis, optionally certify solver outputs. Retain fail-closed behavior.
5. Only then draft paper result claims, report all assumptions, and verify current CFP. Do not add speculative architectural features merely to enlarge the paper's scope.

The existing main protocol, original proof code, and historical results are untouched.
