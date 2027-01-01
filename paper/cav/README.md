# CAV working paper

## Read the paper

**[View the latest successful PDF](https://github.com/wachub/cache-coherence-proof-reuse/blob/preview/cav/CAV-Paper.pdf)** · [Build status and artifacts](https://github.com/wachub/cache-coherence-proof-reuse/actions/workflows/cav-paper.yml) · [Evidence and source revision](https://github.com/wachub/cache-coherence-proof-reuse/tree/preview/cav)

The dedicated `preview/cav` branch contains only the rendered PDF, compact evidence JSON and a generated index. Its history preserves earlier successful PDFs. It is public like the source repository. A failed or superseded build does not overwrite the last successful preview. No Pages site, release, or source-branch commit is created by the build.

**Public development manuscript, not a submission.** This directory adapts the supplied modified LNCS template (class v2.25, 2026-09-03) into a substantive protocol and verification paper. It retains the provided class, bibliography style and font choices, with six active section files. The manuscript describes the integrated architecture and independent extension targets, includes two architecture/protocol diagrams, integrated invariant induction, constructive actor-totality and end-to-end architectural response theorems, proof coverage and the recorded restricted design-gate experiment. Its title and ACoherence working name are editorial suggestions, not an official project rename. The author placeholders remain anonymous, but the public artifact URL identifies the repository: remove identifying links and review applicable conference anonymity requirements before submission. No license has been added; public availability is not an assertion of open-source licensing rights. See [PROVENANCE.md](PROVENANCE.md) for claim-to-source mapping and evidence scope. Add actual authors only after agreement. The inactive sample in Sections/Spare and the original uploaded archive are separate from the paper.

## Edit and build

Edit `main.tex`, the active section files, figures or bibliography on a short-lived branch from `main`, then open a pull request (or edit `main` for a small approved change). The consolidated **CAV Paper** workflow runs the evidence validation gate and compiles LaTeX exactly once. It publishes the preview only after a successful build on `main`. Pull requests receive build artifacts but never write permission. Each run has a compact `cav-paper` artifact (PDF and provenance); fresh and failed replays retain raw results for 30 days, and LaTeX failure logs for 14 days (repository retention limits apply). Superseded runs are cancelled.

With a full TeX Live distribution (including `newtx`), Python 3, and Linux `libz3.so.4` for verification:

```sh
cd paper/cav
make pdf       # fast LaTeX-only build; no solver calls
make verify    # fresh five-layer replay and PDF, retaining each local raw run
make full      # full 17-module replay, separate from PDF generation
```

A LaTeX-only build includes an existing generated table if present, labelled with its original proof revision. Use `make verify` whenever you need current solver evidence. Generated files are ignored by Git.

## Evidence replay and reuse

- Ordinary prose edits reuse an exact-key successful replay if available; first builds, cache evictions and changes to proof sources, replay logic, solver binary or Python version trigger fresh checks. No partial-key fallbacks. The key includes all `tools/parameterized_*.py` files, the runner/collector/cache scripts, workflow, solver binary digest/version, Python version, architecture and timeout.
- Cached raw queries/responses and metadata are validated again, including the complete recorded file inventory and hashes. Corrupt caches fail closed. The PDF distinguishes fresh checks from validated cached outcomes; JSON records both original proof commit and current render commit, original run, solver and fingerprint. The cache is a build optimization, not proof transfer to changed models.
- To force the core replay, include `[replay]` in the head commit message; to force the full 17-module replay use `[full-replay]`. The full mode runs the five core layers once and the remaining 12 independently in the same build. The Actions **Run workflow** menu also offers `cached`, `fresh`, and `full` choices. A marker must accompany a commit changing an eligible paper/proof file because empty commits do not match the push path filter. For an on-demand replay without editing the paper, change [replay-request.txt](replay-request.txt) and commit using the chosen marker. For example, from the repository root:

```sh
date -u +%FT%TZ > paper/cav/replay-request.txt
git add paper/cav/replay-request.txt
git commit -m "Request full paper replay [full-replay]"
git push
```

The normal push path is sufficient for changed proof sources.

The five-layer gate does not replace the complete architecture regression, generic theorem checks, mutation experiments or artifact evaluation. Do not describe check counts as counts of theorems. See [PROVENANCE.md](PROVENANCE.md) and `docs/CAV_BOUNDED_PROGRESS_WIP.md` for scope.

## Complete architectural replay

Run `bash paper/cav/scripts/run_full_replay.sh` at the repository root for the complete 17-module sweep. The historical manuscript baseline records 3,202 final expected answers, 27 separately derived conclusions and one initial UNKNOWN that passed upon retry at a larger timeout. See the [compact provenance manifest](evidence/full-replay-2026-12-27.json). The external design experiment is recorded separately, not newly replayed. On code changes these historical numbers are not silently refreshed; update the manuscript only after reviewing new full results.

## Frozen integrated architecture (2026-12-31)

The revised manuscript states two bounded-progress endpoints for the
unchanged parameterized mini-ISA/ROB/L1 architecture: current
architectural-head retirement or synchronous trap, and publication of the
same live accepted store ticket and payload (including on halted cores).
The three recorded source-bound SMT gates close integrated invariant
induction, constructive scheduled totality and the concrete progress
premises plus ghost/arithmetic induction. Temporal composition is explicit
mathematics, not an independent concrete kernel replay. The frozen
proof files and exact reproducibility commands are pinned in
[PROVENANCE.md](PROVENANCE.md#frozen-integrated-proof-revision-2026-12-31).
The PDF workflow validates the original five-layer evidence and runs the
recorded frozen-evidence source-binding gate. A successful PDF build is not
a fresh replay of C26–C28; use the dedicated **Frozen integrated proof**
workflow for fresh C27 or full C26–C28 replay.

## Branches and rollback

- `main` is the canonical source for the controller, proofs, evidence, and this manuscript.
- `preview/cav` is generated output only; never edit the LaTeX source there.
- Start temporary `paper/<topic>` branches from `main` for manuscript changes.
  Pull requests produce unpublished PDF artifacts; only main publishes the stable link.
- Historical paper, proof and backup commits are preserved by immutable archive
  and milestone tags, detailed in [the repository workflow](../../docs/REPOSITORY_WORKFLOW.md).
- A public working draft is not an anonymized submission. Review the venue's
  submission policy and export the correct source revision separately.

To recover a prior source revision without rewriting history:

```sh
git fetch origin --tags
git switch -c recovery/pre-cav archive/pre-cav-automation-2026-12-27
```

To undo a merged automation change, prefer `git revert <commit>` on a new
branch and review it normally. Do not force-push main or retarget milestones.

## Initial replay check (2026-12-27)

The five unmodified proof programs from baseline `f1f324d47c56a7033fe4af4b0539eb23ff3805f1` were replayed locally with Z3 4.13.3.0 and the same 30 s/query timeout. The collector accepted 472 expected UNSAT obligations and two expected SAT initialization witnesses (474 checks). Negative-control tests rejected an injected UNKNOWN and a missing solver stdout. This is a local reproducibility check, not a new theorem or benchmark improvement.
