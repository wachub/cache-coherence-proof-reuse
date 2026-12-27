# CAV working paper

**Public development scaffold, not a submission.** This directory adapts the supplied modified LNCS template (class v2.25, 2026-09-03), retaining its class, bibliography style, font choices and three section directories. The sample author names, example affiliations, ORCID placeholders and sample bibliography are not in the active paper. `Sections/Spare/s.tex` is inactive sample syntax; the sample figure and instructional PDFs are retained in the original uploaded archive rather than duplicated here. Add your own authors only after agreement. When adding the first real reference, uncomment the two BibTeX lines in main.tex and add an entry to references.bib. The repository is public: do not commit confidential work or material intended for double-blind review; a private/anonymous artifact is a separate step.

## Build

With a full TeX Live distribution (including `newtx`):

```sh
cd paper/cav
latexmk -pdf -file-line-error -halt-on-error -interaction=nonstopmode main.tex
```

GitHub Actions **CAV Paper PDF** compiles the scaffold and uploads `cav-paper-pdf` on paper-source changes. **CAV SMT Evidence** runs the five existing documented SMT layers on paper/automation or relevant verification-source changes, validates each recorded outcome and produces a second PDF with the generated results table. Both use read-only permissions; no automatic commits, releases, deployments or Pages. Artifacts expire after 14 days (subject to repository retention policy). Download from the corresponding Actions run. Manual dispatch becomes available when workflows are present on the repository's default branch.

## Evidence replay

From the repository root, a Linux environment with Python 3 and `libz3.so.4` can reproduce the narrow paper evidence gate:

```sh
bash paper/cav/scripts/run_evidence.sh
cd paper/cav && latexmk -pdf -file-line-error -halt-on-error -interaction=nonstopmode main.tex
```

The runner refuses an existing output directory, records the source commit, source hashes, solver version, report counts and each query/log. It rejects missing/duplicate checks, unexpected responses, `unknown`, failed queries and missing query exports. The table is produced from fresh runs rather than copied from historical records; the proof-output and generated files remain untracked. The five-layer gate does not replace the existing full hierarchy/weak-memory regression, generic theorem checks, mutation experiments or artifact evaluation. Do not describe check counts as counts of theorems or use them alone as evidence of novelty or performance. See `docs/CAV_BOUNDED_PROGRESS_WIP.md` for the research plan and exact historical scope.

## Branches and rollback

- Existing default `feature/mesi-moesi-composable` is unchanged.
- `backup/pre-cav-automation-2026-12-27` holds the exact pre-change commit `f1f324d47c56a7033fe4af4b0539eb23ff3805f1`.
- `paper/cav-automation` is the isolated working branch. Use it for paper automation and review. Do not merge until checks and anonymity/publication implications have been reviewed.

To recover without rewriting history, make a fresh branch from the backup:

```sh
git fetch origin
git switch -c recovery/pre-cav origin/backup/pre-cav-automation-2026-12-27
```

To undo a merged automation commit, prefer `git revert <commit>` on a new branch and review it normally. Never force-push the default branch to roll back paper automation.

## Initial replay check (2026-12-27)

The five unmodified proof programs from baseline `f1f324d47c56a7033fe4af4b0539eb23ff3805f1` were replayed locally with Z3 4.13.3.0 and the same 30 s/query timeout. The collector accepted 472 expected UNSAT obligations and two expected SAT initialization witnesses (474 checks). Negative-control tests rejected an injected UNKNOWN and a missing solver stdout. This is a local reproducibility check, not a new theorem or benchmark improvement.
