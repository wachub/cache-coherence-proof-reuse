# Repository workflow

## Long-lived refs

| Ref | Purpose |
|---|---|
| `main` | Canonical source: models, verification programs, evidence, research notes, paper and CI. |
| `preview/cav` | Generated PDF, compact provenance and index only. Never merge into main. |
| `milestone/*` | Immutable, exact research and proof checkpoints. |
| `archive/*` | Exact pre-consolidation refs; retained for recovery, not development. |

Work on temporary `research/<topic>`, `fix/<topic>`, or `paper/<topic>`
branches from main. Use small PRs with explicit evidence and review; merge
complete research, then remove the temporary branch after the commit is
reachable from main (or an archive tag). Do not merge experimental controller
changes without explicit authorization and fresh integrated proofs. Never
force-push the canonical branch or retarget a tag.

## Research and paper layout

- `tools/`: executable models, synthesis and proof gates.
- `proofs/`: general mathematics and source-bound evidence, including C26–C28.
- `docs/`: research record, stable contribution ledger, technical specifications,
  verification techniques and roadmap.
- `research/` and `experiments/`: isolated candidates and historical snapshots.
- `paper/cav/`: LaTeX, bibliography, figure source, build tools and pinned provenance.
- `.github/workflows/`: CI, paper publication, optional full replays.

No controller semantics changed during consolidation. The exact model
revision is `f1f324d47c56a7033fe4af4b0539eb23ff3805f1`. Source-bound recorded
evidence is validated on current source; an intentional evolution must
preserve the frozen milestone and establish new results rather than
pretending the old proof applies to changed source.

## Automation

- Ordinary paper changes compile once, reusing evidence only when the exact
  input and solver fingerprint matches. PR artifacts are not published.
- Only successful main builds update [the stable PDF](https://github.com/wachub/cache-coherence-proof-reuse/blob/preview/cav/CAV-Paper.pdf).
- **Frozen integrated proof** verifies the checked-in evidence manifest,
  actual source and verifier SHA-256 hashes, cross-proof bindings, and
  coverage records on PRs and relevant source changes.
- Use **Run workflow → totality** for a fresh C27 replay and **full** for
  sequential C26, C27, C28 fresh solver gates with Z3 4.13.3.0. Full replay
  is not necessary on each paper edit. Recorded validation is not a solver
  rerun or independent checking of UNSAT proof objects.
- Original 17-module regression, parameterized progress, Lean and isolated
  theory workflows remain available; relevant changes trigger their checks.
- Preserve raw output as Actions artifacts; publish lasting compact results
  and exact hashes in source. No repeated manual PDF commits.

## Exact recovery points (2027-01-01 IST)

| Tag | Original commit |
|---|---|
| `archive/pre-cav-automation-2026-12-27` | `f1f324d47c56a7033fe4af4b0539eb23ff3805f1` |
| `archive/pre-cav-streamline-2026-12-27` | `52cb4dacbc93a5651c20e1796b8f68dcd5f40ea8` |
| `archive/pre-consolidation-source-2027-01-01` | `895e10bfe31210dee906b6f38653eb285fb1d099` |
| `archive/pre-consolidation-proof-2027-01-01` | `f820171da170d16534d14c78b6f0f2392ac438e6` |
| `archive/pre-consolidation-paper-2027-01-01` | `c0a5791622b5fec69e698c827014210e47ca079d` |
| `archive/pre-consolidation-preview-2027-01-01` | `1a7873677d0b3a874abf59fc066341a3890ace21` |
| `milestone/frozen-controller` | `f1f324d47c56a7033fe4af4b0539eb23ff3805f1` |
| `milestone/c26-integrated-induction` | `32a98c683ad505f4841534f409402661b505e787` |
| `milestone/c27-constructive-totality` | `e800a3c7bd34aa919367af37a8c01e0dc63dce04` |
| `milestone/c28-bounded-progress` | `3f94860eecb2577645654b9204a5e3bb015dd5b9` |

Check the [tag list](https://github.com/wachub/cache-coherence-proof-reuse/tags)
for the published milestones. Tags record the actual historical evidence,
not new theorem claims or releases.

To inspect an older baseline without touching main:

```sh
git fetch origin --tags
git switch -c research/revisit-c28 milestone/c28-bounded-progress
```

To undo a later change, revert on a temporary branch and review the PR.
For a genuine new proof milestone, tag the exact tested commit (after
successful validation) and push that new tag, including scope and evidence
in its annotation.

## One-time transition

The old source and paper branches remain intact until the archive tags are
verified, main is the repository default, the required checks pass, and the
main-authored PDF is published. After that, retire the redundant branches
without touching their archival tags. The one-time retirement workflow
checks these prerequisites and refuses to delete any branch that moved
since consolidation. If the old branches advanced, stop and review changes.

After changing the default branch to main in repository Settings, wait for
the successful **CAV Paper** and **Frozen integrated proof** main runs. Then
open **Repository migration (one-time)** under Actions, select **Run workflow**
on main with operation **retire**. It validates the main PDF and archived refs
before removing only the redundant unchanged branches.
