# Archived branch history

The ongoing branch is `feature/mesi-moesi-composable`. Previous development and
hierarchy branches are preserved in `branch-history-2026-12-02.bundle` before
their branch names are retired. Existing version tags remain in the repository.
This is an archive of Git history, not a new proof result or integration of the
hierarchy into the active protocol model.

The bundle contains complete reachable history for every local branch tip,
remote-tracking branch tip, tag and HEAD saved on 2026-12-02. Its companion JSON
lists all 30 references and exact object IDs. Before publication, the bundle was
verified, cloned into an independent mirror, compared against every saved ref,
and checked with `git fsck --full`.

## Verify and restore

From this directory:

```bash
sha256sum -c branch-history-2026-12-02.sha256
git bundle verify branch-history-2026-12-02.bundle
```

Restore the hierarchy in a separate working copy:

```bash
git clone -b experiment/hierarchical-cache-width-v2.1 \
  branch-history-2026-12-02.bundle /tmp/restored-cache-hierarchy
```

Restore every saved reference for inspection:

```bash
git clone --mirror branch-history-2026-12-02.bundle /tmp/restored-cache-history.git
git -C /tmp/restored-cache-history.git for-each-ref
git -C /tmp/restored-cache-history.git fsck --full
```

These clones are independent repositories: they do not import hierarchy code
into the active branch. The original local commits preceding app-based
publication are also retained, including `16fa060` and its parent.

Untracked working files and internal agent checkpoint refs are outside this
published archive. The untracked literature-survey source is left in the working
directory. No historical experiment directories or version tags are deleted by
this branch-name cleanup.
