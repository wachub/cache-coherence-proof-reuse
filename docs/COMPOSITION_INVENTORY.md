# Using the composition inventory

`docs/compositional_strategies.json` is a machine-readable catalog of the
strategies and results used so far. `tools/composition_inventory.py` turns it
into a read-only task-planning report for agents. It does **not** run Z3 or Lean,
transfer a theorem, or certify a new candidate.

```bash
python3 tools/composition_inventory.py --output /tmp/composition_inventory.json
python3 tools/composition_inventory.py \
  --strategy local_client_safety_composition_rule \
  --changed-file tools/cache_composition.py
```

Without `--changed-file`, the tool reads staged, unstaged and untracked Git
paths. Repeating `--changed-file` overrides that scan, which is useful when an
agent is planning a proposed change before editing. `--strategy` selects one
or more catalog entries; omitting it includes all entries.

The JSON report contains, for each strategy, the recorded evidence status,
source files whose SHA-256 values still match, mismatched or missing files,
implementation files absent from the source manifest, reuse conditions,
reproduction commands and open proof limits. It also reports changed code paths
that are not mapped to the selected strategies. This lets an agent find an
appropriate local proof boundary before touching a protocol or invoking a
costly release run.

`action` has three planning values:

- `fresh_verification_required`: a listed implementation file changed, a
  recorded source hash differs, a recorded source is missing, or a result is
  recorded as failed.
- `inspect_and_verify`: the evidence has no machine-readable source manifest,
  a required implementation file is not hashed, or the recorded pass status is
  incomplete. Inspect the exact formulas and run the relevant commands.
- `source_compatible_inspect_exact_queries`: every recorded source hash matches
  and no listed implementation file is changed or unhashed. This is only a
  **screening result**. It does not check SMT formula identity, solver settings,
  semantic equivalence, or current candidate proof gates.

Any reported `unmapped_code_changes_for_selected_strategies` require manual
dependency review; a new source file may affect a proof even though an older
manifest cannot mention it. The report always sets `new_proof_established` to
`false`. `UNSAT` records still depend on the SMT encoding and solver, while the
conditional starvation theorem also depends on its explicit fairness premises
and a trusted SMT-to-Lean interpretation. See [the catalog](compositional_strategies.json)
and [proof status](PROOF_STATUS.md) for the precise scope of each result.
