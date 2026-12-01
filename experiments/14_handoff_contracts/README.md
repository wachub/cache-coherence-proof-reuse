# Ownership-handoff contract experiment

This is an isolated verification experiment over the **asynchronous v2.0
MESI/MOESI** model. The original model files and the separate v2.1 atomic
hierarchy are untouched.

The only accepted protocol edit is `batch_ack`: a directory may consume two
already pending invalidation acknowledgements in one atomic step. Individual
acknowledgement steps remain available. No queues, packet fields, speculative
operations or state variables are added. Every unrelated field is framed.

The complete invariant and the architectural interface remain unchanged. Each
new pair step is also checked, without assuming an invariant, to expand into
two original acknowledgement steps using an explicit intermediate state. This
is a model-level macro, not evidence of latency or throughput improvement.

Four deliberately broken alternatives test the checker:

| Edit | Deliberate change |
|---|---|
| `early_ack` | A cache acknowledges invalidation while retaining Shared permission. |
| `early_grant` | The directory grants Modified before its wait set is empty. |
| `early_release` | The directory releases a transaction before receiving its grant acknowledgement. |
| `drop_dirty` | The directory discards an owner's response without updating memory. |

These mutants are never accepted as compatible implementations. The transition
inventory, semantic guarantee checks and failing-schema localization are
automatic. The contract vocabulary and reachable scenario prefixes are explicit
specifications written by the developer.

Run from the repository root (this desktop has `python3`, not `python`):

```bash
python3 tools/verify_handoff.py --cores 4 --lines 2 3 --variant both \
  --check-mutants --no-cache --output-dir artifacts/handoff_contracts
```

See [the contract and soundness documentation](../../docs/HANDOFF_CONTRACTS.md)
for what is reused, why it is applicable, generated artifacts, and limitations.
