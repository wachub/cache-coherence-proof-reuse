#!/usr/bin/env bash
# Reproduce the full 2026-12-27 paper replay on a checked-out Git revision.
set -euo pipefail
cd "$(dirname "$0")/../../.."
out=${CAV_FULL_OUTPUT:-proof-output/cav-full}
core=(progress bridge line refinement multiline)
extensions=(hierarchy weak_memory instruction eviction miniisa eviction_service rob speculative_backend capacity tbe tbe_clock virtual_memory)
layers=("${core[@]}" "${extensions[@]}")
if [[ "${1:-}" == "--extensions-only" ]]; then
    layers=("${extensions[@]}")
    # The consolidated CI has just completed a forced fresh core replay.
elif [[ $# -ne 0 ]]; then
    echo "Usage: $0 [--extensions-only]" >&2
    exit 2
fi
if [[ -e "$out" ]]; then
    echo "Refusing existing $out; archive or remove it before a fresh run." >&2
    exit 1
fi
mkdir -p "$out"
git rev-parse HEAD > "$out/source-commit.txt"
sha256sum tools/parameterized_*.py > "$out/source-sha256.txt"
for layer in "${layers[@]}"; do
    timeout=30000
    case "$layer" in hierarchy|weak_memory) timeout=10000;; esac
    python3 "tools/parameterized_${layer}.py" --output-dir "$out/$layer" --timeout-ms "$timeout" 2>&1 | tee "$out/$layer.log"
done
