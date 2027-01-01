#!/usr/bin/env bash
# Fresh five-layer replay. Use a distinct output directory for local runs.
set -euo pipefail
cd "$(dirname "$0")/../../.."
out=${1:-proof-output/cav}
if [[ -e "$out" ]]; then
    echo "Refusing existing $out; use a new output directory for a fresh run." >&2
    exit 1
fi
rm -f paper/cav/generated/evidence.{tex,json}
mkdir -p "$out"
for layer in progress bridge line refinement multiline; do
    python3 "tools/parameterized_${layer}.py" --output-dir "$out/$layer" --timeout-ms 30000 2>&1 | tee "$out/$layer.log"
done
python3 paper/cav/scripts/evidence_cache.py fresh --proof-dir "$out"
