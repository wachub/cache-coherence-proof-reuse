#!/usr/bin/env bash
# Deliberately narrow replay of the existing parameterized proof workflow.
set -euo pipefail
cd "$(dirname "$0")/../../.."
out=proof-output/cav
# Prevent reusing any earlier evidence; also remove any obsolete TeX table.
if [[ -e "$out" ]]; then
    echo "Refusing existing $out; archive or remove it before a fresh run." >&2
    exit 1
fi
rm -f paper/cav/generated/evidence.tex
mkdir -p "$out"
for layer in progress bridge line refinement multiline; do
    python3 "tools/parameterized_${layer}.py" --output-dir "$out/$layer" --timeout-ms 30000 2>&1 | tee "$out/$layer.log"
done
python3 paper/cav/scripts/collect_evidence.py --proof-dir "$out" --output-dir paper/cav/generated --commit "$(git rev-parse HEAD)"
