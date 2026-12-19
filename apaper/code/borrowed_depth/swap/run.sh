#!/usr/bin/env bash
# From the project root: bash apaper/code/borrowed_depth/swap/run.sh NEW_DIR [controls|all]
set -euo pipefail
root=$PWD/apaper/code/borrowed_depth
src=$root/swap
out=${1:?supply a new output directory}
mode=${2:-controls}
[[ $# -le 2 && $mode =~ ^(controls|all)$ && ${SWAP_WORKERS:-1} == 1 ]] || exit 2
source "$root/verification/stages.sh"
stage controls 120 python3 -EB "$src/check.py" controls
echo "controls passed"
if [[ $mode == controls ]]; then exit 0; fi
stage small 1800 python3 -EB "$src/small.py"
stage five 1800 python3 -EB "$src/check.py" five
for i in {00..15}; do
    stage "six-$i" 1800 python3 -EB "$src/check.py" six "$i"
done
stage summary 120 python3 -EB "$src/merge.py" "$out"
cat "$out/summary.jsonl"
echo "completed"
