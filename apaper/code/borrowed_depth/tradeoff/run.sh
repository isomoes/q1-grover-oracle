#!/usr/bin/env bash
# Repository root: run.sh NEW_DIRECTORY [control|00..31|all]
set -euo pipefail
root=$PWD/apaper/code/borrowed_depth
src=$root/tradeoff
out=${1:?supply a new directory}
mode=${2:-control}
[[ $# -le 2 && $mode =~ ^(control|[0-2][0-9]|3[01]|all)$ ]] || exit 2
source "$root/verification/stages.sh"

stage control 300 env "PYTHONPATH=$root" python3 -B "$src/search.py" control
echo "controls passed"
if [[ $mode == control ]]; then exit 0; fi
for i in {00..31}; do
    if [[ $mode == all || $mode == "$i" ]]; then
        stage "part-$i" 1800 env "PYTHONPATH=$root" python3 -B "$src/search.py" "$i"
    fi
done
if [[ $mode == all ]]; then
    stage summary 120 env "PYTHONPATH=$root" python3 -B "$src/merge.py" "$out"
    cat "$out/summary.jsonl"
    echo "completed"
fi
