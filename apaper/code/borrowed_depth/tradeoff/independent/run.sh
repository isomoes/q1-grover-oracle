#!/usr/bin/env bash
# Repository root: run.sh NEW_DIRECTORY [control|09|18|21|23|25|all]
set -euo pipefail
root=$PWD/apaper/code/borrowed_depth
src=$root/tradeoff/independent
input=$PWD/apaper/result/2026-12-18-borrowed-tradeoff/independent/attempt-01
out=${1:?supply a new directory}
mode=${2:-control}
[[ $# -le 2 && $mode =~ ^(control|09|18|21|23|25|all)$ ]] || exit 2
source "$root/verification/stages.sh"
(
    cd "$input"
    sha256sum --quiet -c SHA256SUMS
    cmp solve.py "$src/solve.py"
)
suffix=out
trial() {
    stage "$1" "$2" env -C "$input" python3 -EB "$src/solve.py" "$1"
    cmp "$out/$1.out" "$input/logs/$1.out"
}
trial control 300
if [[ $mode == control ]]; then exit 0; fi
for part in 09 18 21 23 25; do
    if [[ $mode == all || $mode == "$part" ]]; then trial "$part" 600; fi
done
