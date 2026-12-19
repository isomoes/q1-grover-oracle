#!/usr/bin/env bash
# From the repository root: bash apaper/code/borrowed_depth/minimum/replay.sh NEW_DIR
set -euo pipefail
unset PYTHONOPTIMIZE PYTHONPATH
out=${1:?supply a new output directory}
mkdir -- "$out"
out=$(realpath -- "$out")
src=apaper/code/borrowed_depth/minimum
ref=apaper/result/2026-12-18-borrowed-minimum

run() {
    local name=$1 limit=$2 expected=$3 script=$4 status=0
    shift 4
    timeout "$limit" python3 -B "$src/$script.py" "$@" \
        > "$out/$name" 2> "$out/$name.stderr" || status=$?
    echo "$status" > "$out/$name.exit"
    if (( status != 0 )) || [[ -s "$out/$name.stderr" || ! -s "$out/$name" ]]; then
        echo "invalid result for $name (status $status); retained $out" >&2
        cat "$out/$name.stderr" >&2
        return 1
    fi
    cmp "$expected" "$out/$name"
    echo "identical $name"
}

run catalog.jsonl 120 "$ref/catalog-01/rows.jsonl" catalog \
    apaper/result/2026-12-18-borrowed-depth/census.jsonl
run projection.jsonl 300 "$ref/projection-01/rows.jsonl" projection "$out/catalog.jsonl"
run independent.jsonl 300 "$ref/independent-01/rows.jsonl" independent \
    "$out/catalog.jsonl" "$out/projection.jsonl"
run filter.jsonl 180 "$ref/filter-01/rows.jsonl" filters \
    "$out/catalog.jsonl" "$out/projection.jsonl"
run local.jsonl 240 "$ref/local-01/rows.jsonl" local "$out/catalog.jsonl"
run CoverData.lean 120 apaper/theory/Q1Grover/Minimum/CoverData.lean emit_cover
echo completed
