#!/usr/bin/env bash
# From the repository root: bash apaper/code/borrowed_depth/reproduce.sh NEW_DIR
# Set BELL_PYTHON to the interpreter with path_cx/requirements.txt installed.
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE

out=${1:?supply a new output directory}
src=$PWD/apaper/code/borrowed_depth
if ! grep -q '^0::.*\/q1-cnot-limited\.service$' /proc/self/cgroup; then
    echo 'Run via verification/limited.sh with a new log directory.' >&2
    exit 125
fi
mkdir -- "$out"
out=$(realpath -- "$out")
ref=$PWD/apaper/result/2026-12-18-borrowed
theory=$PWD/apaper/theory/Q1Grover
bell=${BELL_PYTHON:-$PWD/apaper/code/path_cx/.venv/bin/python}
test -x "$bell"
trap 'echo "stopped at line $LINENO; retained $out" >&2' ERR

# All regular jobs keep stderr and exit status, including unexpected failures.
check() {
    local name=$1 expected=$2 status=0
    shift 2
    "$@" > "$out/$name" 2> "$out/$name.stderr" || status=$?
    echo "$status" > "$out/$name.exit"
    if (( status != 0 )); then
        cat "$out/$name.stderr" >&2
        return "$status"
    fi
    if [[ -s "$out/$name.stderr" ]]; then
        cat "$out/$name.stderr" >&2
        return 1
    fi
    case "$name" in
        BorrowedProfile12.lean|BorrowedProfile15.lean|BorrowedPair9.lean)
            # Keep the old generator's bytes in $out. Check them against the
            # pinned source before comparing the split proof with the live one.
            python3 -EB "$src/verification/derive.py" "$out/$name" "$expected"
            ;;
        *) cmp "$expected" "$out/$name" ;;
    esac
    echo "identical $name"
}

check search.jsonl "$ref-depth/search.jsonl" timeout 180 python3 "$src/search.py"
check census.jsonl "$ref-depth/census.jsonl" timeout 600 python3 "$src/census.py"
check coherent.jsonl "$ref-depth/coherent.jsonl" timeout 120 "$bell" "$src/coherent.py" "$out"
check blocks.jsonl "$ref-blocks/blocks.jsonl" timeout 300 python3 "$src/blocks.py" "$out/census.jsonl"
check dual.jsonl "$ref-blocks/dual.jsonl" timeout 300 python3 "$src/dual.py" "$out/census.jsonl" "$out/blocks.jsonl"
check six.jsonl "$ref-width/six.jsonl" timeout 300 python3 "$src/width.py"
check six-resynthesis.jsonl "$ref-width/six-resynthesis.jsonl" timeout 300 python3 "$src/saturated.py" six "$out/six.jsonl"
check nine.jsonl "$ref-width/nine.jsonl" timeout 300 python3 "$src/saturated.py" nine
tail -n 1 "$out/nine.jsonl" > "$out/input.json"
cmp "$ref-nine/input.json" "$out/input.json"
check nine.log "$ref-nine/run.log" timeout 600 python3 -u "$src/nine_check.py" < "$out/input.json"
for step in propagate refine; do
    check "$step.jsonl" "$ref-certificate/$step.jsonl" timeout 180 python3 "$src/$step.py"
done
for step in run1 run2 run3; do
    check "$step.jsonl" "$ref-small/$step/raw.jsonl" timeout 600 python3 -u "$src/small_width.py" "$step"
done
check control.jsonl "$ref-larger/control.jsonl" timeout 300 python3 "$src/larger.py" 3
check fifteen.jsonl "$ref-larger/fifteen.jsonl" timeout 300 python3 "$src/larger.py" 5
check shift.jsonl "$ref-larger/shift.jsonl" timeout 600 python3 "$src/shift.py"
check profiles.jsonl "$ref-profile/profiles.jsonl" timeout 300 python3 "$src/profiles.py"
for n in 5 6 8 12 15; do
    file=BorrowedProfile$n.lean
    check "$file" "$theory/$file" timeout 120 python3 "$src/emit_profile.py" "$n" < "$out/profiles.jsonl"
done
for step in retry extra repair spread; do
    folder="$out/$step"
    mkdir "$folder"
    tar -xzf "$ref-spectrum/$step-source.tar.gz" -C "$folder"
    args=()
    if [[ "$step" != retry ]]; then args+=("$step"); fi
    check "$step.jsonl" "$ref-spectrum/$step.jsonl" timeout 180 python3 "$folder/spectrum.py" "${args[@]}"
done
cmp "$src/spectrum.py" "$out/spread/spectrum.py"
check rewrite.jsonl "$ref-rewrite/attempt-01/rewrite.jsonl" timeout 600 python3 -m apaper.code.borrowed_depth.check_normalize "$out/census.jsonl"

# Run modules that open fixed relative paths in an isolated copy of the inputs.
case_root=$out/apaper/result/2026-12-18-borrowed
mkdir -p "$case_root-"{profile,width,sparse,pair,spectrum}
cp "$out/profiles.jsonl" "$case_root-profile/"
cp "$out/six-resynthesis.jsonl" "$case_root-width/"
cp "$out/spread.jsonl" "$case_root-spectrum/"
(
    export PYTHONPATH=$PWD
    cd "$out"
    for step in control six residue; do
        check "tighten-$step.jsonl" "$ref-tighten/attempt-02/$step.jsonl" timeout 600 python3 -m apaper.code.borrowed_depth.check_tighten "$step"
    done
    for step in control moves blocks; do
        check "budget-$step.jsonl" "$ref-budget/attempt-01/$step.jsonl" timeout 600 python3 -m apaper.code.borrowed_depth.check_budget "$step"
    done
    for step in one two; do
        check "sparse-$step.jsonl" "$ref-sparse/$step.jsonl" timeout 600 python3 "$src/sparse.py" "$step"
        cp "$out/sparse-$step.jsonl" "$case_root-sparse/$step.jsonl"
    done

    check pair.jsonl "$ref-pair/pair.jsonl" timeout 300 python3 "$src/pair.py"
    check ports.jsonl "$ref-pair/ports.jsonl" timeout 600 python3 "$src/ports.py"
    cp "$out/ports.jsonl" "$case_root-pair/"
    check regional-control.jsonl "$ref-pair/regional-control.jsonl" timeout 300 python3 "$src/regional.py" control
    check regional-both.jsonl "$ref-pair/regional-both.jsonl" timeout 900 python3 "$src/regional.py" both
    cp "$out/regional-both.jsonl" "$case_root-pair/"
    check revisit-02.jsonl "$ref-pair/revisit-02.jsonl" timeout 600 python3 "$src/revisit.py"
    # The first (timed-out) version emitted only these six lines.
    sed -n '1p;3,7p' "$out/revisit-02.jsonl" > "$out/revisit-prefix.jsonl"
    cmp "$ref-pair/revisit.jsonl" "$out/revisit-prefix.jsonl"
    cp "$out/revisit-02.jsonl" "$case_root-pair/"
    check multipath.jsonl "$ref-pair/multipath.jsonl" timeout 300 python3 "$src/multipath.py"
    cp "$out/multipath.jsonl" "$case_root-pair/"
    check coupled.jsonl "$ref-pair/coupled.jsonl" timeout 300 python3 "$src/coupled.py"
    check BorrowedPair8.lean "$theory/BorrowedPair8.lean" timeout 120 python3 "$src/emit_pair.py" 1 < "$out/revisit-02.jsonl"
    check BorrowedPair9.lean "$theory/BorrowedPair9.lean" timeout 120 python3 "$src/emit_multi.py" < "$out/multipath.jsonl"
    for step in control containers family sparse contacts boundary; do
        check "cap-$step.jsonl" "$ref-cap/attempt-03/$step.jsonl" timeout 600 python3 -m apaper.code.borrowed_depth.check_cap "$step"
    done
)

# Reconstruct failed trials separately; never use their outputs as evidence.
failure() {
    local name=$1 status=0
    shift
    "$@" > "$out/$name.log" 2>&1 || status=$?
    echo "$status" > "$out/$name.exit"
    test "$status" = 1
}
compare_trace() {
    local fmt='s@^  File ".*/apaper/code/borrowed_depth/@  File "apaper/code/borrowed_depth/@'
    # Check each normalization separately: two unreadable files must not
    # compare equal as two empty streams.
    local expected="$out/$3-expected.trace" actual="$out/$3-actual.trace"
    sed -E "$fmt" "$1" > "$expected"
    sed -E "$fmt" "$2" > "$actual"
    test -s "$expected"
    test -s "$actual"
    diff -u "$expected" "$actual"
    echo "expected failure $3"
}
mkdir "$out/old" "$out/first"
tar -xzf "$ref-depth/census-attempt1.tar.gz" -C "$out/old"
failure census-first timeout 600 python3 -u "$out/old/apaper/code/borrowed_depth/census.py"
compare_trace "$ref-depth/census-attempt1.log" "$out/census-first.log" census
failure twelve timeout 300 python3 -u "$src/larger.py" 4
compare_trace "$ref-larger/twelve.jsonl" "$out/twelve.log" twelve
tar -xzf "$ref-spectrum/first-source.tar.gz" -C "$out/first"
failure spectrum-first timeout 180 python3 -u "$out/first/spectrum.py"
sed '/^Traceback (most recent call last):/,$d' "$out/spectrum-first.log" > "$out/spectrum-first.jsonl"
cmp "$ref-spectrum/search.jsonl" "$out/spectrum-first.jsonl"
grep -qx 'KeyError: 2' "$out/spectrum-first.log"
echo "expected failure spectrum"
mkdir -p "$out/apaper/code/borrowed_depth"
cp "$ref-tighten/attempt-01/"*.py "$out/apaper/code/borrowed_depth/"
(
    unset PYTHONPATH
    cd "$out"
    check tighten-first.jsonl "$ref-tighten/attempt-01/control.jsonl" timeout 600 python3 -m apaper.code.borrowed_depth.check_tighten control
    failure tighten-first timeout 600 python3 -m apaper.code.borrowed_depth.check_tighten six
)
compare_trace "$ref-tighten/attempt-01/six.stderr" "$out/tighten-first.log" tighten
echo "completed"
