#!/usr/bin/env bash
# Run from the repository root. No full exploratory stripe is launched.
set -euo pipefail
C=$PWD/apaper/code/borrowed_depth
R=$PWD/apaper/result/2026-12-18-borrowed
T=$R-tradeoff
guard=$C/verification/limited.sh
mkdir -- "${1:?pass a new results directory}"
D=$(realpath -- "$1")
run() { bash "$guard" "$@"; }

# Exercise the live decision on old counters without forcing real reclaim.
sed -n '/^    for key in high max oom /,/^    done$/p' "$guard" > "$D/event-check.sh"
test -s "$D/event-check.sh"
events() (
    out=$1
    fail() { echo "$*" >&2; exit 125; }
    source "$D/event-check.sh"
)
events "$T/boundary-02/build-9"
rc=0
events "$T/partition-01/probe8" 2> "$D/reclaim.err" || rc=$?
echo "$rc" > "$D/reclaim.exit"
test "$rc" = 125
grep -qx 'memory event or missing counter: high' "$D/reclaim.err"
for bad in cap wall; do
    rc=0
    if [[ $bad == cap ]]; then
        run "$D/unsafe" 10 8193 true 2> "$D/$bad.err" || rc=$?
    else
        run "$D/unsafe" 0 256 true 2> "$D/$bad.err" || rc=$?
    fi
    echo "$rc" > "$D/$bad.exit"
    test "$rc" = 125
    test ! -e "$D/unsafe"
done
rc=0
run "$D/nonzero" 15 256 bash -c 'exit 19' || rc=$?
test "$rc" = 19
run "$D/check" 180 512 python3 -B "$C/tradeoff/audit.py"
run "$D/check-independent" 180 512 python3 -EB "$C/tradeoff/independent/audit.py"
(
    cd "$T/nine_data/first"
    run "$D/check-nine" 180 512 python3 -EB "$C/tradeoff/nine_data/audit.py"
)
bash "$C/tradeoff/independent/run.sh" "$D/independent" 18
bash "$C/swap/run.sh" "$D/swap"
cmp "$D/swap/controls.jsonl" "$R-swap/attempt-02/workspace/controls.jsonl"
bash "$C/tradeoff/run.sh" "$D/tradeoff"
cmp "$D/tradeoff/control.jsonl" "$T/attempt-01/workspace/control.jsonl"
run "$D/fourteen" 1200 1024 python3 -B "$C/tradeoff/fourteen/audit.py" a1 replay
cmp "$D/fourteen/stdout" "$T/fourteen/audit.out"
run "$D/direct" 180 512 python3 -B "$C/direct_sum/audit.py" attempt-01
(
    cd "$R-penalty/attempt02"
    run "$D/penalty" 180 512 python3 -EB audit.py
    cmp "$D/penalty/stdout" audit.jsonl
)
run "$D/frozen" 180 512 python3 -B "$C/check_audit.py"
run "$D/swap-check" 180 512 python3 -B -m apaper.code.borrowed_depth.swap.audit
for dir in "$D"/{check,check-independent,check-nine,fourteen,direct,penalty,frozen,swap-check}; do
    test -s "$dir/stdout"
    test ! -s "$dir/stderr"
done
echo "serial controls and evidence checks passed"
