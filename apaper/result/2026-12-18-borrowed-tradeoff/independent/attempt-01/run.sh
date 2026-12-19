#!/bin/bash
# Run only from a fresh extraction of the input bundle.
set -eu
ulimit -v 1572864
mkdir logs
python3 -V > logs/version
uname -sm >> logs/version
trial() {
    local rc=0
    date -u +%FT%TZ > logs/"$1".time
    timeout -k 5 "$2" python3 -B solve.py "$1" > logs/"$1".out 2> logs/"$1".err || rc=$?
    date -u +%FT%TZ >> logs/"$1".time
    echo "$rc" > logs/"$1".status
    return "$rc"
}
trial control 300
pids=()
for part in 09 18 21 23 25; do
    trial "$part" 600 &
    pids+=("$!")
done
status=0
for pid in "${pids[@]}"; do
    wait "$pid" || status=1
done
exit "$status"
