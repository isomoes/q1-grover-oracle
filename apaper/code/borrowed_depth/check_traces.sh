#!/usr/bin/env bash
# Exercise only the trace comparison from the given replay script.
# Keep all diagnostics in a new directory, including failures of old versions.
set -euo pipefail
script=${1:?supply the replay script}
out=${2:?supply a new directory}
mkdir -- "$out"
sed -n '/^compare_trace() {$/,/^}$/p' "$script" > "$out/helper.sh"
test -s "$out/helper.sh"
cd "$out"
printf '  File "/a/apaper/code/borrowed_depth/census.py", line 1\nerror\n' > original
sed 's@/a/@/b/@' original > relocated
sed 's/^error$/different/' original > different
: > empty

trial() {
    local label=$1 status=0
    timeout 10 bash -euo pipefail -c '
        out=.
        source ./helper.sh
        compare_trace "$2" "$3" "$1"
    ' bash "$@" > "$label.stdout" 2> "$label.stderr" || status=$?
    echo "$status" > "$label.exit"
    echo "$label $status"
    (( status < 124 ))
}

trial same original relocated
trial mismatch original different
trial blank empty empty
trial missing absent1 absent2
trial one_missing absent1 original
grep -qx 0 same.exit
for label in mismatch blank missing one_missing; do
    grep -qx '[1-9][0-9]*' "$label.exit"
done
