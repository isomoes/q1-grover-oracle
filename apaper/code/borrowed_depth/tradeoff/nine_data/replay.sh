#!/bin/bash
set -euo pipefail
guard=$(realpath -- "$(dirname -- "$0")/../../verification/limited.sh")
out=${1:?supply a new directory for resource logs}
sha256sum -c SHA256SUMS
test "$(cat status)" = 0
bash "$guard" "$out" 1215 2048 timeout -k 2 1200 python3 -EBu check.py
test ! -s "$out/stderr"
cmp "$out/stdout" raw.out
