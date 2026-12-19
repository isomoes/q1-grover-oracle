#!/bin/bash
set -euo pipefail
src=apaper/code/borrowed_depth/tradeoff/nine_data
base=apaper/result/2026-12-18-borrowed-tradeoff
out=$base/nine_data/${1:?new run name}
[[ $# == 1 && $1 =~ ^[a-zA-Z0-9_-]+$ ]] || exit 2
guard=$PWD/apaper/code/borrowed_depth/verification/limited.sh
mkdir "$out"
cp "$src"/{run.sh,check.py} "$src/../independent/solve.py" "$base/fourteen/both.out" "$base/nine_data/protocol.md" "$out/"
git rev-parse HEAD > "$out/revision"
cd "$out"
python3 --version > environment
date -u >> environment
rc=0
bash "$guard" "$PWD/limits" 1215 2048 /usr/bin/time -v timeout -k 2 1200 \
    python3 -EBu check.py || rc=$?
echo "$rc" > status
if [[ -f limits/stdout ]]; then cp limits/stdout raw.out; fi
if [[ -f limits/stderr ]]; then cp limits/stderr resource.log; fi
if (( rc != 0 )); then exit "$rc"; fi
test -s raw.out
sha256sum *.py run.sh *.out *.md environment resource.log revision status > SHA256SUMS
