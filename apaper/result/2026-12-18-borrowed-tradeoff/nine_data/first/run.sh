#!/bin/bash
set -eu
src=apaper/code/borrowed_depth/tradeoff/nine_data
base=apaper/result/2026-12-18-borrowed-tradeoff
out=$base/nine_data/${1:?new run name}
[[ $1 =~ ^[a-zA-Z0-9_-]+$ ]]
mkdir "$out"
cp "$src"/{run.sh,check.py} "$src/../independent/solve.py" "$base/fourteen/both.out" "$base/nine_data/protocol.md" "$out/"
git rev-parse HEAD > "$out/revision"
cd "$out"
python3 --version > environment
date -u >> environment
ulimit -v 3500000
set +e
/usr/bin/time -v timeout -k 2 1200 python3 -EBu check.py > raw.out 2> resource.log
rc=$?
echo "$rc" > status
sha256sum *.py run.sh *.out *.md environment resource.log revision status > SHA256SUMS
exit "$rc"
