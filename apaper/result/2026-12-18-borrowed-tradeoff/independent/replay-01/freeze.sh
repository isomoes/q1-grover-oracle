#!/bin/bash
set -eu
c=apaper/code/borrowed_depth/tradeoff/independent
r=apaper/result/2026-12-18-borrowed-tradeoff/independent
mkdir "$r/attempt-01"
cp "$c/"{solve.py,run.sh,freeze.sh,audit.py} "$r/protocol.md" "$r/../attempt-01/workspace/"part-{09,18,21,23,25}.jsonl "$r/attempt-01/"
git rev-parse HEAD > "$r/attempt-01/revision"
cd "$r/attempt-01"
sha256sum *.py *.sh *.jsonl *.md revision > SHA256SUMS
tar -czf ../source.tar.gz *.py *.sh *.jsonl *.md revision SHA256SUMS
bash run.sh
