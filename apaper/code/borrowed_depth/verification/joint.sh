#!/usr/bin/env bash
# Freeze and build a fresh eight-entry proof snapshot. Run at the repo root.
set -euo pipefail
export LC_ALL=C
a=apaper/result/2026-12-18-borrowed-audit
v=apaper/code/borrowed_depth/verification
root=$PWD
out=${1:?supply a new folder name, e.g. joint-03}
[[ $out =~ ^joint-[0-9]+$ && $# == 1 ]] || exit 2
folder=$a/$out
mkdir -- "$folder"
dest=$root/$folder
git rev-parse HEAD > "$folder/revision"
python3 -EB "$v/rebuild.py" plan > "$folder/plan.json"
cmp "$folder/plan.json" "$a/joint-01/plan.json"
python3 -EB - "$folder/plan.json" > "$folder/files" <<'PY'
import json
import sys

with open(sys.argv[1]) as stream:
    for module in json.load(stream)["order"]:
        print("apaper/theory/" + module.replace(".", "/") + ".lean")
PY
printf '%s\n' apaper/theory/{lean-toolchain,lakefile.toml,lake-manifest.json} \
    "$v"/{limited.sh,sentry.py,guards.py,rebuild.py,joint.sh} \
    "$a"/{joint-protocol.md,batches-protocol.md,batches-revision.md,batches-join.md,joint-revision.md} \
    "$folder/revision" >> "$folder/files"
mapfile -t files < "$folder/files"
tar -czf "$folder/source.tar.gz" -- "${files[@]}"
sha256sum "$folder"/{source.tar.gz,plan.json,files} "${files[@]}" > "$folder/inputs.sha256"
sha256sum --quiet -c "$folder/inputs.sha256"
tmp=$(mktemp -d "${TMPDIR:-/tmp/opencode}/q1-joint.XXXXXXXX")
echo "Retaining clean checkout and step logs in $tmp"
tar -xzf "$folder/source.tar.gz" -C "$tmp"
mkdir -p "$tmp/apaper/theory/.lake"
ln -s "$root/apaper/theory/.lake/packages" "$tmp/apaper/theory/.lake/packages"
run() (
    cd "$1"
    local mode=$2 rc=0 work=$tmp/$2
    tail -n +4 "$dest/inputs.sha256" | sha256sum --quiet -c -
    python3 -EB "$v/rebuild.py" plan > "$tmp/plan-$mode.json"
    cmp "$tmp/plan-$mode.json" "$dest/plan.json"
    python3 -EB "$v/rebuild.py" "$mode" "$work" > "$dest/$mode.log" \
        2> "$dest/$mode.stderr" || rc=$?
    echo "$rc" > "$dest/$mode.exit"
    if [[ -f $work/plan.json ]]; then cp "$work/plan.json" "$dest/$mode.json"; fi
    if [[ -f $work/steps.jsonl ]]; then cp "$work/steps.jsonl" "$dest/$mode.jsonl"; fi
    if (( rc != 0 )) || [[ -s $dest/$mode.stderr ]]; then
        cat "$dest/$mode.stderr" >&2
        exit 1
    fi
    test "$(wc -l < "$dest/$mode.jsonl")" = 254
    cat "$dest/$mode.log"
    tail -n +4 "$dest/inputs.sha256" | sha256sum --quiet -c -
)
run "$tmp" clean
run "$root" workspace
sha256sum --quiet -c "$folder/inputs.sha256"
