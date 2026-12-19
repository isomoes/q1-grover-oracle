#!/usr/bin/env bash
# Freeze a self-contained Python experiment, then compare two protected runs.
# From the repo root: paired.sh NEW_DIR SECONDS MiB ENTRY PROTOCOL [INPUT ...]
set -euo pipefail
export LC_ALL=C
(( $# >= 5 )) || exit 2
out=$1 seconds=$2 mib=$3 entry=$4
shift 4
tools=apaper/code/borrowed_depth/verification
guard=$tools/limited.sh
inputs=("$entry" "$@" "$guard" "$tools/paired.sh")
for path in "$out" "${inputs[@]}"; do
    [[ $path =~ ^apaper/[a-zA-Z0-9._/-]+$ && /$path/ != */../* ]] || exit 2
done
[[ $out == apaper/result/* && $entry == apaper/code/*.py && $1 == *.md ]] || exit 2
for path in "${inputs[@]}"; do
    [[ -f $path && ! -L $path && $(realpath -- "$path") == "$PWD/$path" ]] || exit 2
done
mkdir -- "$out"
dest=$PWD/$out
git rev-parse HEAD > "$out/revision"
inputs=("$out/revision" "${inputs[@]}")
tar -czf "$out/source.tar.gz" -- "${inputs[@]}"
sha256sum "$out/source.tar.gz" "${inputs[@]}" > "$out/inputs.sha256"
sha256sum --quiet -c "$out/inputs.sha256"

run() {
    local dir=$dest/$1
    bash "$guard" "$dir" "$seconds" "$mib" python3 -EB "$entry"
    test -s "$dir/stdout"
    test ! -s "$dir/stderr"
    grep -qx 'high 0' "$dir/resources"
}
run workspace
tmp=$(mktemp -d "${TMPDIR:-/tmp}/cnot-replay.XXXXXXXX")
trap 'rm -rf -- "$tmp"' EXIT
tar -xzf "$out/source.tar.gz" -C "$tmp"
(
    cd "$tmp"
    tail -n +2 "$dest/inputs.sha256" | sha256sum --quiet -c -
    run replay
)
cmp "$dest/workspace/stdout" "$dest/replay/stdout"
sha256sum --quiet -c "$out/inputs.sha256"
sha256sum "$out"/{inputs.sha256,workspace/stdout,replay/stdout}
