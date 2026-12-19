# Source from the experiment entry points after validating their arguments.
# The solver sees the original names; the evidence includes cgroup counters
# for each stage. No second stage starts after a failed or throttled check.
mkdir -- "$out"
mkdir -- "$out/limits"
suffix=jsonl

stage() {
    local name=$1 limit=$2 rc=0 dir="$out/limits/$1"
    shift 2
    bash "$root/verification/limited.sh" "$dir" "$((limit+15))" 2048 \
        timeout -k 5 "$limit" "$@" || rc=$?
    echo "$rc" > "$out/$name.exit"
    if [[ -f $dir/stdout ]]; then cp "$dir/stdout" "$out/$name.${suffix:-jsonl}"; fi
    if [[ -f $dir/stderr ]]; then cp "$dir/stderr" "$out/$name.stderr"; fi
    if (( rc != 0 )) || [[ ! -s $dir/stdout || ! -f $dir/stderr || -s $dir/stderr ]] ||
            ! grep -qx 'high 0' "$dir/resources"; then
        echo "stopped at $name (status $rc); retained $out" >&2
        return 1
    fi
}
