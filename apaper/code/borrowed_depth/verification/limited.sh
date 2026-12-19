#!/usr/bin/env bash
# Usage: bash limited.sh NEW_DIRECTORY WALL_SECONDS LIMIT_MiB COMMAND [ARG...]
# Single-user, fail-closed runner for the CNOT experiments on Linux/cgroup v2.
# A fixed transient unit also excludes overlapping runs from different checkouts.
set -euo pipefail
export LC_ALL=C
unit=q1-cnot-limited

fail() { echo "limited: $*" >&2; exit 125; }

check_space() {
    local path=$1 current bound key
    local total available reserve
    total=$(awk '/^MemTotal:/{print $2}' /proc/meminfo)
    available=$(awk '/^MemAvailable:/{print $2}' /proc/meminfo)
    reserve=$((total / 2))
    (( reserve >= 4*1024*1024 )) || reserve=$((4*1024*1024))
    (( 4*limit*1024 <= total && available >= reserve + limit*1024 )) ||
        fail "insufficient host headroom"
    echo "mem_available_KiB=$available reserve_KiB=$reserve"
    while [[ $path != /sys/fs/cgroup ]]; do
        [[ $path == /sys/fs/cgroup/* ]] || fail "invalid cgroup"
        if [[ -e $path/memory.max ]]; then
            current=$(<"$path/memory.current")
            for key in memory.max memory.high; do
                bound=$(<"$path/$key")
                [[ $bound == max ]] ||
                    (( bound - current >= (limit+1024)*1048576 )) ||
                    fail "insufficient ancestor headroom: $path/$key"
            done
        fi
        path=${path%/*}
    done
}

if [[ ${1:-} == --inside ]]; then
    shift
    out=$1 limit=$2
    shift 2
    group=/sys/fs/cgroup$(awk -F: '$1=="0"{print $3}' /proc/self/cgroup)
    [[ $group == */"$unit.service" ]] || fail "missing transient unit"
    [[ $(<"$group/memory.max") == "$((limit*1048576))" &&
       $(<"$group/memory.high") == "$((limit*3/4*1048576))" &&
       $(<"$group/memory.swap.max") == 0 &&
       $(<"$group/pids.max") == 128 ]] || fail "resource limits not active"
    read -r quota period < "$group/cpu.max"
    [[ $quota == "$period" ]] || fail "missing CPU quota"
    {
        check_space "${group%/*}"
        for key in memory.max memory.high memory.swap.max cpu.max pids.max; do
            echo "$key=$(<"$group/$key")"
        done
        echo "started=$(date -u +%FT%TZ)"
    } > "$out/resources"
    export LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
    ulimit -c 0
    rc=0
    "$@" > "$out/stdout" 2> "$out/stderr" || rc=$?
    {
        echo "finished=$(date -u +%FT%TZ)"
        echo "memory.peak=$(<"$group/memory.peak")"
        cat "$group/memory.events"
        echo "command_exit=$rc"
    } >> "$out/resources"
    # A successful command can have triggered reclaim. Reject that measurement
    # before any driver is allowed to start the next, larger case.
    for key in high max oom oom_kill oom_group_kill; do
        grep -qx "$key 0" "$out/resources" || fail "memory event or missing counter: $key"
    done
    exit "$rc"
fi

(( $# >= 4 )) || fail "expected NEW_DIRECTORY WALL_SECONDS LIMIT_MiB COMMAND [ARG...]"
out=$1 seconds=$2 limit=$3
shift 3
[[ $seconds =~ ^[1-9][0-9]{0,4}$ && $limit =~ ^[1-9][0-9]{0,3}$ ]] &&
    (( seconds <= 10800 && limit >= 128 && limit <= 8192 )) ||
    fail "limits must be 1..10800 seconds, 128..8192 MiB"
mkdir -- "$out" || fail "use a new output directory"
out=$(realpath -- "$out")
printf '%q ' "$seconds" "$limit" "$@" > "$out/command"
printf '\n' >> "$out/command"
rc=0
systemd-run --user --wait --pipe --collect --same-dir --expand-environment=no \
    --unit="$unit" --setenv="PATH=$PATH" \
    -p "MemoryHigh=$((limit*3/4))M" -p "MemoryMax=${limit}M" -p MemorySwapMax=0 \
    -p CPUQuota=100% -p TasksMax=128 -p Nice=10 -p OOMPolicy=kill \
    -p "RuntimeMaxSec=$seconds" -p TimeoutStopSec=5 -p KillMode=control-group \
    /bin/bash "$(realpath -- "$0")" --inside "$out" "$limit" "$@" \
    > "$out/systemd.log" 2>&1 || rc=$?
if (( rc == 0 )) && ! grep -qx 'command_exit=0' "$out/resources"; then
    rc=125
fi
echo "$rc" > "$out/exit"
cat "$out/systemd.log" >&2
if [[ -f $out/resources ]]; then cat "$out/resources" >&2; fi
exit "$rc"
