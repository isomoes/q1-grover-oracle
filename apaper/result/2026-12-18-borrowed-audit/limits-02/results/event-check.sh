    for key in high max oom oom_kill oom_group_kill; do
        grep -qx "$key 0" "$out/resources" || fail "memory event or missing counter: $key"
    done
