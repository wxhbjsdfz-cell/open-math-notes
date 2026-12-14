#!/bin/sh
# Only Lean 4.33.1, with standard-library imports.
set -eu
cd "$(dirname "$0")"
case "$(lean --version)" in
    *"version 4.33.1,"*) ;;
    *) echo "Use Lean 4.33.1 as set in lean-toolchain" >&2; exit 1 ;;
esac
case "$#,${1-}" in
    0,|1,--replay) ;;
    *) echo "Usage: sh verify.sh [--replay]" >&2; exit 2 ;;
esac
tmp=$(mktemp -d)
trap 'rm -r "$tmp"' EXIT INT TERM
export LEAN_PATH="$tmp" LEAN_NUM_THREADS=2
modules="Address Depth States Counts Batch"
for m in $modules
do
    cp "$m.lean" "$tmp/"
done
(
    cd "$tmp"
    for m in $modules
    do
        if ! lean -DwarningAsError=true -o "$m.olean" "$m.lean" > "$m.log" 2>&1
        then
            cat "$m.log"
            exit 1
        fi
        cat "$m.log"
    done
    standard() {
        file=$1
        shift
        for name in "$@"
        do
            grep -Fqx "'PPQ.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$file.log"
        done
    }
    standard Address descent unique_path locator
    standard Depth gap depth_bound sharp rigid all_zero maximum
    grep -Fqx "'PPQ.max_rec' depends on axioms: [propext, Quot.sound]" Depth.log
    standard States rules_agree transition move
    standard Counts paths_at_root suffix_count width
    standard Batch Fast.short Fast.cut Fast.raw_letter Fast.result
    grep -Fqx "'PPQ.table' depends on axioms: [propext]" States.log
    grep -Fqx "'PPQ.identities' depends on axioms: [propext]" Counts.log
    grep -Fqx "'PPQ.distinct' depends on axioms: [propext, Quot.sound]" Counts.log
    grep -Fqx "'PPQ.Fast.period_two' depends on axioms: [propext, Quot.sound]" Batch.log
    if [ "$#" -eq 1 ]
    then
        for m in $modules
        do
            leanchecker --fresh -v "$m"
        done
    fi
)
echo "PASS Lean checks"
