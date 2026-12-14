#!/bin/sh
# Standard Lean only. Compile in an isolated directory and optionally replay.
set -eu
cd "$(dirname "$0")"
case "$(lean --version)" in
    *"version 4.33.1,"*) ;;
    *) echo "Please use Lean 4.33.1 as set in lean-toolchain" >&2; exit 1 ;;
esac
case "$#,${1-}" in
    0,|1,--replay) ;;
    *) echo "Usage: sh verify.sh [--replay]" >&2; exit 2 ;;
esac
tmp=$(mktemp -d)
trap 'rm -r "$tmp"' EXIT INT TERM
export LEAN_PATH="$tmp" LEAN_NUM_THREADS=2
cp History.lean Pattern.lean Profiles.lean Answer.lean Words.lean "$tmp/"
(
    cd "$tmp"
    for module in History Pattern Profiles Answer Words
    do
        if ! lean -DwarningAsError=true -o "$module.olean" "$module.lean" > "$module.log" 2>&1
        then
            cat "$module.log"
            exit 1
        fi
        cat "$module.log"
    done
    for theorem in avoid_insert profile_moves diagonal MO516096
    do
        grep -Fqx "'Barred.$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" Answer.log
    done
    grep -Fqx "'Barred.triangle_T' depends on axioms: [propext, Quot.sound]" Answer.log
    for theorem in column_mem A137550
    do
        grep -Fqx "'Barred.$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" Words.log
    done
    grep -Fqx "'Barred.triangle_C' depends on axioms: [propext, Quot.sound]" Words.log
    if [ "$#" -eq 1 ]
    then
        for module in History Pattern Profiles Answer Words
        do
            leanchecker --fresh -v "$module"
        done
    fi
)
echo "PASS Lean checks"
