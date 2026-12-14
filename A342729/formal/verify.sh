#!/bin/sh
# Requires only the Lean distribution specified by lean-toolchain.
set -eu
cd "$(dirname "$0")"
case "$(lean --version)" in
    *"version 4.33.1,"*) ;;
    *) echo "Please use the version in lean-toolchain" >&2; exit 1 ;;
esac
tmp=$(mktemp -d)
trap 'rm -r "$tmp"' EXIT INT TERM
if ! lean -DwarningAsError=true -o "$tmp/SelfNumbers.olean" SelfNumbers.lean > "$tmp/log" 2>&1; then
    cat "$tmp/log"
    exit 1
fi
cat "$tmp/log"
for theorem in classification exact_count discrepancy density equiv_self A342729; do
    grep -Fqx "'SelfNumbers.$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" "$tmp/log"
done
if [ "$#" -gt 0 ]; then
    if [ "$1" != "--replay" ] || [ "$#" -ne 1 ]; then
        echo "Usage: sh verify.sh [--replay]" >&2
        exit 2
    fi
    LEAN_PATH="$tmp" LEAN_NUM_THREADS=2 leanchecker --fresh -v SelfNumbers
fi
echo "PASS Lean checks"
