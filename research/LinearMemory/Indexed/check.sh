#!/bin/sh
set -eu
cd "$(dirname "$0")/../../.."
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
d=research/LinearMemory/Indexed
lake build -q yuta Yuta.Kernel.PlacementPreservation > "$out/build.log" 2>&1 || { cat "$out/build.log"; exit 1; }
python3 "$d/test.py"
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
lake env lean -o "$out/Ownership.olean" research/Ownership.lean
lake env lean -o "$out/Storage.olean" research/Optimization/Storage.lean
lake env lean -o "$out/Routing.olean" research/LinearMemory/Routing.lean
lake env lean "$d/Physical.lean"
