#!/bin/sh
set -eu
cd "$(dirname "$0")/../../.."
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
d=labs/LinearMemory/Indexed
lake build -q yuta Yuta.Ownership_Routing > "$out/build.log" 2>&1 || { cat "$out/build.log"; exit 1; }
python3 "$d/test.py"
lake env lean "Yuta/Lab_LinearMemory_Indexed_Physical.lean"
