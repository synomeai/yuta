#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
dir=research/LinearMemory
lake build -q yuta Yuta.Surface.Closed Yuta.Surface.Parse Yuta.Kernel.PlacementPreservation > "$out/build.log" 2>&1 || { cat "$out/build.log"; exit 1; }
sed 's/observe(reuse/observe(once/' "$dir/Alias.yuta" > "$out/Alias.yuta"
if .lake/build/bin/yuta "$out/Alias.yuta" > "$out/error" 2>&1; then
  echo "duplicate once use unexpectedly accepted" >&2
  exit 1
fi
grep -q 'observe does not use every value as declared' "$out/error"
lake env lean -o "$out/Ownership.olean" research/Ownership.lean
lake env lean -o "$out/Storage.olean" research/Optimization/Storage.lean
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
lake env lean -o "$out/Routing.olean" "$dir/Routing.lean"
lake env lean "$dir/Regions.lean"
lake env lean --run "$dir/Lower.lean" "$dir/Alias.yuta" "$out/generated.h"
for b in Off On; do
  .lake/build/bin/yuta run "$dir/Alias.yuta" -- observe "Box($b)"
  .lake/build/bin/yuta run "$dir/Alias.yuta" -- fresh "$b"
done > "$out/expected"
cc -std=c11 ${CFLAGS:-} -O2 -Wall -Wextra -Werror -I"$out" "$dir/probe.c" -o "$out/probe"
"$out/probe" > "$out/actual"
diff -u "$out/expected" "$out/actual"
cat "$out/generated.h" "$out/actual"
