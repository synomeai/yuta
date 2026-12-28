#!/bin/sh
# Run from the checkout root. Only the temporary module tree shadows Reread.
set -eu
export LEAN_NUM_THREADS=1
lake build Tests.SourceGaps Tests.SourceSearch Tests.OneReread
lib="$PWD/.lake/build/lib/lean"
export LEAN_PATH="$lib"
testfile=research/scripts/meaning-reread/Unsure.lean
lean -j1 research/scripts/meaning-reread/GapUnsure.lean
lean -j1 --run "$testfile" 64

off=$(mktemp -d "$PWD/.lake/unsure-off.XXXXXX")
trap 'rm -rf "$off"' EXIT
mkdir -p "$off/Yuta/Surface"
# Lean resolves an entire package from its first search root.
for f in "$lib"/Yuta/* "$lib"/Yuta/Surface/*; do
  case "$f" in
    */Yuta/Surface|*/Yuta/Surface/Reread.*) continue ;;
  esac
  ln -s "$f" "$off/${f#"$lib"/}"
done
file=Yuta/Surface/Reread.lean
test "$(grep -c 'unsure := true' "$file")" = 1
sed 's/unsure := true/unsure := false/' "$file" > "$off/$file"
lean -j1 -R "$off" -o "$off/Yuta/Surface/Reread.olean" "$off/$file"
export LEAN_PATH="$off:$lib"
lean -j1 research/scripts/meaning-reread/GapUnsure.lean
lean -j1 --run "$testfile" 64 off
