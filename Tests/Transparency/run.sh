#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."
dir=Tests/Transparency
set --
for f in Yuta/Surface_Transparency_*.lean $(find "$dir" -name "*.lean" | sort); do
  m=$(printf "%s" "$f" | tr / .)
  set -- "$@" "${m%.lean}"
done
lake build "$@" yuta
# Re-run the local files to audit the current axioms even on a cache hit.
log=$(mktemp)
trap 'rm -f "$log"' EXIT
export LEAN_PATH="$PWD/.lake/build/lib/lean"
for f in Yuta/Surface_Transparency_*.lean $(find "$dir" -name "*.lean" | sort); do
  lean "$f" >"$log" || { cat "$log"; exit 1; }
  cat "$log"
  if grep -E 'sorry|admit|axioms:' "$log" | grep -vE 'depends on axioms: \[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\]$'; then exit 1; fi
done
echo "CLI smoke tests"
.lake/build/bin/yuta "$dir/Match.yuta"
.lake/build/bin/yuta "$dir/Higher.yuta"
test "$(.lake/build/bin/yuta "$dir/Higher.yuta" -- Demo.works)" = A
.lake/build/bin/yuta "$dir/Fold.yuta"
test "$(.lake/build/bin/yuta "$dir/Fold.yuta" -- Demo.works)" = A
