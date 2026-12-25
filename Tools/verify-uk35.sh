#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
bash Tools/verify-uk3.sh
lake build UK35Review
lake env lean -DwarningAsError=true --run Tests/B60.lean
for file in research/UK35/*.lean; do
  result=$(lake env lean -DwarningAsError=true "$file") || {
    printf '%s\n' "$result" >&2
    exit 1
  }
  printf '%s\n' "$result"
  if [[ "$result" == *sorryAx* ]]; then exit 1; fi
done
