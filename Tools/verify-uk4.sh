#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
bash Tools/verify-uk35.sh
lake build UK4Review
for file in research/UK4/*.lean; do
  result=$(lake env lean -DwarningAsError=true "$file") || {
    printf '%s\n' "$result" >&2
    exit 1
  }
  printf '%s\n' "$result"
  if [[ "$result" == *sorryAx* ]]; then exit 1; fi
done
