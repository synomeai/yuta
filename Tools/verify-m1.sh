#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lake build M1Review
for f in research/UK2/Acceptance research/M1/{Receiver,Boundary,Controls} Tests/M1Imports; do
  output=$(lake env lean -DwarningAsError=true "$f.lean") || {
    printf '%s\n' "$output" >&2
    exit 1
  }
  printf '%s\n' "$output"
  if [[ "$output" == *sorryAx* ]]; then exit 1; fi
done
