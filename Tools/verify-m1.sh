#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lake build M1Review Surface.Link yuta:exe
for f in research/UK2/Acceptance research/M1/{Receiver,Boundary,Controls,Composition} \
    research/M1/{Abstract,Component,ComponentLimits,Simulation,Sharing,Cycles,LinkAgreement,Exchange,Dependence,Partition} \
    Tests/{M1Imports,M1Composition,M1Link}; do
  output=$(lake env lean -DwarningAsError=true "$f.lean") || {
    printf '%s\n' "$output" >&2
    exit 1
  }
  printf '%s\n' "$output"
  if [[ "$output" == *sorryAx* ]]; then exit 1; fi
done
python3 Tests/m1_partition.py
