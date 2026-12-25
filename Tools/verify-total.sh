#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lake build M1TotalReview
for name in Normalize Conversion Decision Unpack Schema Infer Enumeration TotalTests \
    Declarations Scopes Admission Realize AdmissionTests; do
  result=$(lake env lean -DwarningAsError=true "research/M1/$name.lean") || {
    printf '%s\n' "$result" >&2
    exit 1
  }
  printf '%s\n' "$result"
  if [[ "$result" == *sorryAx* ]]; then exit 1; fi
done
