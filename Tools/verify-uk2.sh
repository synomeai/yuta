#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
lake build KernelCandidateReview UK2Review UK25Review
for unit in Hypothesis Syntax Embedding Binder Check Bridge Tests Mixed Derive Acceptance Request Normalization Simulation Preserve GeneralTests Boundary EndToEnd; do
  result=$(lake env lean -DwarningAsError=true "research/UK2/$unit.lean") || {
    printf '%s\n' "$result" >&2
    exit 1
  }
  printf '%s\n' "$result"
  if [[ "$result" == *sorryAx* ]]; then exit 1; fi
done
lake env lean -DwarningAsError=true --run research/UK2/VerifyIdentity.lean Examples/UK2/Trail.yuta
for unit in Flow Projection Ownership Tests; do
  result=$(lake env lean -DwarningAsError=true "research/UK25/$unit.lean") || {
    printf '%s\n' "$result" >&2
    exit 1
  }
  printf '%s\n' "$result"
  if [[ "$result" == *sorryAx* ]]; then exit 1; fi
done
