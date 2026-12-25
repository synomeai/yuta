#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
bash Tools/verify-uk2.sh
lake build UK3Review
for unit in Substitution Typed Check Iota Scope Action Judgment Resources Connection Transport Spine Subject Signature Linear Spending Conservation Budget IotaUsage Parallel Meaning Inversion Reduction Unique Observation Expansion GlobalProof FamilyClean Translation ClosedEvaluation Principal Fuel ArmCosts Machine Termination ResourceSteps Dynamic NormalForm Execution TotalArms TotalPrograms Certificate Tests; do
  result=$(lake env lean -DwarningAsError=true "research/UK3/$unit.lean") || {
    printf '%s\n' "$result" >&2
    exit 1
  }
  printf '%s\n' "$result"
  if [[ "$result" == *sorryAx* ]]; then exit 1; fi
done
