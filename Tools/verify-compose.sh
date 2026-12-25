#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
lean --version
lake build JointEliminationReview AutomaticErasureReview CompositionSafetyReview
for source in research/B64Compose/*.lean; do
  lake env lean -DwarningAsError=true "$source"
done
