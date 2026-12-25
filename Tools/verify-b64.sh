#!/usr/bin/env bash
# Run from a checkout with elan, the pinned Lean toolchain and Python 3.
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
unset PYTHONOPTIMIZE
lake build yuta Yuta KernelTests InductionReview RepresentationReview
bash Tools/verify-compose.sh
for test in Tests/b63.py Tests/b64.py Tests/b64b.py Tests/b64common.py Tests/b64c.py Tests/b64c1.py Tests/b64c2.py Tests/b64d.py Tests/b64ef.py; do
  echo "Running $test"
  python3 "$test"
done
lake env lean -DwarningAsError=true --run Tests/B64C2.lean
