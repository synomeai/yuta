#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
lake build yuta UK4Review UKModelReview
lake env lean -DwarningAsError=true Tests/P0Exchange.lean
python3 Tests/exchange.py
python3 Tests/b61d.py
python3 Tests/b61e.py
python3 Tests/p1.py
