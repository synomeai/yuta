#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
lake build yuta-old yuta-gen UK35Review UK4Review UKModelReview
lake env lean -DwarningAsError=true Tests/P0Exchange.lean
lake env lean -DwarningAsError=true Tests/UKBoundary.lean
python3 Tests/boundary.py
python3 Tests/exchange.py
python3 Tests/b61d.py
python3 Tests/b61e.py
python3 Tests/p1.py
python3 Tests/library.py
python3 Tests/b64b.py
python3 Tests/b64c1.py
python3 Tests/b64c2.py
python3 Tests/b31_cli.py
