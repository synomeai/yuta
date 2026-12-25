#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
lake build yuta yuta-gen UK3Review UK4Review
lake exe testExchange
lake env lean -DwarningAsError=true Tests/P0Exchange.lean
python3 Tests/exchange.py
python3 Tests/b45_compare.py
python3 Tests/b61d.py
python3 Tests/b61e.py
bash Tools/verify-b64.sh
python3 Tests/b63.py --vm
