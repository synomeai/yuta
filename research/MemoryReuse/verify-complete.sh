#!/bin/bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
lake build Yuta.Surface.Memory
export LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}"
for name in Fundamental LinkedOwnership LinkExamples PrivateReach Transfer TransferLimits Store InPlace ReuseLimits RecycleVM Overwrite FundamentalLimits FusedRun ReuseExample SizedStore SizedVM Renew Scan Detect GenericCases GeneralLimits AutoExamples Complete Components Miss TypedMiss CompleteCases Audit; do
  lake env lean -DwarningAsError=true --root="$here" -o "$tmp/$name.olean" "$here/$name.lean" | tee "$tmp/log"
  if grep -q 'sorryAx' "$tmp/log"; then exit 1; fi
done
