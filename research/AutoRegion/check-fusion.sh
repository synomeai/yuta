#!/bin/sh
# Usage: sh research/AutoRegion/check-fusion.sh [--unified]
# Build proof modules against the current strict machine. Keep all stand-alone
# research objects in a temporary directory, outside the regular Lake build.
set -eu
cd "$(dirname "$0")/../.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
case "${1:-}" in
  "") ;;
  --unified) lake build -q yuta ;;
  *) echo "usage: sh research/AutoRegion/check-fusion.sh [--unified]" >&2; exit 2 ;;
esac
lake build -q Yuta.Surface.Runs Yuta.Surface.Observation Yuta.Surface.Closed \
  Yuta.Surface.Parse Yuta.Kernel.OneContext.Rules Yuta.Kernel.OneContext.Consumption
export LEAN_PATH="$tmp:$PWD/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}"
for src in Ownership Optimization/Storage LinearMemory/Routing LinearMemory/Regions \
  AutoRegion/AuthorityCore; do
  lean -o "$tmp/${src##*/}.olean" "research/$src.lean"
done
dir=research/AutoRegion
for mod in Optimize MachineConsumption Inference Freshness SourceRule Cut TreeShape \
  Fusion FusionCost Cross CrossCost Chain Deforest Spine DeforestCost Branch Unified \
  UnifiedCost Extract Sound Safety LastUse ReadEnd Authority Isolation TailDPS; do
  lean -DwarningAsError=true -R "$dir" -o "$tmp/$mod.olean" "$dir/$mod.lean"
done
if [ "${1:-}" = --unified ]; then
  AUTO_REGION_BUILD="$tmp" python3 -B "$dir/fusion_tests.py" --unified
fi
