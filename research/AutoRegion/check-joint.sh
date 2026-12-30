#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."
lake build -q Yuta.Kernel.OneContext.Consumption Yuta.Kernel.OneContext.Dependencies Yuta.Surface.Runs
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:${LEAN_PATH:-}"
for name in Ownership Optimization/Storage LinearMemory/Regions LinearMemory/Routing \
  AutoRegion/AuthorityCore AutoRegion/IssuedMemory AutoRegion/ContextMemory \
  AutoRegion/TransportMemory AutoRegion/RuleMemory AutoRegion/IssuedMemoryTests AutoRegion/JointRuns \
  AutoRegion/JointOwnership AutoRegion/JointUse AutoRegion/JointRelease \
  AutoRegion/JointShared AutoRegion/JointTests
do
  lake env lean -DwarningAsError=true -o "$out/${name##*/}.olean" "research/$name.lean"
done
