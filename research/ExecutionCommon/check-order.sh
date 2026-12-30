#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."
lake build -q Yuta.Surface.Runs Yuta.Kernel.OneContext.Consumption
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$PWD/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}"
lean -o "$out/Ownership.olean" research/Ownership.lean
cd research/ExecutionCommon
for f in CheckedRights FrameIssue SeqIssue SeqIssueTests; do
  lean -DwarningAsError=true -o "$out/$f.olean" "$f.lean"
done
