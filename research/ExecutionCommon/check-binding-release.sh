#!/bin/sh
# Use the same reference-kernel adapter and cleanup as the shared proof suite.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
test -n "${1:-}" || { echo 'Pass the built kernel checkout.' >&2; exit 2; }
base=$(sed '/^modules .*ReadSubTests/ q' "$here/check.sh")
case "$base" in *ReadSubTests*) ;; *) echo 'Missing ReadSub build step' >&2; exit 1 ;; esac
sh -c "$base
"'modules StockRoute StockRouteTests BindingFlow BindingFlowTests BindingRelease BindingReleaseTests
if grep -Eq " = l_(StockRoute_(recover|automatic|above)|Arena_Flow_|Fused_Algebra_eval|Yuta_Memory_Tree_lower)" "$out/BindingRelease.c"; then
  echo "Unexpected runtime recovery or reference traversal." >&2
  exit 1
fi' "$here/check.sh" "$1" common-step
