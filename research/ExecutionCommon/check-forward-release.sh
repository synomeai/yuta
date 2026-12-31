#!/bin/sh
# Use the same reference-kernel adapter and cleanup as the shared proof suite.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
test -n "${1:-}" || { echo 'Pass the built kernel checkout.' >&2; exit 2; }
base=$(sed '/^modules .*ReadSubTests/ q' "$here/check.sh")
case "$base" in *ReadSubTests*) ;; *) echo 'Missing ReadSub build step' >&2; exit 1 ;; esac
sh -c "$base
"'modules StockRoute StockRouteTests BindingFlow BindingFlowTests BindingRelease BindingReleaseTests
modules ContextRelease ContextReleaseTests
modules RecursiveRelease RecursiveReleaseTests
modules ForwardRelease ForwardReleaseTests
if grep -Eq "l_(RecursiveRelease_|List_reverse|Arena_Pop_get|Arena_Flow_|StockRoute_recover|Fused_Algebra_eval|ReadSub_build|Yuta_Memory_Tree_lower)" "$out/ForwardRelease.c"; then
  echo "Unexpected heap probe or separate derivation in generated code." >&2
  exit 1
fi' "$here/check.sh" "$1" common-step
