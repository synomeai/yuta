#!/bin/sh
# Build both sets of prerequisites in the shared suite's temporary directory.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
test -n "${1:-}" || { echo 'Pass the built kernel checkout.' >&2; exit 2; }
base=$(sed -e '/^modules .*ReadSubTests/ q' \
  -e 's/^if \[ "\$suite" = all \] || \[ "\$suite" = paid-code .*then$/if true; then/' \
  -e 's/^if \[ "\$suite" = all \]; then check_release; fi/check_release/' "$here/check.sh")
case "$base" in *ReadSubTests*) ;; *) echo 'Missing ReadSub build step' >&2; exit 1 ;; esac
sh -c "$base
"'modules StockRoute StockRouteTests BindingFlow BindingFlowTests BindingRelease BindingReleaseTests
modules UnifiedRelease UnifiedReleaseTests ScopeProjection ScopeProjectionTests
if grep -Eq "l_(OneContext_WalkWith_Target_product|UnifiedRelease_Source_(machine|need))" "$out/UnifiedRelease.c" "$out/BindingFlow.c"; then
  echo "Unexpected duplicate target or proof projection in the executable path." >&2
  exit 1
fi
if grep -Eq " = l_(StockRoute_recover|Arena_Flow_|Fused_Algebra_eval|Yuta_Memory_Tree_lower|ReadSub_build|LocalRelease_compileLocal)" "$out/UnifiedRelease.c"; then
  echo "Unexpected second pass or reference traversal." >&2
  exit 1
fi' "$here/check.sh" "$1" common-step
