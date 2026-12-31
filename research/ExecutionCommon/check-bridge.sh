#!/bin/sh
# Run in the same temporary build as the shared release suite.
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
modules StaticRelease StaticReleaseTests DirectAfter DirectAfterTests ResultSub UseSplit UseSplitTests
modules ContextRelease RecursiveRelease InlineRelease Audit Bridge
' "$here/check.sh" "$1" common-step
