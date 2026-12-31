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
modules InlineRelease InlineReleaseTests
{
  echo "import InlineRelease"
  echo "namespace OneContext"
  echo "open UK2 UK3 YutaUsage"
  sed -n "/^theorem routeOnce /,/^$/p" "$proofs/../../Yuta/Kernel/UseSplit.lean"
  echo "end OneContext"
} > "$out/TicketRoute.lean"
lean -R "$out" -o "$out/TicketRoute.olean" "$out/TicketRoute.lean"
modules TicketSplit TicketContext TicketContextTests
' "$here/check.sh" "$1" common-step
