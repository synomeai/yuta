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
# Compile the current witness under a separate name for the frozen kernel.
{
  echo "import Yuta.Kernel.OneContext.Walk"
  echo "namespace Shared"
  echo "open UK2 UK3 Param OneContext"
  echo "open M1.Total (yields)"
  echo "variable {D : Fams} {S : Scope}"
  sed -n "/^-- Shared Good witness/,/^-- End shared Good witness/p" "$proofs/../../Yuta/Kernel/Walk.lean"
  echo "end Shared"
} > "$out/GoodWitness.lean"
lean -R "$out" -o "$out/GoodWitness.olean" "$out/GoodWitness.lean"
modules ViaReturn ViaReturnTests
if grep -Eq " = l_(BindingFlow_compile|Fused_(sourceWith|Algebra_(eval|product))|ViaReturn_(rule|appW|lamW|splitW|packW)|Yuta_Memory_Tree)" "$out/ViaReturn.c"; then
  echo "Unexpected reference compilation or erasure in fused use." >&2
  exit 1
fi
if grep -Eq "l_StaticRelease_(layout|auto|admitHead)|l_Arena_Pop_get" "$out/DirectAfter.c" ||
   grep -Eq "l_BindingFlow_birth|l_Fused_Algebra_(eval|product)" "$out/BindingFlow.c"; then
  echo "Unexpected reference computation or instruction check in direct emission." >&2
  exit 1
fi
if grep -Eq "l_(UnifiedRelease_pending|Arena_Pop_get|Arena_Pop_reclaim)" "$out/StaticRelease.c"; then
  echo "Unexpected live-row probe or intermediate reclamation." >&2
  exit 1
fi
grep -q " = l_Arena_Live_release(" "$out/StaticRelease.c"
grep -q " = l_ReadSub_execute(" "$out/StaticRelease.c"' "$here/check.sh" "$1" common-step
