#!/bin/sh
# Reuse the kernel compatibility adapter and existing proof build without
# modifying the common suite. All outputs live in its disposable directory.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
test -n "${1:-}" || { echo 'Pass the built kernel checkout.' >&2; exit 2; }
base=$(sed '/^modules .*WalkReturnTests/ q' "$here/check.sh")
case "$base" in *WalkReturnTests*) ;; *) echo 'Missing WalkReturn build step' >&2; exit 1 ;; esac
sh -c "$base
"'modules ReadSub ReadSubTests StockRoute StockRouteTests
if grep -Eq " = l_(WalkEmit_Return_|Generate_generate|Yuta_Memory_Tree_lower|Fused_Algebra_(eval|args|arms)|Arena_Flow_)" "$out/StockRoute.c"; then
  echo "Unexpected runtime proof or legacy pass" >&2
  exit 1
fi' "$here/check.sh" "$1" common-step
