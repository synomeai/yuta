#!/bin/sh
# Run the shared dependency build in its own temporary directory.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
test -n "${1:-}" || { echo 'Pass the built kernel checkout.' >&2; exit 2; }
# Use exactly the reference Walk adapter and module order of the shared check.
shared=$(sed '/^modules .*WalkReturnTests/ q' "$here/check.sh")
case "$shared" in *WalkReturnTests*) ;; *) echo 'Missing WalkReturn build step' >&2; exit 1 ;; esac
sh -c "$shared
"'modules ReadSub ReadSubTests
if grep -Eq " = l_(WalkEmit_Return_|Generate_generate|Yuta_Memory_Tree_lower|Fused_Algebra_(eval|args|arms)|Arena_Flow_)" "$out/ReadSub.c"; then
  echo "Unexpected runtime proof or legacy pass" >&2
  exit 1
fi' "$here/check.sh" "$1" common-step
