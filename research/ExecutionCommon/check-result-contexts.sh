#!/bin/sh
# Supply LEAN_PATH through UseSplit for the frozen kernel (same order as
# check-bridge.sh). The current Dependencies module must already be built.
# Check the current consumer separately, then replay the very same closure
# definitions and proofs with the execution witnesses. Only temporary build products.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
cd "$here/../.."
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:${LEAN_PATH:?Supply reference kernel and dependencies through UseSplit}"
for mod in UseSplit ResultComposition; do
  lean -R "$here" -o "$out/$mod.olean" "$here/$mod.lean"
done
LEAN_PATH="$PWD/.lake/build/lib/lean" lean "$here/ContextClosure.lean"
{
  echo 'import ResultComposition'
  sed '/^import /d' Yuta/Kernel/Minimality.lean
  echo 'namespace UK3'
  echo 'open UK2'
  sed -n '/^def footprint :/,/^$/p' Yuta/Kernel/Support.lean
  echo 'end UK3'
  echo 'namespace Param'
  echo 'open UK2 UK3'
  sed -n -e '/^@\[specialize\] private def selectCtx /,/^$/p' \
    -e '/^private def fromOffset :/,/^theorem dependencies_length/{ /^theorem dependencies_length/!p; }' \
    Yuta/Kernel/ContextStrengthening.lean
  echo 'end Param'
  sed '/^import /d; /^-- Current kernel only/,$d' "$here/ContextClosure.lean"
  echo 'end ContextClosure'
  sed '/^import /d' "$here/ResultContexts.lean"
# This replay targets the reference checkout's original namespaces.
} | sed -e 's/Yuta\.Term/UK2/g' -e 's/Yuta\.Metatheory/UK3/g' -e 's/Yuta\.Typing/Param/g' | lean --stdin
