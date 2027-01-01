#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."
src=labs/NativeCell
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -R Yuta lakefile.toml lake-manifest.json lean-toolchain "$tmp/"
mkdir -p "$tmp/labs"
cp -R "$src" "$tmp/labs/"
cd "$tmp"
lake build Yuta.Ownership_IssuedRun:c >build.log 2>&1 || { tail -60 build.log; exit 1; }
export LEAN_PATH="$tmp/.lake/build/lib/lean"
mkdir -p "$LEAN_PATH/Yuta"
lean -DwarningAsError=true -o "$LEAN_PATH/Yuta/Lab_NativeCell_Graph.olean" -c graph.c "Yuta/Lab_NativeCell_Graph.lean"
lean -DwarningAsError=true -c main.c "Yuta/Lab_NativeCell_Issued.lean"
test "$(grep -c ' = .*IssuedRun_execute' main.c)" -eq 1
if grep -Eq "Native_(cells|tickets|History|observed)" graph.c; then exit 1; fi
prefix=$(lean --print-prefix)
# Use the installed Lean source for the probe's per-pop version of shrink.
lean -R "$prefix/src/lean" -c basic.c "$prefix/src/lean/Init/Data/Array/Basic.lean"
awk '/^LEAN_EXPORT .*__Array_shrink_loop___redArg\(.*\)\{$/ {printing=1}
     /^LEAN_EXPORT .* l_Array_shrink___redArg___boxed\(.*\)\{$/ {exit}
     printing' basic.c | sed 's/lean_array_pop(/observed_pop(/g; s/l_Array_shrink___redArg/observed_trim/g; s/l___private_Init_Data_Array_Basic_/probe_/g' > shrink.inc
test "$(grep -c ' = observed_pop(' shrink.inc)" -eq 1
# Redirect only the generated test copy, leaving Lean's inline definitions intact.
closure=.lake/build/ir/Yuta/Ownership_JointClosure.c
{
  echo '#include <lean/lean.h>'
  echo 'lean_object *native_ctor(unsigned,unsigned,unsigned);'
  echo 'void native_retag(lean_object *,uint8_t);'
  sed 's/lean_alloc_ctor(/native_ctor(/g;s/lean_ctor_set_tag(/native_retag(/g' "$closure"
} > joint.c
export INC="$prefix/include"
find .lake/build/ir/Yuta -name '*.c' -print0 | xargs -0 -P 3 -n 1 sh -c '
  unit="$0"
  case "$0" in
    */Ownership_JointClosure.c) unit=joint.c ;;
    */Ownership_DirectWork.c) set -- -Dlean_array_push=native_push ;;
    */Ownership_IssuedRun.c) set -- -Dl_Array_shrink___redArg=native_bulk ;;
  esac
  clang -O1 -I"$INC" "$@" -c "$unit" -o "$0.o"'
find .lake/build/ir/Yuta -name '*.c.o' > objects
clang -O1 -I"$INC" -Dl_Array_shrink___redArg=native_shrink -c main.c -o main.o
clang -O1 -I"$INC" -L"$prefix/lib/lean" -Wl,-rpath,"$prefix/lib/lean" \
  -I. graph.c main.o "$src/issued.c" @objects -lleanshared -o run
./run
