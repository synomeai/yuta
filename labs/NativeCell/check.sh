#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."
src=labs/NativeCell
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
mkdir -p "$tmp/Yuta"
lean -o "$tmp/Yuta/Ownership_Ownership.olean" -c "$tmp/ownership.c" Yuta/Ownership_Ownership.lean
lean -DwarningAsError=true -o "$tmp/Yuta/Lab_NativeCell_Replay.olean" "Yuta/Lab_NativeCell_Replay.lean"
lean -DwarningAsError=true -c "$tmp/generated.c" "Yuta/Lab_NativeCell_Probe.lean"
prefix=$(lean --print-prefix)
clang -I"$prefix/include" -L"$prefix/lib/lean" -Wl,-rpath,"$prefix/lib/lean" \
  -O2 -o "$tmp/run" "$tmp/generated.c" "$tmp/ownership.c" "$src/probe.c" -lleanshared
"$tmp/run" > "$tmp/sample"
read -r p g v a b d < "$tmp/sample"
printf 'Cell %s generation %s value %s RC %s -> %s -> %s -> reclaimed\n' "$p" "$g" "$v" "$a" "$b" "$d"
cat > "$tmp/Observed.lean" <<LEAN
import Yuta.Lab_NativeCell_Replay
open Research.Ownership Research.Ownership.NativeCell
def observed : List Event := [.make $g $v $a, .retain $b, .drop $d, .reclaimed]
theorem checked : ∃ h a, Projects $p h a observed empty noneHeld ∧
    Trace empty noneHeld h a ∧ Valid h a noneHeld ∧
    (h $p).value = none ∧ a $p = none ∧ (h $p).gen = 1 :=
  sound (es := observed) (p := $p) (g := 0) (rc := 0) (by decide) initial (by simp [Fits,empty,noneHeld])
#print axioms checked
LEAN
lean -DwarningAsError=true "$tmp/Observed.lean"
