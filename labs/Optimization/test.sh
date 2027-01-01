#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."
d=labs/Optimization
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
lake build -q Yuta.Ownership_Storage Yuta.Surface_Optimize Tests.Host.Fast Yuta.Surface_Closed Yuta.Surface_Print yuta
y=.lake/build/bin/yuta
derive() {
  lake env lean --run "Yuta/Lab_Optimization_Derive.lean" "$d/Fusion.yuta" "$1" "$2" > "$tmp/$1.yuta"
  "$y" "$tmp/$1.yuta"
}
lake env lean "Tests/Lab_Optimization_Table.lean"
derive before auto
derive other fuse
derive copyBits auto
for name in before other copyBits; do
  for x in Nil 'Cons(On,Nil)' 'Cons(Off,Cons(On,Nil))'; do
    "$y" "$tmp/$name.yuta" -- "$name" "$x" > "$tmp/a"
    "$y" "$tmp/$name.yuta" -- "${name}Fast" "$x" > "$tmp/b"
    cmp "$tmp/a" "$tmp/b"
  done
done
if lake env lean --run "Yuta/Lab_Optimization_Derive.lean" "$d/Fusion.yuta" before rightUnit > "$tmp/out" 2>&1; then exit 1; fi
grep 'left side does not match' "$tmp/out"
sed 's/flip(clear(x))/clear(flip(x))/' "$tmp/before.yuta" > "$tmp/bad.yuta"
if "$y" "$tmp/bad.yuta" > "$tmp/error" 2>&1; then exit 1; fi
grep 'type mismatch' "$tmp/error"
sed 's/before(xs: List\[Bit\]): List\[Bit\] { map(flip,map(clear,xs)) }/before(x: List[Bit]): List[Bit] { map(flip,map(clear,x)) }/' "$d/Fusion.yuta" > "$tmp/capture.yuta"
if lake env lean --run "Yuta/Lab_Optimization_Derive.lean" "$tmp/capture.yuta" before fuse > "$tmp/out" 2>&1; then exit 1; fi
grep 'capture' "$tmp/out"
for name in before copyBits; do
  lake env lean --run "Yuta/Lab_Optimization_Bench.lean" "$tmp/$name.yuta" "$name"
done
