import Residual
import ArenaTests

namespace Residual.Tests
open UK2 Yuta.Memory Generate.Tests Arena.Tests

def expr (m : YutaUsage.Grant) (body ty : Expr) :=
  Expr.split (.pack (.sigma m .index bit A) (.intro "Bit" 0 []) U) ty body

def fresh := Expr.pack pair (.intro "Bit" 0 []) (.intro "Bit" 1 [])
def duplicate := Expr.pack pair (.var 1) (.var 1)
def count (t ty : Expr) (fuel := 1) := do
  let k ← bitD
  let r ← Residual.compile k t ty fuel
  stats (some r.lower.program)

def boxed := Expr.sigma linear linear pair bit
def nested := Expr.pack boxed (expr reuse fresh pair) (.intro "Bit" 0 [])
def discard := Expr.app (.lam .once reuse bit fresh) (.intro "Bit" 0 [])
def captured := expr reuse (.lam .once .index A (.var 2)) (.pi .once .index A bit)
-- The old example, unchanged interpreter. The result is built directly.
#guard count (expr reuse fresh pair) pair 0 == some (5,5,[4,3,2,0],.ptr 4)
#guard count (expr reuse fresh pair) pair == some (3,3,[2,1,0],.ptr 2)
#guard count (expr reuse fresh pair) pair == count fresh pair 0
#guard count discard pair == count fresh pair 0

-- Linear forwarding and a zero-use reusable field. A read reusable field
-- stays bound even when this particular body uses it only once.
#guard count (expr linear (.var 1) bit) bit == some (1,1,[0],.ptr 0)
#guard count (expr reuse (.var 1) bit) bit == some (2,1,[0],.ptr 0)
#guard (count (expr linear fresh pair) pair).isNone
#guard (count (expr linear duplicate pair) pair).isNone
#guard count captured (.pi .once .index A bit) == some (3,3,[2,0],.ptr 2)
#guard Id.run do
  let some k := bitD | return false
  let some r := Residual.compile k (expr reuse duplicate pair) pair 3 | return false
  let some (s,.ptr 2) := Arena.Pop.evaluate r.lower.program 64 | return false
  let [(2,.pair,fs),(0,.node _ 0,[])] := s.rows | return false
  return Model.vals fs == [.ptr 0,.ptr 0]

-- Nested below an outer constructor and two consecutive eliminations.
#guard count nested boxed 0 == some (7,7,[6,5,4,3,2,1,0],.ptr 6)
#guard count nested boxed == some (5,5,[4,3,2,1,0],.ptr 4)
#guard count (expr reuse (expr reuse fresh pair) pair) pair 1 == some (5,5,[4,3,2,0],.ptr 4)
#guard count (expr reuse (expr reuse fresh pair) pair) pair 2 == count fresh pair 0
#guard Id.run do
  let some k := natD | return false
  let some r := Residual.compile k (foldN 16) nty 2 | return false
  let some (s,.ptr i) := Arena.Pop.evaluate r.lower.program 4096 | return false
  let [(j,.node _ 0,[])] := s.rows | return false
  return i == j

#guard modes.all fun m =>
  let v := Expr.split (pairV m) A (.var 0)
  (Residual.compile d v A).isSome == (Generate.generate d v A).isSome

end Residual.Tests
