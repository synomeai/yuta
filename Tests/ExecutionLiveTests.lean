import Yuta.Ownership_ExecutionLive
import Tests.ExecutionFlowTests

namespace Arena.Live.Tests
open Yuta.Term Yuta.Memory Generate Generate.Tests Arena.Tests Arena.Flow.Tests

def bothRuns (k : Surface.Kernel) (t ty : Expr) (passes := 1) := do
  let (old,v) ← Flow.execute k t ty 8192 passes
  let (s,u) ← Live.execute k t ty 8192 passes
  return (old.next,old.rows.map Prod.fst,s.rows.map Prod.fst,v,u)

def tyN := Expr.sigma linear linear nty nty
def runs (n : Nat) := natD.bind fun k => bothRuns k (.pack tyN (foldN n) z) tyN

def stale := Expr.pack tyN
  (.split (.pack (.sigma linear .index nty A) z U) nty
    (.elim "N" [[],[true]] (.lam .many .index nty nty)
      [z,.lam .once .index nty (.lam .once linear nty (.var 0))] (.var 1))) z

-- Row 2 still mentions row 1. Only rows 4, 3 and 0 can be read.
#guard natD.bind (fun k => bothRuns k stale tyN 0) ==
  some (5,[4,3,2,1,0],[4,3,2,0],.ptr 4,.ptr 4)
#guard Id.run do
  let some k := natD | return false
  let some (s,.ptr 4) := Live.execute k stale tyN 128 0 | return false
  let [(4,.pair,fs),(3,.node _ 0,[]),(2,.pair,old),(0,.node _ 0,[])] := s.rows | return false
  return Model.vals fs == [.ptr 3,.ptr 0] && Model.vals old == [.ptr 1]

#guard [0,1,2,5,16,32].all fun n => Id.run do
  let some (num,before,after,v,u) := runs n | return false
  return num == 3*n+4 && before.length == after.length + n && v == u

#guard mixedK.bind (fun k => bothRuns k (mix 2) mixTy) ==
  some (11,[10,9,8,7,6,5,3,2,0],[10,9,8,7,6,5,0],.ptr 10,.ptr 10)
-- The real rule retains the first Bit for the continuation.
#guard Id.run do
  let some k := bitD | return false
  let some (s,.ptr 3) := Live.execute k aliasTerm pair 128 | return false
  let [(3,.pair,fs),(2,.node _ 1,[]),(0,.node _ 0,[])] := s.rows | return false
  return Model.vals fs == [.ptr 0,.ptr 2]

#guard Id.run do
  let some k := mixedK | return false
  let some (s,.ptr 10) := Live.execute k (mix 2) mixTy 1024 | return false
  let some (.pair,fs) := Pop.get s.rows 10 | return false
  let some (.node _ 0,[]) := Pop.get s.rows 9 | return false
  let some (.node _ 0,[]) := Pop.get s.rows 0 | return false
  return Model.vals fs == [.ptr 9,.ptr 0] && (Pop.get s.rows 4).isNone


#guard Id.run do
  let some k := bitD | return false
  let t := usingBit (.pi .once .index A bit) (.lam .once .index A (.var 2))
  let some (s,.ptr 2) := Live.execute k t (.pi .once .index A bit) 64 | return false
  let [(2,.fn ..,fs),(0,.node _ 0,[])] := s.rows | return false
  return fs == [⟨reuse,.ptr 0⟩]

#guard modes.all fun m => Id.run do
  let some (s,.ptr 0) := Live.execute d (pairV m) (pairTy m) 32 | return false
  let [(0,.pair,fs)] := s.rows | return false
  return fs == (if m.live then [⟨m,.unit⟩] else []) ++ [⟨linear,.unit⟩]

#guard (Live.execute d (.lam .once linear A U) (.pi .once linear A A) 16).isNone
#guard (Live.execute d U A 0).isNone
end Arena.Live.Tests
