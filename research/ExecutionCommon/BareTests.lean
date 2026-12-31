import Bare
import TransferTests

namespace Arena.Bare.Tests
open UK2 Yuta.Memory Generate Generate.Tests Arena.Tests Arena.Flow.Tests Arena.Live.Tests Arena.Transfer.Tests

def compare (dk : Option Surface.Kernel) (x ty : Expr) (passes := 0) := do
  let k ← dk
  let r ← Residual.compile k x ty passes
  let (s,v) ← Transfer.execute k x ty 8192 passes
  let (t,u) ← Bare.execute k x ty 8192 passes
  return (boundary r.lower.program,s.rows.map Prod.fst,t.rows.map Prod.fst,v,u)
def higherReuse := twice (.pi .many reuse bit bit)
  (.lam .many reuse bit (.var 0)) (.app (.var 1) off)

-- k is program-wide. Repeated copies do not change it.
#guard compare bitD twiceSplit pair ==
  some (some 2,[5,4,3,1,0],[5,4,3,1,0],.ptr 5,.ptr 5)
#guard compare bitD twiceCall pair ==
  some (some 1,[4,3,2,0],[4,3,2,0],.ptr 4,.ptr 4)
#guard compare bitD oneCall pair ==
  some (some 0,[5,4,2],[5,4,2],.ptr 5,.ptr 5)
#guard compare natD stale tyN ==
  some (some 0,[4,3,0],[4,3,0],.ptr 4,.ptr 4)
#guard compare bitD higherReuse pair ==
  some (none,[4,3,2,0],[4,3,2,0],.ptr 4,.ptr 4)

-- Conservative retention, then the existing simplification avoids
-- allocating the unused value altogether.
#guard compare bitD unused pair 0 ==
  some (some 1,[4,3,2],[4,3,2,0],.ptr 4,.ptr 4)
#guard compare bitD unused pair 1 ==
  some (some 0,[2,1,0],[2,1,0],.ptr 2,.ptr 2)

#guard [0,1,2,5,16,32].all fun n => Id.run do
  let some (some 0,old,rows,v,u) := compare natD (.pack tyN (foldN n) z) tyN 1 | return false
  return rows == old && rows == [3*n+3,3*n+2,0] && v == u
#guard [0,1,2,5,16,32].all fun n => Id.run do
  let some (some 1,old,rows,v,u) := compare mixedK (mix n) mixTy 1 | return false
  return rows == old && rows == [3*n+4,3*n+3,0] && v == u

def readsBoth (x : Expr) (tag : Nat) := Id.run do
  let some k := bitD | return false
  let some (s,.ptr i) := Bare.execute k x pair 256 0 | return false
  let some (.pair,fs) := Pop.get s.rows i | return false
  let [.ptr l,.ptr r] := Model.vals fs | return false
  return [l,r].all fun j => match Pop.get s.rows j with
    | some (.node _ t,[]) => t == tag
    | _ => false

#guard readsBoth twiceCall 0
#guard readsBoth twiceSplit 1
#guard readsBoth unused 1

#guard readsBoth twiceCapture 0

-- The real rule retains the first Bit for the continuation.
#guard Id.run do
  let some k := bitD | return false
  let some (s,.ptr 3) := Bare.execute k aliasTerm pair 128 | return false
  let [(3,.pair,fs),(2,.node _ 1,[]),(0,.node _ 0,[])] := s.rows | return false
  return Model.vals fs == [.ptr 0,.ptr 2]

#guard Id.run do
  let some k := bitD | return false
  let t := usingBit (.pi .once .index A bit) (.lam .once .index A (.var 2))
  let some (s,.ptr 2) := Bare.execute k t (.pi .once .index A bit) 64 | return false
  let [(2,.fn ..,fs),(0,.node _ 0,[])] := s.rows | return false
  return fs == [⟨reuse,.ptr 0⟩]

#guard modes.all fun m => Id.run do
  let some (s,.ptr 0) := Bare.execute d (pairV m) (pairTy m) 32 | return false
  let [(0,.pair,fs)] := s.rows | return false
  return fs == (if m.live then [⟨m,.unit⟩] else []) ++ [⟨linear,.unit⟩]

#guard (Bare.execute d (.lam .once linear A U) (.pi .once linear A A) 16).isNone
#guard (Bare.execute d U A 0).isNone

#guard readsBoth higherReuse 0
-- Reject treating an unknown cap as zero.
#guard Id.run do
  let some k := bitD | return false
  let some r := Residual.compile k higherReuse pair 0 | return false
  let p := r.lower.program
  return (Pop.evaluateWith (cut k.fams.sig (some 0)) p 256).isNone &&
    (Bare.execute k higherReuse pair 256 0).isSome
end Arena.Bare.Tests
