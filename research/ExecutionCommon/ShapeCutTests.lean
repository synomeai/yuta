import ShapeCut
import BareTests

namespace Arena.ShapeCut.Tests
open UK2 Yuta.Memory Generate Generate.Tests Arena.Tests Arena.Flow.Tests Arena.Live.Tests Arena.Transfer.Tests Arena.Bare.Tests

def both (dk : Option Surface.Kernel) (x ty : Expr) (passes := 0) := do
  let k ← dk
  let r ← Residual.compile k x ty passes
  let p := r.lower.program
  let (s,v) ← Bare.execute k x ty 8192 passes
  let (t,u) ← ShapeCut.execute k x ty 8192 passes
  return (Bare.boundary p, ShapeCut.check p,s.rows.map Prod.fst,t.rows.map Prod.fst,v,u)

def branch (n : Nat) (x : Expr) := Expr.elim "Bit" [[],[]]
  (.lam .many .index bit mixTy) [mix n,mix n] x

-- A reusable field is introduced inside each branch, after control
-- transfer. There is no finite prefix certificate from Bare.scan.
#guard [off,onBit].all fun x => [0,1,2,5,16].all fun n => Id.run do
  let some (none,true,old,rows,v,u) := both mixedK (branch n x) mixTy | return false
  return old.length == 2*n+3 && rows == [3*n+5,3*n+4,1] && v == u
#guard Id.run do
  let some k := mixedK | return false
  let some (s,.ptr i) := ShapeCut.execute k (branch 16 off) mixTy 2048 0 | return false
  let some (.pair,fs) := Pop.get s.rows i | return false
  let [.ptr j,.ptr b] := Model.vals fs | return false
  let some (.node _ 0,[]) := Pop.get s.rows j | return false
  let some (.node _ 0,[]) := Pop.get s.rows b | return false
  return j != b

#guard both bitD oneCall pair ==
  some (some 0,true,[5,4,2],[5,4,2],.ptr 5,.ptr 5)
#guard both bitD aliasTerm pair ==
  some (some 1,true,[3,2,0],[3,2,0],.ptr 3,.ptr 3)
#guard both bitD twiceSplit pair ==
  some (some 2,false,[5,4,3,1,0],[5,4,3,1,0],.ptr 5,.ptr 5)
-- A real cost of the conservative fallback. Both results remain readable.
#guard both bitD twiceCapture pair ==
  some (some 3,false,[4,2,0],[4,3,2,0],.ptr 4,.ptr 4)
#guard both bitD higherReuse pair ==
  some (none,false,[4,3,2,0],[4,3,2,0],.ptr 4,.ptr 4)
def readPair (x : Expr) (tag : Nat) := Id.run do
  let some k := bitD | return false
  let some (s,.ptr i) := ShapeCut.execute k x pair 256 0 | return false
  let some (.pair,fs) := Pop.get s.rows i | return false
  let [.ptr l,.ptr r] := Model.vals fs | return false
  return [l,r].all fun j => match Pop.get s.rows j with
    | some (.node _ t,[]) => t == tag
    | _ => false

#guard readPair twiceCall 0
#guard readPair twiceSplit 1
#guard readPair unused 1

#guard readPair twiceCapture 0

-- The real rule retains the first Bit for the continuation.
#guard Id.run do
  let some k := bitD | return false
  let some (s,.ptr 3) := ShapeCut.execute k aliasTerm pair 128 | return false
  let [(3,.pair,fs),(2,.node _ 1,[]),(0,.node _ 0,[])] := s.rows | return false
  return Model.vals fs == [.ptr 0,.ptr 2]

#guard Id.run do
  let some k := bitD | return false
  let t := usingBit (.pi .once .index A bit) (.lam .once .index A (.var 2))
  let some (s,.ptr 2) := ShapeCut.execute k t (.pi .once .index A bit) 64 | return false
  let [(2,.fn ..,fs),(0,.node _ 0,[])] := s.rows | return false
  return fs == [⟨reuse,.ptr 0⟩]

#guard modes.all fun m => Id.run do
  let some (s,.ptr 0) := ShapeCut.execute d (pairV m) (pairTy m) 32 | return false
  let [(0,.pair,fs)] := s.rows | return false
  return fs == (if m.live then [⟨m,.unit⟩] else []) ++ [⟨linear,.unit⟩]

#guard (ShapeCut.execute d (.lam .once linear A U) (.pi .once linear A A) 16).isNone
#guard (ShapeCut.execute d U A 0).isNone

#guard readPair higherReuse 0

-- A region need not be an interval. The unreadable pair and its leaf
-- can leave together. The other two leaves survive at their original keys.
#guard Id.run do
  let s : Pop.Store := ⟨4,[(3,.pair,[⟨reuse,.ptr 1⟩]),(2,.pair,[]),(1,.pair,[]),(0,.pair,[])]⟩
  let t := [1,3].foldl Live.release s
  return t.rows.map Prod.fst == [2,0] && t.next == 4

end Arena.ShapeCut.Tests
