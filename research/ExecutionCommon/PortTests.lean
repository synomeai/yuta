import PortCut
import ShapeCutTests

namespace Arena.PortCut.Tests
open UK2 Yuta.Memory Generate Generate.Tests Arena.Tests Arena.Flow.Tests Arena.Live.Tests Arena.Transfer.Tests Arena.Bare.Tests

def test (dk : Option Surface.Kernel) (t ty : Expr) := do
  let k ← dk
  let r ← Residual.compile k t ty 0
  let (s,_) ← PortCut.execute k t ty 8192 0
  return (infer k.fams.sig r, s.rows.map Prod.fst)

def inspect (k : Surface.Kernel) (x : Expr) :=
  Ports.inspect (Generate.ready k.log.tabled) .nil (Generate.Entry k x)

def poly := Expr.lam .once .index A (.lam .once linear (.var 0) (.var 0))

#guard inspect d poly == some (.closure ⟨none,some false,[]⟩)
#guard inspect d (.var 0) == none
#guard Id.run do
  let some k := mixedK | return false
  return inspect k (.lam .once linear bit (.var 0)) ==
      some (.closure ⟨some ⟨linear,true⟩,some true,[]⟩) &&
    inspect k (.app (.app poly bit) off) == some (.invoke (some ⟨linear,true⟩) (some true)) &&
    inspect k (.app (.app poly nty) z) == some (.invoke (some ⟨linear,false⟩) (some false)) &&
    inspect k (.pack mixTy z off) == some (.data [⟨linear,false⟩,⟨linear,true⟩]) &&
    inspect k (.pack inner off U) == some (.data [⟨linear,true⟩]) &&
    inspect k (numeral 2) == some (.data [⟨linear,false⟩])

def caps := Id.run do
  let ok := Generate.ready d.log.tabled
  let ctx := Generate.extend (m := reuse) (s := d.fams.sig) .nil (a := A) ⟨_,.univ⟩
  let innerCtx := Generate.extend (m := .index) ctx (a := A) ⟨_,.univ⟩
  return Ports.inspect ok innerCtx (.lam .once .index A (.var 2))
#guard caps == some (.closure ⟨none,some true,[(1,⟨reuse,true⟩)]⟩)

#guard test mixedK (.pack mixTy z off) mixTy == some (⟨empty,false⟩,[2,1,0])
#guard [off,onBit].all fun x => [0,1,2,5,16].all fun n => Id.run do
  let some (_,rows) := test mixedK (ShapeCut.Tests.branch n x) mixTy | return false
  return rows == [3*n+5,3*n+4,1]

-- The one-field pair and once closure are released. Bit remains copyable.
#guard test bitD oneCall pair == some (⟨⟨false,false,false,true⟩,true⟩,[5,4,3,2])
#guard (test bitD aliasTerm pair).map Prod.snd == some [3,2,0]
#guard (test bitD twiceSplit pair).map Prod.snd == some [5,4,3,1,0]
#guard (test bitD twiceCapture pair).map Prod.snd == some [4,3,2,0]
#guard (test bitD higherReuse pair).map Prod.snd == some [4,3,2,0]
def readPair (x : Expr) (tag : Nat) := Id.run do
  let some k := bitD | return false
  let some (s,.ptr i) := PortCut.execute k x pair 256 0 | return false
  let some (.pair,fs) := Pop.get s.rows i | return false
  let [.ptr l,.ptr r] := Model.vals fs | return false
  return [l,r].all fun j => match Pop.get s.rows j with
    | some (.node _ t,[]) => t == tag
    | _ => false

#guard readPair twiceCall 0
#guard readPair twiceSplit 1
#guard readPair unused 1

#guard readPair twiceCapture 0
end Arena.PortCut.Tests
