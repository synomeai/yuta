import ReadSub
import FlowTests
namespace ReadSub.Tests
open UK2 Yuta.Memory Generate.Tests Arena.Tests Arena.Flow.Tests Arena.Pop Arena.OriginDrop

def off := Expr.intro "Bit" 0 []
def two : List Binder := [⟨reuse,bit⟩,⟨reuse,bit⟩]
def runBody (bs : List Binder) (body ty : Expr) (r : Rho) (store : Store)
    (owners : List Nat) (routes : ReadSub.Sub := identity) := do
  let k ← bitD
  let q ← build k bs body ty
  let p := plan q r [] [] routes owners
  let ids := p.ids
  let y ← p.run id store 4096
  let [x] := y.stack | none
  return (ids,x.val,y.store.rows.map Prod.fst)
def row (j : Nat) : Arena.Row := (.node "Bit" j,[])
def heap := push (push ⟨0,[]⟩ (row 0)) (row 1)
def env : Rho := [some (loan 0),some (loan 1)]
def probe (body : Expr) (ty := bit) :=
  runBody two body ty env heap [0,1]
def choose := Expr.elim "Bit" [[],[]] (.lam .many .index bit bit) [.var 1,off] (.var 0)
def twin := Expr.pack pair (invert (.var 0)) (invert (.var 1))
def ignoreX := Expr.app (.lam .once reuse bit off) (.var 0)
def viaCall := Expr.app (.lam .once linear bit (.var 0)) (invert (.var 0))
def pairTy := Expr.sigma reuse reuse bit bit
def splitBody (x : Expr) := runBody [⟨linear,pairTy⟩] (.split (.var 0) bit x)
  bit [some ⟨linear,.ptr 2⟩] (push heap (.pair,[loan 0,loan 1])) [2] (fun _ => [(0,false)])
def alias (x : Expr) := runBody two x bit [some (loan 0),some (loan 0)]
  (push ⟨0,[]⟩ (row 0)) [0] (fun _ => [(0,false),(1,false)])
#guard probe (.var 1) == some ([0],.ptr 1,[1])
#guard probe choose == some ([0],.ptr 1,[1])
#guard probe twin pair == some ([0,1],.ptr 4,[4,3,2])
#guard probe viaCall == some ([0,1],.ptr 2,[2])
#guard probe ignoreX == some ([0,1],.ptr 2,[2])
#guard splitBody (.var 1) == some ([2],.ptr 0,[1,0])
#guard splitBody (.var 0) == some ([2],.ptr 1,[1,0])
#guard alias (.var 1) == some ([],.ptr 0,[0])
#guard alias (invert (.var 1)) == some ([0],.ptr 1,[1])


def indirect (arg : Expr) := do
  let k ← bitD
  let q ← build k [⟨linear,.pi .once linear bit bit⟩,⟨reuse,bit⟩] (.app (.var 1) arg) bit
  let base := (Frag.fn linear (.var 0)).program.blocks
  let stack : Rho := [some (loan 0),some ⟨linear,.ptr 1⟩]
  let s := push (push ⟨0,[]⟩ (row 0)) (.fn linear 0,[])
  let p := plan q stack base [] identity [0,1]
  let ids := p.ids
  let y ← p.run id s 4096
  let [x] := y.stack | none
  return (ids,x.val,y.store.rows.map Prod.fst)
#guard indirect (.var 0) == some ([1],.ptr 0,[0])
#guard indirect (invert (.var 0)) == some ([0,1],.ptr 2,[2])
#guard probe (.lam .once .index A (.var 2)) (.pi .once .index A bit) == some ([0],.ptr 2,[2,1])
#guard probe (.pack pair (.var 0) (.var 0)) pair == some ([1],.ptr 2,[2,0])
#guard probe (.elim "Bit" [[],[]] (.lam .many .index bit bit) [off,.var 0] (.var 0)) == some ([1],.ptr 2,[2,0])


-- A result can be substituted again without inspecting it.
#guard Id.run do
  let some k := bitD | return false
  let some x := build k two (.var 1) bit | return false
  let some y := build k two twin pair | return false
  let some z := build k two (.pack pair (.var 1) (.var 1)) pair | return false
  return pass x.rights (identity 1) == [(0,false),(2,false)] &&
         pass y.rights (identity 1) == [(2,false)] &&
         pass z.rights (identity 1) == [(0,true),(2,false)]
#guard bitD.any fun k => (build k two (.var 2) bit).isNone
#guard bitD.any fun k => (build k [⟨linear,bit⟩] (.pack pair (.var 0) (.var 0)) pair).isNone
#guard bitD.any fun k => (build k [⟨linear,bit⟩] off bit).isNone
#guard bitD.any fun k => (build k two (.var 0) pair).isNone
end ReadSub.Tests
