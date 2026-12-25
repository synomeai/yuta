import research.B52.Execution
import research.B52.Resource
import research.B52.Bridge
import YutaLang.Rows

namespace B52.Examples
deriving instance BEq for YutaRun.Value
open YutaCore YutaUsage YutaRun Direct Direct.Elim Tests.Direct
open Std.Internal.Parsec Std.Internal.Parsec.String
open YutaLang.Rows (dataP header declare Family)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def read (src : String) : E (List Family) := do
  let ds ← (ws *> header *> many dataP <* YutaLang.sym "}" <* eof).run src
  ds.toList.mapM declare

def src := include_str "../../Examples/B52/Shapes.yuta"
def autoTask (d : Decl) : Task d [natD] :=
  let a := if d.shape.parameter then Term.var (ns.weaken d).head else Term.univ 0
  GeneratedRows.task d [natD] .inspect a

def positions (d : Decl) :=
  (List.finRange d.shape.rows.length).flatMap fun j =>
    (List.range (row d j).length).filterMap fun i =>
      if (row d j)[i]? == some .child then some (j.val,i) else none

def choose (d : Decl) (mask : Nat) : Policy d :=
  fun j i => mask.testBit ((positions d).idxOf (j.val,i))

def mk (d : Decl) (tag : Nat) (xs : List Value) : E Value := do
  if h : tag < d.shape.rows.length then
    let j : Tag d := ⟨tag,h⟩
    unless xs.length == (row d j).length do throw "arity"
    return node d j xs
  throw "tag"

def checkFamily (d : Decl) (p : Policy d) : E Unit := do
  let _ ← generate 256 (autoTask d) p
  return ()

def test : E Unit := do
  let fs ← read src
  unless fs.length == 4 do throw "declarations"
  for f in fs do
    checkFamily f.decl (uniform .inspect)
    checkFamily f.decl (uniform .fold)
  let some packet := fs[3]? | throw "packet"
  let d := packet.decl
  -- Enumerate all 2^6 distinct choices of direct child positions.
  unless (positions d).length == 6 do throw "changed Packet"
  let empty ← mk d 0 []
  let data ← mk d 1 [number 2]
  let wrap ← mk d 2 [number 4,data]
  let merge ← mk d 3 [wrap,empty]
  let sample ← mk d 4 [merge,number 0,data,number 1,wrap]
  let terminals : Cost d := fun j => if (row d j).contains .child then 0 else 1
  unless Balanced (synth terminals) terminals 1 do throw "synthesis failed"
  let mut admissible := 0
  let mut choices := 0
  for mask in List.range (2 ^ (positions d).length) do
    let policy := choose d mask
    let cert ← generate 256 (autoTask d) policy
    let out ← execute cert.tab 256 sample
    unless out == sample do throw "wrong Packet"
    if Balanced policy (required policy) 1 then admissible := admissible + 1
    if Balanced policy terminals 1 then choices := choices + 1
  unless admissible == 24 && choices == 6 do throw s!"unexpected counts {admissible}, {choices}"

#guard test.isOk
#guard !(read "Spec Bad { inductive X { Loop(X); } }").isOk
#guard !(read "Spec Bad { inductive X(A) { End; Loop(X(X(A))); } }").isOk

-- No descent: a predecessor can return the original child in one step.
def predSource : B52.Source Tests.Eliminate.predTask (uniform .inspect) :=
  fun j => match j with
  | ⟨0,_⟩ => numeral 0
  | ⟨1,_⟩ => (.var 0 : Term 4)

def pred (n : Nat) : E Value := do
  let tab ← B52.prepare 96 _ _ predSource
  execute tab 1 (number n)

#guard (match pred 40 with | .ok v => v == number 39 | _ => false)

-- A semantically observable mixed route: mirror only the original left spine.
def left : Policy treeD := fun _ i => i == 0
def task := autoTask treeD
def source (a b : Fin 9) : B52.Source task left := fun j => match j with
  | ⟨0,_⟩ => rebuild task left leaf
  | ⟨1,_⟩ => ((top treeD [natD]).up.up.up.make fork (.var 8) [.var a,.var b] : Term 9)

def mixed (a b : Fin 9) := B52.prepare 256 task left (source a b)
def forkV (a b : Value) := node treeD fork [a,b]
def leafV (i : Nat) := node treeD leaf [number i]
def firstPair := forkV (leafV 0) (leafV 1)
def secondPair := forkV (leafV 2) (leafV 3)
def exampleInput := forkV firstPair secondPair
def desired := forkV secondPair (forkV (leafV 1) (leafV 0))

def traversal : E Unit := do
  let tab ← mixed 0 1
  if Matches tab then throw "a permutation was certified as identity"
  let v ← execute tab 96 exampleInput
  unless v == desired do throw "wrong traversal"
#guard traversal.isOk
#guard !(mixed 0 2).isOk
#guard !(mixed 0 0).isOk
#guard Balanced left (required left) 1
#guard ¬ Balanced (uniform .fold : Policy treeD) (required (uniform .fold)) 1

-- Genuine dependent motive M(n) = (P : Nat → Type) → P(n) ⊸ P(n).
-- The successor consumes IH at the constant family λ _. P(succ k).
def family (N : Term n) : Term n := .pi .many .index N (.univ 0)
def atP (v : Term n) : Term (n+1) := .app (.var 0) (wk v)
def motive (N v : Term n) : Term n :=
  .pi .once .index (family N) (.pi .once Binary.lin (atP v) (wk (atP v)))

def natTy := ns.ty (.univ 0)
def dep : Task natD [] := ⟨.fold,.univ 0,motive (wk natTy) (.var 0)⟩
def succN : Term 5 := ns.up.up.make s (.univ 0) [.var 1]
def zeroProof : Term 3 :=
  .lam .once .index (family natTy)
    (.lam .once Binary.lin (atP (numeral 0)) (.var 0))
def proofStep (target : Term 5) : Term 5 :=
  let N := wk (wk natTy)
  let X := atP target
  .lam .once .index (family N) (.lam .once Binary.lin X
    (.app (.app (.var 2) (.lam .many .index (wk (wk N)) (wk (wk X)))) (.var 0)))
def depSrc (v : Term 5) : B52.Source dep (uniform .fold) :=
  fun j => match j with
  | ⟨0,_⟩ => zeroProof
  | ⟨1,_⟩ => proofStep v

def depTest : E Unit := do
  let t ← B52.prepare 256 _ _ (depSrc succN)
  let f ← execute t 96 (number 4)
  let y ← eval 96 [f,number 7] (.app (.app (.slot 0) .absent) (.slot 1))
  unless y == number 7 do throw "dependent result"
#guard depTest.isOk
#guard !(B52.prepare 256 _ _ (depSrc (.var 1))).isOk
end B52.Examples
