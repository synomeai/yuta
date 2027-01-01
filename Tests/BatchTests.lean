import Yuta.Kernel_BatchAdmission
import Tests.TotalDecisionTests
import Yuta.Kernel_AdmissionPreservation

namespace Yuta.Decision.Total.BatchTrials
open Yuta.Term Yuta.Metatheory
open YutaUsage (Grant Fits)

def A := Expr.univ 1
def item : Binder := ⟨lin,A⟩

private theorem variableFactor {g : Ctx} (f : Formed {} g) (fr : FrameOK {} g)
    {i : Nat} (atI : g[i]? = some item) : Factor {} g A (.var i) (delta i) := by
  have x := Yuta.Typing.Derivation.var (conversion := true) (resolve := Yuta.Typing.Listed) (d := Yuta.Typing.Ordered.asSig {}) atI
  simp only [item,A,lift,mapVars] at x
  refine ⟨f,⟨_,.univ (l := 1)⟩,x,fr,⟨Yuta.Metatheory.zero,?_⟩,?_⟩
  · unfold A; rw [Allow]; rfl
  · rw [Allow]; exact ⟨by rw [atI]; rfl,rfl⟩

private theorem frameStep {g} (f : FrameOK {} g) : FrameOK {} (item::g) :=
  ⟨f,by simp [Yuta.Typing.MayShare,item,lin,YutaUsage.Grant.linear],Yuta.Metatheory.zero,by change Allow _ _ _ (.univ 1) _; rw [Allow]; rfl⟩

private theorem one_iff {g a t u} (p : Factor {} g a t u) :
    accepts {} ⟨g,a⟩ t = true ↔ InBudget (resources {} g) u := by
  rw [← singleton_eq,checkBatch_iff]
  have z : Factors {} g [a] [t] u := by simpa using Factors.cons p .nil
  constructor
  · rintro ⟨v,_,_,f,b⟩; rw [z.unique v f]; exact b
  · exact fun b => ⟨builtEmpty,by simp,u,z,b⟩

theorem doubleUse :
    accepts {} ⟨[item],A⟩ (.var 0) = true ∧
    checkBatch {} [item] [A,A] [.var 0,.var 0] = false := by
  have p := variableFactor (g := [item]) (.cons .nil (.univ (l := 1))) (frameStep trivial) (i := 0) rfl
  have z : Factors {} [item] [A] [.var 0] (delta 0) := by simpa using Factors.cons p .nil
  constructor
  · apply (one_iff p).mpr
    intro i; have hi : i.val < 1 := i.isLt
    have : i = ⟨0,by decide⟩ := Fin.ext (show i.val = 0 by omega)
    subst i; decide
  · apply Bool.eq_false_iff.mpr
    intro h
    have b := (append_iff builtEmpty z z (by simp)).mp h
    exact (by decide : ¬ Fits lin (plus (delta 0) (delta 0) 0)) (b ⟨0,by decide⟩)

theorem complementary :
    accepts {} ⟨[item,item],A⟩ (.var 0) = false ∧
    accepts {} ⟨[item,item],A⟩ (.var 1) = false ∧
    checkBatch {} [item,item] [A,A] [.var 0,.var 1] = true := by
  have f : Formed {} [item,item] := .cons (.cons .nil (.univ (l := 1))) (.univ (l := 1))
  have p := variableFactor f (frameStep (frameStep trivial)) (i := 0) rfl
  have q := variableFactor f (frameStep (frameStep trivial)) (i := 1) rfl
  refine ⟨Bool.eq_false_iff.mpr (fun h => ?_),Bool.eq_false_iff.mpr (fun h => ?_),
    checkBatch_iff.mpr ⟨builtEmpty,by simp,_,.cons p (.cons q .nil),?_⟩⟩
  · exact (by decide : ¬ Fits lin (delta 0 1)) ((one_iff p).mp h ⟨1,by decide⟩)
  · exact (by decide : ¬ Fits lin (delta 1 0)) ((one_iff q).mp h ⟨0,by decide⟩)
  · intro i; have hi : i.val < 2 := i.isLt
    have : i = ⟨0,by decide⟩ ∨ i = ⟨1,by decide⟩ := by
      rcases (show i.val = 0 ∨ i.val = 1 by omega) with h|h
      · exact .inl (Fin.ext h)
      · exact .inr (Fin.ext h)
    rcases this with rfl|rfl <;> decide

#print axioms doubleUse
#print axioms complementary


-- Count occurrences directly, without the kernel's grade arithmetic.
private inductive Output where
  | constant
  | use (i : Nat) (erased : Bool)
  deriving Repr

private def Output.emit : Output → Expr × Expr
  | .constant => (A,.univ 0)
  | .use i false => (A,.var i)
  | .use i true =>
    let s := Expr.sigma (.erased) lin A A
    (s,.pack s (.var i) (.univ 0))

private def fitsCount (xs : List Output) (i : Nat) (m : Grant) : Bool :=
  let all := xs.countP fun | .use j _ => i == j | _ => false
  let live := xs.countP fun | .use j false => i == j | _ => false
  let fits (q : YutaUsage.Q) (count : Nat) :=
    match q with
    | .none => count == 0
    | .once => count == 1
    | .many => true
  fits m.logical all && fits m.runtime live

private def matrix : E Nat := do
  let modes : List Grant := [.index,lin,.erased,.reuse,.ghostReuse]
  let outs : List Output := [.constant,.use 0 false,.use 0 true,.use 1 false,.use 1 true]
  let mut n := 0
  for left in modes do
    for right in modes do
      let g := [Binder.mk left A,⟨right,A⟩]
      for a in outs do
        for b in outs do
          let xs := [a,b]
          let want := fitsCount xs 0 left && fitsCount xs 1 right
          let goals := xs.map fun x => x.emit.1
          let answers := xs.map fun x => x.emit.2
          unless checkBatch {} g goals answers == want &&
              checkBatchIn empty g goals answers == want &&
              checkBatchIn empty g goals.reverse answers.reverse == want do
            throw s!"count mismatch {repr left} {repr right} {repr xs}, expected {want}"
          n := n+1
  return n

private def boundaries : E Unit := do
  let k := Expr.univ 0
  let goals : Slots := [("a",A),("b",A)]
  let ys : Slots := [("a",k),("b",k)]
  unless checkNamed {} [] goals ys do throw "distinct slots may have the same term"
  for bad in [[],ys.take 1,ys.reverse,[("a",k),("a",k)],ys ++ [("c",k)],[("a",k),("c",k)]] do
    if checkNamed {} [] goals bad then throw "slot mismatch"
  if checkNamed {} [] [("a",A),("a",A)] [("a",k),("a",k)] then throw "duplicate goal"
  for (gs,ts) in [([],[]),([A],[]),([],[k]),([A,A],[k]),([A],[k,k]),
      ([A,A],[k,A]),([A,A],[k,Tests.opaqueReuse])] do
    if checkBatch {} [] gs ts then throw "bad request"
  if checkBatch {} [item] [A,.pi .many .index k A] [k,.lam .many .index k (.var 1)] then
    throw "illegal capture"
  if checkBatch {Tests.env with data := []} [] [A,A] [k,k] then throw "forged registry"
  unless checkBatch Tests.env [] [Tests.bit,Tests.bit] [Tests.z,.global "zero"] do
    throw "audited family and global"
  unless checkBatch {} [] [A,A] [Tests.deep 540,.app (.lam .once lin A (.var 0)) k] do
    throw "depth or application"

#eval show IO Unit from do
  IO.ofExcept boundaries
  let n ← IO.ofExcept matrix
  unless n == 625 do throw (IO.userError "matrix size")
  IO.println s!"M1-A10: {n} two-output cases, reversed order, checked prefixes and boundary cases passed"
end Yuta.Decision.Total.BatchTrials
