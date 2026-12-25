import research.GeneratedRows
import research.InductiveReview
import research.GradeContracts
import Tests.Eliminate

namespace ElimPrinciples
open YutaCore YutaUsage YutaRun Direct Direct.Elim InductiveReview GradeContracts
variable {d : Decl} {A B : Type}

local instance : DecidableEq D := fun a b => decidable_of_iff (∀ i, a.get i = b.get i)
  ⟨Grade.ext, by rintro rfl _; rfl⟩

-- A child has two possible consumers: an ordinary field use and
-- expenditure on a descent. Indices are free. Both costs refer to the
-- child, not to the number of later uses of the computed result.
theorem exclusive (q a b : D) (h : q = 1 ∨ q = erased) :
    Accept q (a+b) ↔ (a = q ∧ b = 0) ∨ (a = 0 ∧ b = q) := by
  rcases h with rfl|rfl <;>
    rcases casesD a with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases casesD b with rfl|rfl|rfl|rfl|rfl|rfl <;>
    decide

def charge (q : D) (descend : Bool) : D × D :=
  if descend then (0,q) else (q,0)

theorem determined (q a b : D) (h : q = 1 ∨ q = erased) :
    Accept q (a+b) ↔ ∃ r, charge q r = (a,b) ∧ ∀ s, charge q s = (a,b) → s = r := by
  have ne : q ≠ 0 := by
    intro e
    have l := congrArg (fun v : D => v.get 0) e
    rcases h with rfl|rfl <;> contradiction
  rw [exclusive q a b h]
  constructor
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · refine ⟨false,rfl,?_⟩
      rintro (_|_) e
      · rfl
      · exact absurd (congrArg Prod.snd e) ne
    · refine ⟨true,rfl,?_⟩
      rintro (_|_) e
      · exact absurd (congrArg Prod.fst e) ne
      · rfl
  · rintro ⟨r,e,_⟩
    cases r <;> simp [charge] at e <;> simp [← e.1,← e.2]

-- The same sum does not identify the consumer.
example : (1 : D) + 0 = 0 + 1 ∧ charge 1 true ≠ charge 1 false := by
  refine ⟨rfl,fun e => ?_⟩
  have bad := congrArg (fun p : D × D => p.1.get 1) e
  contradiction

-- Reconstruct the existing branch contexts from the selected route.
def bindChild (g : Local) (descend : Bool) : Local :=
  if descend then
    let c := g.field .index g.selfTy
    ⟨_,.bind c.ctx Binary.lin g.motive,wk c.param,wk c.selfTy,
      ren (up Fin.succ) c.motive,wk c.parent⟩
  else g.field Binary.lin g.selfTy

theorem actual (g : Local) (r : Bool) :
    bindChild g r = extend (if r then Kind.fold else .inspect) g .child := by
  cases r <;> rfl

-- One generic dependent eliminator with a per-position route.
-- k indexes the motive. Only the selected payload is computational.
abbrev Route (d : Decl) := (j : Tag d) → Kid d j → Bool
def select (r : Route d) (M : Tree d A → Type)
    (step : ∀ j a k, ((i : Kid d j) → if r j i then M (k i) else Tree d A) →
      M (.roll j a k)) : ∀ t, M t :=
  elim M fun j a k ih => step j a k fun i => by
    split
    · exact ih i
    · exact k i

theorem dependent (M : Tree d A → Type)
    (op : ∀ j a k, (∀ i, M (k i)) → M (.roll j a k)) :
    select (fun _ _ => true) M op = elim M op := by rfl

theorem shallow (M : Tree d A → Type)
    (op : ∀ j a k, M (.roll j a k)) :
    select (fun _ _ => false) M (fun j a k _ => op j a k) =
      (fun t => match t with | .roll j a k => op j a k) := by
  funext t; cases t; rfl

theorem direct (op : ∀ j, (Data d j → A) → (Kid d j → Tree d A) → B) :
    select (fun _ _ => false) (fun _ : Tree d A => B) (fun j a _ raw => op j a raw) =
      inspect op := by funext t; cases t; rfl

theorem constant (op : Algebra d A B) :
    select (fun _ _ => true) (fun _ : Tree d A => B) (fun j a _ rs => op j a rs) =
      fold op := by rw [foldViaElim]; rfl

-- Lift a proposition into a type of evidence. This is a logical result,
-- not a permission to erase any particular runtime argument.
theorem inductionFrom (M : Tree d A → Prop)
    (op : ∀ j a k, (∀ i, M (k i)) → M (.roll j a k)) (t : Tree d A) : M t :=
  (select (fun _ _ => true) (fun x => PLift (M x))
    (fun j a k ih => ⟨op j a k fun i => (ih i).down⟩) t).down

theorem decreases (r : Route d) (j : Tag d) (a : Data d j → A)
    (k : Kid d j → Tree d A) (i : Kid d j) (_ : r j i = true) :
    Below d A (k i) (.roll j a k) := .edge i

open Tests.Direct Tests.Eliminate

-- Neither of the uniform production paths covers this allocation.
def leftOnly : Route treeD := fun _ i => i.val.val == 0
def l : Kid treeD fork := ⟨⟨0,by decide⟩,rfl⟩
def r : Kid treeD fork := ⟨⟨1,by decide⟩,rfl⟩
theorem mixed : ¬ ∃ b, ∀ i, leftOnly fork i = b := by
  rintro ⟨b,h⟩
  have e := (h l).trans (h r).symm
  contradiction

-- Both variants are certified by the same contract, but only case
-- finishes within this depth. The operation cannot be selected by
-- extensional input/output equality alone.
def rebuild (k : Kind) (v : Value) : E Value := do
  let gen ← GeneratedRows.generate 64 natD [] k (.univ 0)
  run gen.table 5 v

example : rebuild .inspect (number 6) = .ok (number 6) := rfl
example : rebuild .fold (number 6) = .error "structural depth exhausted" := rfl

-- A proof and a runtime result can use the same recursive route.
-- The choice of observation does not follow from structural descent.
theorem routeIndependent :
    charge 1 true = (0,1) ∧ charge erased true = (0,erased) ∧
    (1 : D).get 1 ≠ erased.get 1 := by decide

-- A mixed branch with the real checker: Tree Nat on the left is
-- replaced by its recursive Nat result. On the right keep Tree Nat.
-- Return the two components linearly, not the original left child.
def treeOps := top treeD [natD]
def numTy : Term 6 := .var 5
def treeTy : Term 6 := treeOps.ty numTy
def ctx := Ctx.bind (.bind (.bind (scope [treeD,natD]) .index treeTy)
  Binary.lin (wk numTy)) Binary.lin (wk (wk treeTy))
def pairTy : Term 9 := .sigma Binary.lin Binary.lin (wk (wk (wk numTy)))
  (wk (wk (wk (wk treeTy))))
def candidate : Term 9 := .pack pairTy (.var 1) (.var 0)
example : YutaCheck.check 64 ctx candidate pairTy =
    .ok (.pack Binary.lin Binary.lin (.var 1) (.var 0)) := rfl
#guard !(YutaCheck.check 64 ctx (.pack pairTy (.var 1) (.var 2)) pairTy).isOk

-- Lean treats k and the recursive evidence as unrestricted. Hence the
-- semantic eliminator by itself allows both paths in the same parent.
def bothPaths : Tree natD Unit → List (Tree natD Unit) :=
  select (fun _ _ => true) (fun _ => List (Tree natD Unit))
    (fun j _ k ih =>
      if h : j = s then
        let i := h.symm ▸ (⟨⟨0,by decide⟩,rfl⟩ : Kid natD s)
        k i :: ih i
      else [])

theorem blocked : ¬ Accept 1 (1 + 1) ∧ ¬ Accept 1 (1 + erased) := by decide

-- The user-visible call mode is not recovered from contract totals.
theorem sharedAmbiguity : Accept full (1+1) ∧ Accept full (0+0) := by decide

end ElimPrinciples
