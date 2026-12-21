import K10.Zero.Rescan
import Tests.ZeroBoundaries

namespace Yuta.K10.Z.ZS
open Boundaries Rescan Transport K1 UseTree
def wrap : Term 1 := .app (.lam .once lin fnTy (.var 0)) (.var 0)
def one : Sub 1 1 := fun _ => wrap

-- Compare original and target scans without normalizing either term.
def compare {n m : Nat} (g : Ctx n) (h : Ctx m) (s : Sub n m)
    (M : Mat D m n) (x : Term n) : Bool := Id.run do
  unless verify (modes g) (modes h) M do return false
  let some (u,_) := scan g x | return false
  let some (v,_) := scan h (sub s x) | return false
  let some a := inferWith norm g x | return false
  let some b := inferWith norm h (sub s x) | return false
  return norm (sub s a) == norm b && contracts x && contracts (sub s x) &&
    decide (∀ i c, (demand v i).get c = (act M (demand u) i).get c)

-- ZS-01. Same free variable used as an index and as a value.
def indexed : Term 1 := .app (.lam .once idx fnTy (.var 1)) (.var 0)
#guard compare (env1 lin) (env1 lin) one eye indexed
#guard (scan (env1 lin) indexed).any fun r => accepts lin (demand r.1 0)
#guard (scan .nil onlyType).isNone
def famCtx := Ctx.bind .nil idx familyTy
def replaceFamily : Sub 1 0 := fun _ => onlyType
def noRows : Mat D 0 1 := fun i => Fin.elim0 i
#guard compare famCtx .nil replaceFamily noRows byType
#guard compare famCtx .nil replaceFamily noRows
  (.app (.lam .once idx familyTy idFn) (.var 0))

-- An unused column is discharged without assuming a scan of onlyType.
example : ∃ r, check (sub replaceFamily byType) = some
    (.pi .once lin (.app onlyType (.univ 0)) (.app (wk onlyType) (.univ 0)),r) := by
  have w : Conv.Maps famCtx .nil replaceFamily := by
    intro i
    have e : i = 0 := by omega
    subst i
    exact ⟨familyTy,Conv.sound (view := norm) (fun t => Conv.reduces 64 t)
      (show inferWith norm .nil onlyType = some familyTy by rfl),Conv.Path.refl.join⟩
  apply closed (g := famCtx) (x := .bind (.var 0)) (q := .lam true (.var 0)) rfl w
  · intro i p
    have e : i = 0 := by omega
    subst i
    exact (p rfl).elim
  · rfl
  · rfl

-- ZS-02. Capture underneath a logically linear, erased argument.
def erasedClosure : Term 1 :=
  .app (.lam .once gone fnTy (.pack (fields gone lin) (.var 0) idFn)) (closeOver .many)
#guard compare (env1 ghost) (env1 ghost) one eye erasedClosure
#guard (scan (env1 ghost) erasedClosure).any fun r => accepts gone (demand r.1 0)
#guard (inferWith norm (env1 gone) (sub one erasedClosure)).isSome
#guard !verify (modes (env1 ghost)) (modes (env1 gone)) eye
#guard (scan (env1 gone) (sub one erasedClosure)).isNone

-- ZS-03. The second field depends on the first. The ambient variable is
-- used under *both* split binders, separate from the repacked data.
def dep : Term n := .sigma idx lin (.univ 1) (.var 0)
def outerPair : Term n := .sigma lin lin dep fnTy
def dependent : Term 1 :=
  .split (.pack dep fnTy idFn) outerPair
    (.pack outerPair (.pack dep (.var 1) (.var 0)) (.var 2))
#guard compare (env1 lin) (env1 lin) one eye dependent
#guard (scan (env1 lin) (sub one dependent)).any fun r => accepts lin (demand r.1 0)
#guard (executable (.lam .once lin fnTy (sub one dependent))).isSome

def two := Ctx.bind (env1 lin) lin fnTy
def twin : Term 2 := .pack (fields lin lin) (.var 1) (.var 0)
def alias : Sub 2 1 := fun _ => wrap
def merge : Mat D 1 2 := fun _ _ => 1
#guard !verify (modes two) (modes (env1 lin)) merge
#guard (scan (env1 lin) (sub alias twin)).any fun r =>
  (demand r.1 0).get 0 == .many && !accepts lin (demand r.1 0)
#guard (check (.lam .once lin fnTy (sub alias twin))).isNone

-- Type conversion fuel is an independent premise. Both applications are
-- definitionally equal, but an extra partial normalization changes the view.
def aliasChain {n : Nat} : Nat → Term n
  | 0 => fnTy
  | k+1 => .app (.lam .once lin (.univ 1) (.var 0)) (aliasChain k)
def deep {n : Nat} : Nat → Term n
  | 0 => aliasChain 4
  | k+1 => .pi .once lin (.univ 0) (deep k)
def abstractTy := Ctx.bind .nil idx (.univ 1)
def byAlias : Term 1 :=
  .lam .once lin (.var 0) (.app (.lam .once lin (.var 1) (.var 0)) (.var 0))
def specialize : Sub 1 0 := fun _ => deep 62
def specialized := sub specialize byAlias
#guard (inferWith norm abstractTy byAlias).isSome && (scan abstractTy byAlias).isSome
#guard inferWith norm .nil (deep 62) == some (.univ 1)
#guard verify (modes abstractTy) (modes .nil) noRows
#guard (scan .nil specialized).isSome && contracts specialized
#guard (inferWith norm .nil specialized).isNone
#guard (inferWith (fun x => reduce 80 x) .nil specialized).isSome

set_option maxRecDepth 4096 in
theorem specializationTyped : Conv.Maps abstractTy .nil specialize := by
  intro i
  have e : i = 0 := by omega
  subst i
  exact ⟨.univ 1, Conv.sound (view := norm) (fun t => Conv.reduces 64 t)
    (show inferWith norm .nil (deep 62) = some (.univ 1) by rfl), Conv.Path.refl.join⟩

example : Conv.AtType .nil specialized (sub specialize (.pi .once lin (.var 0) (.var 1))) := by
  have src : Conv.Typed abstractTy byAlias (.pi .once lin (.var 0) (.var 1)) :=
    Conv.sound (view := norm) (fun t => Conv.reduces 64 t) rfl
  exact src.substitute specializationTyped

-- Substitute a computation with two free variables under the split.
def expanded := Ctx.bind (env1 lin) lin (.pi .once lin fnTy fnTy)
def applyBoth : Sub 1 2 := fun _ => .app (.var 0) (.var 1)
def fan : Mat D 2 1 := fun _ _ => 1
#guard compare (env1 lin) expanded applyBoth fan dependent
#guard compare (env1 lin) expanded applyBoth fan indexed
end Yuta.K10.Z.ZS
