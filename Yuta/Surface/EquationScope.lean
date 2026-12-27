import Yuta.Surface.EquationStep
import Yuta.Surface.Live

namespace Surface.Reread
open UK2 UK2.Expr UK3 EquationStep Ground

/-- A transition may be used under a binder. Projection is needed since
the solver can also infer equations between fields of two constructors. -/
private def fieldPath : List Nat → Expr → Expr
  | [], t => t
  | i::p, .intro _ _ xs => fieldPath p (xs[i]?.getD (.univ 0))
  | _::_, _ => .univ 0

variable {L M : String → Prop} {θ : SigMap} {a b : Expr} {fs table : Equations}

private def Paths (L : String → Prop) (a b : Expr) :=
  ∀ p n, In L n (fieldPath p a) ↔ In L n (fieldPath p b)

private theorem pathIn (h : In L 0 a) (p) (n) : In L n (fieldPath p a) := by
  induction p generalizing a with
  | nil => exact h.deeper (Nat.zero_le _)
  | cons i p ih =>
    cases a <;> try exact True.intro
    rename_i k j xs
    rw [fieldPath]
    apply ih
    cases e : xs[i]? with
    | none => trivial
    | some x => exact Ins.mem h (List.mem_of_getElem? e)

private theorem layerPaths {f : Expr → Expr} (h : ∀ t, Paths L t (f t)) (t) :
    Paths L t (layer f t) := by
  intro p n
  cases p with
  | nil =>
    have one : ∀ x n, In L n x ↔ In L n (f x) := fun x n => h x [] n
    have many : ∀ xs n, Ins L n xs ↔ Ins L n (xs.map f) := by
      intro xs n
      induction xs with
      | nil => rfl
      | cons x xs ih => exact and_congr (one x n) ih
    cases t <;> simp only [fieldPath,layer,In] <;>
      repeat' first | exact Iff.rfl | exact one _ _ | exact many _ _ | apply and_congr
  | cons i p =>
    cases t <;> try exact Iff.rfl
    rename_i k j xs
    simp only [layer,fieldPath,List.getElem?_map]
    cases xs[i]? with
    | none => exact Iff.rfl
    | some x => exact h x p n

private def scopeRules (L : String → Prop) : Rules where
  rel := Paths L
  refl _ _ _ := Iff.rfl
  symm h p n := (h p n).symm
  trans h g p n := (h p n).trans (g p n)
  layerRel := layerPaths
  fields := by
    intro k l i j xs ys e pair m p n
    obtain ⟨idx,q⟩ := List.mem_iff_getElem?.mp m
    obtain ⟨left,right⟩ := List.getElem?_zip_eq_some.mp q
    simpa only [fieldPath,left,right,Option.getD_some] using e (idx::p) n

structure ScopedTable (L : String → Prop) (fs table : Equations) : Prop where
  source : ∀ p ∈ fs, In L 0 p.1 ∧ In L 0 p.2
  solved : solve fs = .ok table

theorem ScopedTable.mono (h : ScopedTable L fs table) (w : ∀ k, L k → M k) : ScopedTable M fs table :=
  ⟨fun p i => ⟨(h.source p i).1.mono w,(h.source p i).2.mono w⟩,h.solved⟩

theorem ScopedTable.scoped (h : ScopedTable L fs table) : ∀ p ∈ table, ∀ n, In L n p.1 → In L n p.2 := by
  have init : Rules.Pairs (scopeRules L) fs :=
    fun p i path n => ⟨fun _ => pathIn (h.source p i).2 path n,fun _ => pathIn (h.source p i).1 path n⟩
  suffices Rules.Pairs (scopeRules L) table from fun p i n => (this p i [] n).mp
  have q := h.solved
  unfold solve at q
  split at q
  · cases q; exact init
  split at q
  · cases q
  · rename_i eq
    split at q
    · cases q
      unfold Ground.compile at eq
      dsimp only at eq
      split at eq
      · cases eq
      cases eq
      have k := Rules.closeHolds (Rules.initialHolds (r := []) init (fun _ m => nomatch m)) (pool fs) (pool fs)
      exact fun p m => Rules.edgesHold k (pool fs) p (List.mem_filter.mp m).1
    · cases q

end Surface.Reread
