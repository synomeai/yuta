import research.CSZ.Boundary
import research.UsageMatrix

open Yuta.Information (Uniform uniform_iff indexed_iff)

namespace Protocol
variable {X Y Q M O : Type}
variable (ask : Y → Q) (send : Q → X → M)

-- Receiver knows y. Query first, response second, decision at receiver.
def Works (R : X → Y → O → Prop) :=
  ∃ d : Y → M → O, ∀ x y, R x y (d y (send (ask y) x))

theorem fibers (R : X → Y → O → Prop) :
    Works ask send R ↔ ∀ y m, ∃ o, ∀ x, send (ask y) x = m → R x y o := by
  unfold Works
  refine Iff.trans (exists_congr fun _ => forall_comm) ?_
  exact Classical.skolem.symm.trans (forall_congr' fun y =>
    uniform_iff (send (ask y)) (fun x o => R x y o))

def Exact (f : X → Y → O) := Works ask send (fun x y o => o = f x y)

theorem separate [Nonempty O] (f : X → Y → O) :
    Exact ask send f ↔
      ∀ y x z, send (ask y) x = send (ask y) z → f x y = f z y := by
  unfold Exact Works
  refine Iff.trans (exists_congr fun _ => forall_comm) ?_
  exact indexed_iff (fun y => send (ask y)) (fun y x => f x y)

-- Minimal response for each query. Dependent target keeps no unrelated fields.
def row (f : X → Y → O) (q : Q) (x : X) :=
  fun y : {y // ask y = q} => f x y.val

theorem least (f : X → Y → O) (ok : Exact ask send f) (q : Q) (x z : X)
    (e : send q x = send q z) : row ask f q x = row ask f q z := by
  obtain ⟨d,h⟩ := ok
  funext y
  have t : send (ask y.val) x = send (ask y.val) z := by rw [y.property,e]
  exact (h x y.val).symm.trans ((congrArg (d y.val) t).trans (h z y.val))

theorem readRow (f : X → Y → O) (x : X) (y : Y) :
    row ask f (ask y) x ⟨y,rfl⟩ = f x y := rfl

-- State retained before a future query must answer every query.
theorem retain (f : X → Y → O) (ok : Exact ask send f)
    {S : Type} (save : X → S) (reply : Q → S → M)
    (impl : ∀ q x, send q x = reply q (save x)) (x z : X) (e : save x = save z) :
    f x = f z := by
  funext y
  have eq : send (ask y) x = send (ask y) z := by rw [impl,impl,e]
  exact congrFun (least ask send f ok _ x z eq) ⟨y,rfl⟩

-- Decision at the source: no reply, access to x and the query only.
theorem source [Nonempty O] (f : X → Y → O) :
    (∃ d : X → Q → O, ∀ x y, d x (ask y) = f x y) ↔
    ∀ x y z, ask y = ask z → f x y = f x z :=
  indexed_iff (fun _ => ask) f

-- A local holder can act only where permitted; the decision includes the action.
theorem holder (R : X → Y → O → Prop) (right : X → Y → Prop) :
    Works ask send (fun x y o => right x y ∧ R x y o) ↔
    (∀ x y, right x y) ∧ Works ask send R := by
  constructor
  · rintro ⟨d,h⟩
    exact ⟨fun x y => (h x y).1,d,fun x y => (h x y).2⟩
  · rintro ⟨r,d,h⟩
    exact ⟨d,fun x y => ⟨r x y,h x y⟩⟩

-- Preserve the old decoder outside a chosen set of cells.
def Bad (old : Y → M → O) (R : X → Y → O → Prop) (y : Y) (m : M) :=
  ∃ x, send (ask y) x = m ∧ ¬ R x y (old y m)

theorem patch (old : Y → M → O) (R : X → Y → O → Prop) (edit : Y → M → Prop) :
    (∃ d : Y → M → O, (∀ x y, R x y (d y (send (ask y) x))) ∧
      ∀ y m, ¬ edit y m → d y m = old y m) ↔
    Works ask send R ∧ ∀ y m, Bad ask send old R y m → edit y m := by
  classical
  constructor
  · rintro ⟨d,h,keep⟩
    refine ⟨⟨d,h⟩,?_⟩
    rintro y m ⟨x,e,b⟩
    apply Classical.byContradiction
    intro no
    have t := h x y
    rw [e,keep y m no] at t
    exact b t
  · rintro ⟨⟨d,h⟩,cover⟩
    refine ⟨fun y m => if edit y m then d y m else old y m,?_,?_⟩
    · intro x y
      dsimp only
      split
      · exact h x y
      · rename_i no
        exact Classical.byContradiction fun b => no (cover y _ ⟨x,rfl,b⟩)
    · intro y m no
      simp [no]

end Protocol

namespace Protocol
variable {W : Type}
-- A stored snapshot can replace access to a live service for exactly these decisions.
theorem snapshot {S Y O : Type} [Nonempty O] (save : W → S)
    (f : W → Y → O) :
    (∃ d : Y → S → O, ∀ w y, d y (save w) = f w y) ↔
    ∀ w z, save w = save z → f w = f z := by
  rw [show (∃ d : Y → S → O, ∀ w y, d y (save w) = f w y) ↔
        Exact (fun _ : Y => ()) (fun _ => save) f from Iff.rfl, separate]
  exact ⟨fun h w z e => funext fun y => h y w z e,fun h y w z e => congrFun (h w z e) y⟩
end Protocol

namespace Protocol
variable {A B O S : Type}

-- Saving enough to answer later is weaker than saving enough to update locally.
theorem evolving [Nonempty O] (f : List A → List B → O) (save : List A → S) :
    Boundary.sufficient f save ↔
    (∃ step : S → A → S, ∀ x a, step (save x) a = save (x ++ [a])) ∧
    (∃ d : List B → S → O, ∀ x y, d y (save x) = f x y) := by
  letI : Nonempty S := ⟨save []⟩
  rw [snapshot]
  have step := Yuta.Information.total_iff save (fun xs a => save (xs ++ [a]))
  simp only [Yuta.Information.Factors, Uniform, Yuta.Information.Keeps, funext_iff] at step
  rw [step]
  simp only [Boundary.sufficient, funext_iff]

-- Feasibility is monotone under refinement of the information available by a deadline.
theorem earlier {W V T H : Type} (p : W → V) (q : W → T)
    (forget : T → V) (refine : ∀ w, forget (q w) = p w) (R : W → H → Prop)
    (ok : Uniform p R) : Uniform q R := by
  obtain ⟨c,h⟩ := ok
  exact ⟨c ∘ forget,fun w => by simp only [Function.comp_apply,refine]; exact h w⟩
end Protocol

namespace Protocol
variable {X Y Q M O I : Type}
variable (ask : Y → Q) (send : Q → X → M) (family : I → X → Y → O)

-- Freeze the encoder, permit a different decoder for each later contract.
def Ready := ∀ i, Exact ask send (family i)

def profile (q : Q) (x : X) := fun i => row ask (family i) q x

theorem readyIff [Nonempty O] :
    Ready ask send family ↔
    ∀ q x z, send q x = send q z → profile ask family q x = profile ask family q z := by
  constructor
  · intro h q x z e
    exact funext fun i => least ask send (family i) (h i) q x z e
  · intro h i
    apply (separate ask send _).mpr
    intro y x z e
    exact congrFun (congrFun (h _ x z e) i) ⟨y,rfl⟩

theorem realizeProfile (i : I) (x : X) (y : Y) :
    profile ask family (ask y) x i ⟨y,rfl⟩ = family i x y := rfl

-- A new contract g costs no refinement of the canonical message iff
-- it is already constant within each old response class.
theorem unchanged (g : X → Y → O) :
    (∀ q x z, profile ask family q x = profile ask family q z →
      row ask g q x = row ask g q z) ↔
    ∀ y x z, profile ask family (ask y) x = profile ask family (ask y) z → g x y = g z y := by
  constructor
  · intro h y x z e
    exact congrFun (h _ x z e) ⟨y,rfl⟩
  · intro h q x z e
    funext y
    exact h y.val x z (by rw [y.property]; exact e)
end Protocol
