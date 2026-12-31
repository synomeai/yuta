import research.Computation

/-! UK-H64. Use the production relations directly. A context is a telescope,
not a list of independent requests. These results concern local substitutions
at fixed signature. They make no decision about provider selection. -/
namespace Yuta.Four
open Yuta.Term Yuta.Metatheory Surface Yuta.Decision.Total
open Yuta.Typing (Types Maps Tidy Declared Formed)
variable {d : Yuta.Typing.Sig} {g h k : Ctx} {s r q : Sub} {t A : Expr}

/-- Reconstruct the typed substitutions by testing preservation. -/
theorem maps_iff (ok : Tidy d) :
    Maps d s g h ↔ ∀ t A, Types d g t A → Types d h (run s t) (run s A) := by
  refine ⟨fun m _ _ j => Yuta.Typing.substitution ok j m,?_⟩
  intro all i b found
  simpa only [runVar] using all _ _ (.var found)

theorem identity (d : Yuta.Typing.Sig) (g : Ctx) : Maps d Expr.var g g := by
  intro i b found
  rw [idRun]
  exact .var found

theorem compose (ok : Tidy d) (a : Maps d s g h) (b : Maps d r h k) :
    Maps d (run r ∘ s) g k := by
  intro i x found
  simpa only [runRun,Function.comp_apply] using Yuta.Typing.substitution ok (a i x found) b

/-- The type demand for one hole after two fillings is the same as the
demand passed back through each filling in reverse order. -/
def need (s : Sub) (P : Expr → Prop) (t : Expr) := P (run s t)

theorem residual (P : Expr → Prop) : need (run r ∘ s) P = need s (need r P) := by
  funext t
  simp only [need,runRun]

/-- The cost of a term belongs to the judgment. -/
def Paid (d : Yuta.Typing.Sig) (g : Ctx) (t A : Expr) :=
  Types d g t A ∧ ∃ u, Yuta.Typing.Spends (Yuta.Typing.flat d) g t u ∧ Yuta.Typing.Budget (Yuta.Typing.frame d g) u

def Safe (d : Yuta.Typing.Sig) (s : Sub) (g h : Ctx) :=
  ∀ t A, Paid d g t A → Paid d h (run s t) (run s A)

theorem Safe.comp (a : Safe d s g h) (b : Safe d r h k) : Safe d (run r ∘ s) g k := by
  intro t A paid
  simpa only [runRun] using b _ _ (a t A paid)

def frame1 (m : YutaUsage.Mode) : Ctx := [⟨m,.univ 0⟩]

/-- Identical substitution of types, but a previously discardable input is
now linear. Even the constant universe term distinguishes the contexts. -/
theorem typeOnly :
    let g := frame1 (.pass .reuse)
    let h := frame1 (.pass .linear)
    Yuta.Typing.Maps {} Expr.var g h ∧ ¬ Safe {} Expr.var g h := by
  intro g h
  constructor
  · intro i b f
    cases i with
    | zero =>
      cases f
      rw [idRun]
      exact .var (b := ⟨.pass .linear,.univ 0⟩) rfl
    | succ i => simp [g,frame1] at f
  · intro safe
    have p : Paid {} g (.univ 0) (.univ 1) := by
      refine ⟨.univ,zero,.univ,?_⟩
      intro i b e
      change g[i]? = some b at e
      cases i with
      | zero => cases e; decide
      | succ i => simp [g,frame1] at e
    obtain ⟨_,u,sp,budget⟩ := safe _ _ p
    rw [idRun] at sp
    cases sp
    exact (by decide : ¬ YutaUsage.Fits (.pass .linear) (zero 0))
      (budget 0 ⟨.pass .linear,.univ 0⟩ rfl)

/-- A replacement is tested by every typed user, then by every further
substitution. Variables themselves are legitimate type-level tests. -/
def Exchange (d : Yuta.Typing.Sig) (g : Ctx) (s r : Sub) :=
  ∀ t A, Types d g t A → ∀ q : Sub, Join (run q (run s t)) (run q (run r t))

def cut (g : Ctx) (s : Sub) : Sub := fun i => if i < g.length then s i else .univ 0

theorem cut_run (j : Types d g t A) (s : Sub) : run (cut g s) t = run s t := by
  conv => rhs; rw [← Yuta.Typing.typedFixed j (cut g Expr.var) fun _ lt => ite_eq_left lt]
  rw [runRun]
  congr 1
  funext i
  simp only [Function.comp_apply,cut]
  split <;> simp [runUniv]

theorem readJoin (agree : ∀ i, Machine.Reads t i → Join (s i) (r i)) :
    Join (run s t) (run r t) :=
  (Machine.joinPlace r t s agree).trans (Machine.joinPlace r t r fun _ _ => .refl _).symm

theorem exchange_iff :
    Exchange d g s r ↔ ∀ i, i < g.length → Join (s i) (r i) := by
  constructor
  · intro clients i lt
    have p := clients _ _ (.var (List.getElem?_eq_getElem lt)) Expr.var
    simpa only [idRun,id_eq,runVar] using p
  · intro point t A j q
    rw [← cut_run j s,← cut_run j r]
    apply Join.runBoth
    apply readJoin
    intro i _
    unfold cut
    split
    · exact point i ‹_›
    · exact .refl _

theorem equalNormal {t u x y : Expr} (j : Join t u)
    (a : Normalizes t x) (b : Normalizes u y) : x = y := by
  obtain ⟨_,l,r⟩ := a.1.join.symm.trans (j.trans b.1.join)
  exact (irreducibleFixed a.2 l).trans (irreducibleFixed b.2 r).symm

/-- No normalization algorithm in the statement. The actual argument
types are also substituted. -/
theorem solutions (ok : Declared d) (formed : Formed d h)
    (j : Types d g t A) (a : Maps d s g h) :
    ∃ x, Normalizes (run s t) x ∧ ∀ y, Normalizes (run s t) y → y = x := by
  have sn := Yuta.Typing.strong ok formed (Yuta.Typing.substitution ok.tidy j a)
  exact ⟨_,nfSpec sn,fun _ b => normalUnique b (nfSpec sn)⟩

theorem normalTests (ok : Declared d) (formed : Formed d h)
    (a : Maps d s g h) (b : Maps d r g h) :
    Exchange d g s r ↔ ∀ t A, Types d g t A →
      ∃ x, Normalizes (run s t) x ∧ Normalizes (run r t) x := by
  constructor
  · intro e t A j
    obtain ⟨x,n,_⟩ := solutions ok formed j a
    obtain ⟨y,m,_⟩ := solutions ok formed j b
    have p := e t A j Expr.var
    simp only [idRun,id_eq] at p
    cases equalNormal p n m
    exact ⟨x,n,m⟩
  · intro tests t A j q
    obtain ⟨_,l,r⟩ := tests t A j
    exact (l.1.join.trans r.1.join.symm).runBoth q
end Yuta.Four
