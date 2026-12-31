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

def frame1 (m : YutaUsage.Grant) : Ctx := [⟨m,.univ 0⟩]

theorem frameMap (d : Yuta.Typing.Sig) (m n : YutaUsage.Grant) :
    Maps d Expr.var (frame1 m) (frame1 n) := by
  rintro (_|i) b e
  · cases e
    rw [idRun]
    exact .var (b := ⟨n,.univ 0⟩) rfl
  · simp [frame1] at e

/-- Identical substitution of types, but a previously discardable input is
now linear. Even the constant universe term distinguishes the contexts. -/
theorem typeOnly :
    let g := frame1 (.reuse)
    let h := frame1 (.linear)
    Yuta.Typing.Maps {} Expr.var g h ∧ ¬ Safe {} Expr.var g h := by
  intro g h
  refine ⟨frameMap {} .reuse .linear,?_⟩
  intro safe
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
  exact (by decide : ¬ YutaUsage.Fits (.linear) (zero 0))
    (budget 0 ⟨.linear,.univ 0⟩ rfl)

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

/-- Joined terms have exactly the same normal forms, even without typing. -/
theorem normalizes_iff {t u x : Expr} (j : Join t u) :
    Normalizes t x ↔ Normalizes u x := by
  have move {a b : Expr} (h : Join a b) (n : Normalizes a x) : Normalizes b x := by
    obtain ⟨_,l,r⟩ := h.symm.trans n.1.join
    cases irreducibleFixed n.2 r
    exact ⟨l,n.2⟩
  exact ⟨move j,move j.symm⟩

/-- No normalization algorithm in the statement. The actual argument
types are also substituted. -/
theorem solutions (ok : Declared d) (formed : Formed d h)
    (j : Types d g t A) (a : Maps d s g h) :
    ∃ x, Normalizes (run s t) x ∧ ∀ y, Normalizes (run s t) y → y = x :=
  uniqueNF (Yuta.Typing.strong ok formed (Yuta.Typing.substitution ok.tidy j a))

theorem normalTests (ok : Declared d) (formed : Formed d h)
    (a : Maps d s g h) :
    Exchange d g s r ↔ ∀ t A, Types d g t A →
      ∃ x, Normalizes (run s t) x ∧ Normalizes (run r t) x := by
  constructor
  · intro e t A j
    obtain ⟨x,n,_⟩ := solutions ok formed j a
    have p := e t A j Expr.var
    simp only [idRun,id_eq] at p
    exact ⟨x,n,(normalizes_iff p).mp n⟩
  · intro tests t A j q
    obtain ⟨_,l,r⟩ := tests t A j
    exact Join.runBoth ⟨_,l.1,r.1⟩ q
end Yuta.Four
