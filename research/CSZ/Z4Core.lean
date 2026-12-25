import research.CSZ.Z4
import research.CSZ.UsageJoint
import YutaRun.Inline

namespace Z4
open YutaCore YutaUsage ModuleBoundary
variable {n m : Nat}

def terms : Plug Term where
  var := Term.var
  fill := sub
  lookup _ _ := rfl
  keep := sub_id
  nested s t x := sub_sub t s x

def plans : Plug Plan where
  var := Plan.var
  fill := Plan.replace
  lookup _ _ := rfl
  keep := Plan.replace_id
  nested s t x := Plan.replace_comp t s x

def traces : Plug UsageTrace.Word where
  var := UsageTrace.unit
  fill := UsageTrace.plug
  lookup := UsageTrace.left
  keep := UsageTrace.right
  nested := UsageTrace.assoc

theorem beta (σ : Sub n m) (t : Term (n+1)) (a A : Term n) (k : Calls) (b : Mode) :
    Path (sub σ (.app (.lam k b A t) a)) (sub σ (inst t a)) := by
  rw [sub_inst]
  exact .beta

def extend (σ : Sub n m) (x : Term m) : Sub (n+1) m := Fin.cases x σ
theorem cancel (σ : Sub n m) (x : Term m) (A : Term n) :
    sub (extend σ x) (wk A) = sub σ A := by
  unfold wk
  rw [sub_ren]
  rfl

theorem telescope (Γ : Ctx n) (Δ : Ctx m) (b : Mode) (A : Term n)
    (σ : Sub n m) (x : Term m) :
    Maps (.bind Γ b A) Δ (extend σ x) ↔ Maps Γ Δ σ ∧ AtType Δ x (sub σ A) := by
  constructor
  · intro h
    constructor
    · intro i
      have hi := h i.succ
      change AtType Δ (σ i) (sub (extend σ x) (wk (lookup Γ i))) at hi
      rwa [cancel] at hi
    · have hz := h 0
      change AtType Δ x (sub (extend σ x) (wk A)) at hz
      rwa [cancel] at hz
  · rintro ⟨h,hx⟩ i
    cases i using Fin.cases with
    | zero =>
      change AtType Δ x (sub (extend σ x) (wk A))
      rwa [cancel]
    | succ j =>
      change AtType Δ (σ j) (sub (extend σ x) (wk (lookup Γ j)))
      rw [cancel]; exact h j

structure Legal (I O : Interface) (s : Sub O.n I.n) (r : Plan.Images O.n I.n) : Prop where
  images : ∀ i, HasType I.ctx (s i) (sub s (lookup O.ctx i))
  valid : ∀ i, Valid (s i)
  clients : ∀ d, Budget O.ctx d →
    Budget I.ctx (act (Plan.columns r) d) ∧ Supplied I.ctx s r d

variable {I J K : Interface}
theorem characterize (s : Sub J.n I.n) (r : Plan.Images J.n I.n) :
    Legal I J s r ↔ ∃ f : Component I J, f.term = s ∧ f.plan = r := by
  constructor
  · intro h
    have b : Budget J.ctx (ceiling J) := fun _ j => ⟨bounds _ j,Nat.le_refl _⟩
    exact ⟨⟨s,r,⟨J.formed,I.formed,fun i => (h.images i).derives⟩,h.valid,
      fun d hd => (h.clients d hd).1,(h.clients _ b).2⟩,rfl,rfl⟩
  · rintro ⟨f,rfl,rfl⟩
    exact ⟨f.typed.image,f.valid,fun d hd => ⟨f.safe d hd,f.forDemand hd⟩⟩

theorem wiring (f : Component I J) (g : Component J K) :
    (chain f g).term = (network terms).link g.term f.term ∧
    (chain f g).plan = (network plans).link g.plan f.plan := ⟨rfl,rfl⟩

open UsageTrace in
theorem realize (f : Component I J) (g : Component J K) :
    ∃ s t, Models s g.plan ∧ Models t f.plan ∧
      matrix ((network traces).link s t) = Plan.columns (chain f g).plan := by
  obtain ⟨s,hs⟩ := wireExists g.plan
  obtain ⟨t,ht⟩ := wireExists f.plan
  refine ⟨s,t,hs,ht,?_⟩
  change matrix (UsageTrace.plug t ∘ s) = Plan.columns (Plan.replace f.plan ∘ g.plan)
  rw [UsageTrace.compose,matrixPlan hs,matrixPlan ht,Plan.columns_comp]

open YutaRun YutaRun.Binding YutaRun.Meaning
variable {g d w : List Value} {a : Code} {t A : Term K.n} {p : Plan K.n}

theorem staged (f : Component I J) (u : Component J K)
    (sf : Supplies f g d) (su : Supplies u d w)
    (chk : Accepted K.ctx t A p) (e : emit p = some a) :
    ∃ c, emit (p.replace (chain f u).plan) = some c ∧ Agrees (Runs w a) (Runs g c) := by
  obtain ⟨_,em,h⟩ := inline_one e chk.silent su
  obtain ⟨c,ec,l⟩ := inline_one em (u.fill chk).silent sf
  rw [Plan.replace_comp] at ec
  exact ⟨c,ec,h.chain l⟩

#print axioms characterize
#print axioms staged
end Z4
