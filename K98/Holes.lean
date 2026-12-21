import K7

namespace Yuta.K98
open K7 Mixed K1
variable {n m : Nat} {Γ : Ctx n} {Δ : Ctx m}

-- The context is shared. A hole does not own the whole context.
structure Goal (n : Nat) where
  mode : Mode
  target : Term n

structure Summary (n : Nat) where
  cost : Demand n
  plan : Plan n

def probe (Γ : Ctx n) (g : Goal n) (t : Term n) : Option (Summary n) := do
  guard (contracts exactView t)
  let A ← infer Γ t
  guard (A = g.target)
  let (d,p) ← scan exactView Γ t
  return ⟨fun i => hi g.mode * d i,p⟩

theorem probeSpec {g : Goal n} {t : Term n} {s : Summary n} :
    probe Γ g t = some s ↔ contracts exactView t = true ∧ Has Γ t g.target ∧
      ∃ d, scan exactView Γ t = some (d,s.plan) ∧ s.cost = fun i => hi g.mode * d i := by
  have ty : Has Γ t g.target ↔ infer Γ t = some g.target := ⟨complete,sound⟩
  rw [ty]
  cases s
  unfold probe
  cases contracts exactView t
  · exact iff_of_false (by intro e; contradiction) (by simp)
  simp [guard]
  cases infer Γ t <;> simp
  rename_i A
  by_cases h : A = g.target
  · subst A
    cases scan exactView Γ t with
    | none => simp
    | some z => cases z; simp [eq_comm,and_comm]
  · simp [h]; intro e; contradiction

-- The second hole's expected type mentions the first hole.
structure PairGoal (n : Nat) where
  b : Mode
  c : Mode
  A : Term n
  B : Term (n+1)

def PairGoal.ty (g : PairGoal n) := Term.sigma g.b g.c g.A g.B
def PairGoal.left (g : PairGoal n) : Goal n := ⟨g.b,g.A⟩
def PairGoal.right (g : PairGoal n) (x : Term n) : Goal n := ⟨g.c,inst g.B x⟩

variable {g : PairGoal n} {x y : Term n} {l r : Summary n}

theorem fill {t T : Term (n+2)} (body : Has (.bind (.bind Γ g.b g.A) g.c g.B) t T)
    (a : probe Γ g.left x = some l) (b : probe Γ (g.right x) y = some r) :
    Has Γ (unpack t x y) (unpack T x y) :=
  body.subst (plugBoth (probeSpec.mp a).2.1 (probeSpec.mp b).2.1)

theorem costPlan (a : probe Γ g.left x = some l) (b : probe Γ (g.right x) y = some r) :
    scan exactView Γ (.pack g.ty x y) =
      some (fun i => l.cost i + r.cost i,.pack (live g.b) (live g.c) l.plan r.plan) := by
  obtain ⟨u,p,e⟩ := (probeSpec.mp a).2.2
  obtain ⟨v,q,f⟩ := (probeSpec.mp b).2.2
  rw [e,f]
  simp only [scan,PairGoal.ty,exactView,p,q]
  rfl

def fits (Γ : Ctx n) (l r : Summary n) :=
  let d := fun i => l.cost i + r.cost i
  decide (Below (lo ∘ modes Γ) d ∧ Below d (hi ∘ modes Γ))

theorem rescan {j : Nat} (ctx : contextOK exactView Γ = true)
    (ty : Has Γ g.ty (.univ j)) (ok : contracts exactView g.ty = true)
    (a : probe Γ g.left x = some l) (b : probe Γ (g.right x) y = some r) :
    checkWith exactView Γ (.pack g.ty x y) =
      if fits Γ l r then some (g.ty,.pack (live g.b) (live g.c) l.plan r.plan) else none := by
  have h : Has Γ (.pack g.ty x y) g.ty :=
    .pack ty (probeSpec.mp a).2.1 (probeSpec.mp b).2.1
  have c : contracts exactView (.pack g.ty x y) = true := by
    simp only [contracts,ok,(probeSpec.mp a).1,(probeSpec.mp b).1]; rfl
  have i := complete h
  unfold infer at i
  unfold checkWith
  rw [ctx,c,i,costPlan a b]
  unfold fits
  simp [guard]; split <;> rfl

end Yuta.K98
