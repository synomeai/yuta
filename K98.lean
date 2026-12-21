import K98.Holes
namespace Yuta.K98
open K7 Mixed K1
variable {n : Nat} {Γ : Ctx n} {g : PairGoal n} {x y : Term n} {l r : Summary n}

-- A known contribution cannot decrease when the other holes are filled.
def room (Γ : Ctx n) (s : Summary n) := decide (Below s.cost (hi ∘ modes Γ))

theorem upperNecessary (ok : fits Γ l r = true) : room Γ l = true := by
  apply decide_eq_true
  have h := of_decide_eq_true ok
  intro i c
  apply Nat.le_trans _ (h.2 i c)
  change rank ((l.cost i).get c) ≤ rank ((l.cost i).get c + (r.cost i).get c)
  generalize (l.cost i).get c = a
  generalize (r.cost i).get c = b
  cases a <;> cases b <;> decide

-- Only the enclosing occurrence determines whether code is needed.
def ready (ρ : Layout n) (b : Mode) (p : Plan n) :=
  !live b || (emit ρ p).isSome

theorem emitPair (ρ : Layout n) (b c : Mode) (p q : Plan n) :
    (emit ρ (.pack (live b) (live c) p q)).isSome =
      (ready ρ b p && ready ρ c q) := by
  unfold ready
  rw [emit]
  cases live b <;> cases live c <;> cases emit ρ p <;> cases emit ρ q <;> rfl

def executable (Γ : Ctx n) (t : Term n) :=
  ((checkWith exactView Γ t).bind fun z => emit (layout Γ) z.2).isSome

theorem criteria {j : Nat} (ctx : contextOK exactView Γ = true)
    (ty : Has Γ g.ty (.univ j)) (ok : contracts exactView g.ty = true)
    (a : probe Γ g.left x = some l) (b : probe Γ (g.right x) y = some r) :
    executable Γ (.pack g.ty x y) =
      (fits Γ l r && ready (layout Γ) g.b l.plan && ready (layout Γ) g.c r.plan) := by
  unfold executable
  rw [rescan ctx ty ok a b]
  cases fits Γ l r
  · rfl
  · exact emitPair _ _ _ _ _

-- Finite candidate input. Keep the actual terms, not user-supplied summaries.
def second (Γ : Ctx n) (g : PairGoal n) (x : Term n) (l : Summary n) (y : Term n) : Bool :=
  match probe Γ (g.right x) y with
  | none => false
  | some r => fits Γ l r && ready (layout Γ) g.c r.plan

def branch (Γ : Ctx n) (g : PairGoal n) (ys : List (Term n)) (x : Term n) :=
  match probe Γ g.left x with
  | none => []
  | some l =>
    if room Γ l && ready (layout Γ) g.b l.plan then
      (ys.filter (second Γ g x l)).map (Term.pack g.ty x)
    else []

theorem branchExact {j : Nat} (ctx : contextOK exactView Γ = true)
    (ty : Has Γ g.ty (.univ j)) (ok : contracts exactView g.ty = true)
    (a : probe Γ g.left x = some l) (b : probe Γ (g.right x) y = some r) (ys : List (Term n)) :
    Term.pack g.ty x y ∈ branch Γ g ys x ↔
      y ∈ ys ∧ executable Γ (.pack g.ty x y) = true := by
  rw [criteria ctx ty ok a b]
  simp only [branch,a]
  split
  · rename_i h
    have hr := (Bool.and_eq_true _ _ |>.mp h).2
    simp [second,b,hr]
  · rename_i h
    simp only [List.not_mem_nil,false_iff]
    rintro ⟨_,e⟩
    simp only [Bool.and_eq_true] at e
    exact h (by simp [upperNecessary e.1.1,e.1.2])

def candidates (Γ : Ctx n) (g : PairGoal n) (xs ys : List (Term n)) :=
  xs.flatMap (branch Γ g ys)

-- The trust boundary remains the independent K7 check, even for malformed goals.
def solve (Γ : Ctx n) (g : PairGoal n) (xs ys : List (Term n)) :=
  (candidates Γ g xs ys).filter (executable Γ)

theorem rechecked {xs ys : List (Term n)} {t : Term n}
    (h : t ∈ solve Γ g xs ys) : executable Γ t = true :=
  (List.mem_filter.mp h).2

theorem extract (e : executable Γ (.pack g.ty x y) = true) :
    ∃ l r, probe Γ g.left x = some l ∧ probe Γ (g.right x) y = some r := by
  unfold executable checkWith at e
  cases h : contextOK exactView Γ && contracts exactView (.pack g.ty x y) <;> rw [h] at e
  · contradiction
  cases i : inferWith exactView Γ (.pack g.ty x y) <;> rw [i] at e
  · contradiction
  have ht := sound i
  cases g with
  | mk b c A B =>
    unfold PairGoal.ty at *
    cases ht with
    | pack _ hx hy =>
      rw [scan] at e
      cases a : scan exactView Γ x <;> rw [a] at e
      · contradiction
      cases z : scan exactView Γ y <;> rw [z] at e
      · contradiction
      simp only [contracts,Bool.and_eq_true] at h
      rename_i l r
      exact ⟨⟨fun i => hi b * l.1 i,l.2⟩,⟨fun i => hi c * r.1 i,r.2⟩,probeSpec.mpr ⟨h.2.1.2,hx,_,a,rfl⟩,probeSpec.mpr ⟨h.2.2,hy,_,z,rfl⟩⟩

theorem noLoss {j : Nat} (ctx : contextOK exactView Γ = true)
    (ty : Has Γ g.ty (.univ j)) (ok : contracts exactView g.ty = true)
    {xs ys : List (Term n)} (u : x ∈ xs) (v : y ∈ ys)
    (e : executable Γ (.pack g.ty x y) = true) :
    Term.pack g.ty x y ∈ solve Γ g xs ys := by
  obtain ⟨l,r,a,b⟩ := extract e
  exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr
    ⟨x,u,(branchExact ctx ty ok a b ys).mpr ⟨v,e⟩⟩,e⟩
end Yuta.K98
