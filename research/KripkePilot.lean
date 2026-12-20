import K2

/-! Weak-head reducibility for the simply shaped fragment of K2.
    The auxiliary shapes do not follow from arbitrary dependent typing. -/
namespace Yuta.K2.Conv.KripkePilot

inductive Shape where
  | base
  | fn (a b : Shape)

inductive Neutral : Term n → Prop where
  | var : Neutral (.var i)
  | app : Neutral f → Neutral (.app f x)

inductive Weak : Term n → Prop where
  | stuck : Neutral t → Weak t
  | lam : Weak (.lam k b a t)
  | univ : Weak (.univ i)
  | pi : Weak (.pi k b a t)
  | expand : Head t b u → Weak u → Weak t

def Red : Shape → {n : Nat} → Term n → Prop
  | .base, _, t => Weak t
  | .fn A B, n, t => Weak t ∧
    ∀ {m : Nat} (ρ : Ren n m) (x : Term m), Red A x → Red B (.app (ren ρ t) x)

variable {n m : Nat} {t u : Term n} {A : Shape}

theorem neutralRen (p : Neutral t) (ρ : Ren n m) : Neutral (ren ρ t) := by
  induction p with
  | var => exact .var
  | app _ ih => exact .app ih

theorem headRen (p : Head t b u) (ρ : Ren n m) : Head (ren ρ t) b (ren ρ u) := by
  induction p with
  | beta => rw [ren_inst]; exact .beta
  | fn _ ih => exact .fn ih

theorem weakRen (p : Weak t) (ρ : Ren n m) : Weak (ren ρ t) := by
  induction p with
  | stuck h => exact .stuck (neutralRen h ρ)
  | expand h _ ih => exact .expand (headRen h ρ) ih
  | lam => exact .lam
  | univ => exact .univ
  | pi => exact .pi

theorem future (p : Red A t) (ρ : Ren n m) : Red A (ren ρ t) := by
  cases A with
  | base => exact weakRen p ρ
  | fn a b =>
    rw [Red] at p ⊢
    refine ⟨weakRen p.1 ρ,?_⟩
    intro l θ x h
    rw [ren_ren]
    exact p.2 _ x h

theorem variableRed (h : Neutral t) : Red A t := by
  induction A generalizing n with
  | base => exact Weak.stuck h
  | fn _ _ _ ih =>
    rw [Red]
    exact ⟨.stuck h,fun ρ _ _ => ih (.app (neutralRen h ρ))⟩

theorem backward (s : Head t b u) (h : Red A u) : Red A t := by
  induction A generalizing n with
  | base => exact Weak.expand s h
  | fn _ _ _ ih =>
    rw [Red] at h ⊢
    exact ⟨.expand s h.1,fun ρ x p => ih (.fn (headRen s ρ)) (h.2 ρ x p)⟩

abbrev Shapes (n : Nat) := Fin n → Shape
inductive Simple : {n : Nat} → Shapes n → Term n → Shape → Prop where
  | var : Simple G (.var i) (G i)
  | univ : Simple G (.univ i) .base
  | pi : Simple G (.pi k b a body) .base
  | lam : Simple (Fin.cases a G) body c → Simple G (.lam k b X body) (.fn a c)
  | app : Simple G f (.fn a c) → Simple G x a → Simple G (.app f x) c

theorem fundamental {G : Shapes n} (h : Simple G t A) (σ : Sub n m)
    (env : ∀ i, Red (G i) (σ i)) : Red A (sub σ t) := by
  induction h generalizing m with
  | var => exact env _
  | univ => exact Weak.univ
  | pi => exact Weak.pi
  | lam _ ih =>
    rw [Red]
    refine ⟨.lam,?_⟩
    intro l ρ x hx
    apply backward Head.beta
    simp only [inst,sub_ren,sub_sub]
    apply ih
    intro i
    cases i using Fin.cases with
    | zero => exact hx
    | succ i =>
      simp only [Fin.cases_succ,under,Function.comp_apply,wk,sub_ren]
      have e := sub_ren Term.var ρ (σ i)
      rw [sub_id] at e
      rw [show ((single x ∘ up ρ) ∘ Fin.succ) = Term.var ∘ ρ from rfl, ← e]
      exact future (env i) ρ
  | app _ _ f x =>
    have r := f σ env
    rw [Red] at r
    simpa only [ren_id,sub] using r.2 id _ (x σ env)

theorem normal {G : Shapes n} (h : Simple G t A) : Weak t := by
  have a := fundamental h Term.var (fun _ => variableRed .var)
  rw [sub_id] at a
  cases A with
  | base => exact a
  | fn => rw [Red] at a; exact a.1

end Yuta.K2.Conv.KripkePilot
