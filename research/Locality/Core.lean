import research.CompositionOrigin.Incidence

/-! A boundary is a family of successful tests. Use the existing incidence
preorder for both state updates and implementation replacement. -/
namespace Locality
open CompositionOrigin.Incidence
variable {X C Y D : Type} (R : X → C → Prop) (S : Y → D → Prop)

def Safe (P : X → Prop) := ∀ x y, le R x y → P x → P y

/-- The intermediate specification can be checked independently on the
two sides. The canonical one is the least safe extension of A. -/
theorem interpolate (A B : X → Prop) :
    (∀ x y, A x → le R x y → B y) ↔
    ∃ I : X → Prop, Safe R I ∧ (∀ x, A x → I x) ∧ (∀ y, I y → B y) := by
  constructor
  · intro h
    refine ⟨up R A, ?_, fun x a => ⟨x,a,fun _ e => e⟩, ?_⟩
    · rintro x y xy ⟨z,a,zx⟩
      exact ⟨z,a,fun c e => xy c (zx c e)⟩
    · rintro y ⟨x,a,e⟩
      exact h x y a e
  · rintro ⟨I,s,u,v⟩ x y a e
    exact v y (s x y e (u x a))

/-- Independent upgrades of a provider and its client. -/
theorem link {p q : X} {f g : X → Y} (provider : le R p q)
    (client : Mono R S f) (upgrade : ∀ x, le S (f x) (g x)) :
    le S (f p) (g q) := fun d h => upgrade q d (client p q provider d h)

/-- Merely transmitting positive evidence in one direction does not
suffice to transport replacement through a context. -/
theorem oneWay :
    let r := fun (_ d : Bool) => d = true
    let s := fun (x d : Bool) => d = true ∨ x = d
    (∀ x d, r x d → s (id x) d) ∧ ¬ Mono r s id := by
  exact ⟨fun _ _ h => .inl h,fun m => by
    have bad := m false true (fun _ e => e) false (.inr rfl)
    cases bad <;> contradiction⟩

section Frame
variable {H V F : Type} (add : H → F → H) (run : H → Option (V × H))

def accepts (o : Option (V × H)) (Q : V → H → Prop) :=
  ∃ v k, o = some (v,k) ∧ Q v k

def framed (Q : V → H → Prop) (f : F) (v : V) (h : H) :=
  ∃ k, h = add k f ∧ Q v k

/-- Compare the expected framed outcome with the actual larger run.
Failure on the small state imposes no obligation. -/
def LocalRun := ∀ h f,
  le accepts ((run h).map fun z => (z.1,add z.2 f)) (run (add h f))

theorem exactFrame : LocalRun add run ↔
    ∀ h v k, run h = some (v,k) → ∀ f, run (add h f) = some (v,add k f) := by
  constructor
  · intro l h v k e f
    obtain ⟨w,j,b,rfl,rfl⟩ := l h f (fun w j => v = w ∧ add k f = j)
      ⟨v,add k f,by rw [e]; rfl,rfl,rfl⟩
    exact b
  · intro l h f Q a
    obtain ⟨w,j,b,q⟩ := a
    cases e : run h with
    | none => simp [e] at b
    | some z =>
      rcases z with ⟨v,k⟩
      simp [e] at b
      obtain ⟨rfl,rfl⟩ := b
      exact ⟨_,_,l h v k e f,q⟩

theorem frameRule : LocalRun add run ↔
    ∀ h Q, accepts (run h) Q → ∀ f, accepts (run (add h f)) (framed add Q f) := by
  rw [exactFrame]
  constructor
  · rintro l h Q ⟨v,k,e,q⟩ f
    exact ⟨_,_,l h v k e f,k,rfl,q⟩
  · intro l h v k e f
    obtain ⟨w,j,b,t,rfl,rfl,rfl⟩ := l h (fun w t => v = w ∧ k = t) ⟨_,_,e,rfl,rfl⟩ f
    exact b
end Frame
end Locality
