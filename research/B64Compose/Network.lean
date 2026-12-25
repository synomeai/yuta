import research.B64Compose.Routing

namespace B64Compose
open YutaCore YutaUsage YutaRun B64Derive

abbrev Run := Nat → Value → YutaRun.E Value

def Correct (f : Run) (P Q : Inv) :=
  ∀ {x v w}, Packet x v w → P x →
    ∃ y z, Q y ∧ Packet y z w ∧ ∃ m, ∀ k ≥ m, f k v = .ok z

variable {f g : Run} {P Q R S : Inv}

theorem ofChain {n} {Γ : Ctx n} {A B : Term n} {a h} {p : Chain Γ A B}
    (base : Ambient Γ a h) (ready : Chain.Ready a p P Q) :
    Correct (fun k => Chain.drive k h p) P Q :=
  fun input pre => Chain.automatic base ready input pre

theorem series (l : Correct f P Q) (r : Correct g Q R) :
    Correct (fun k v => do g k (← f k v)) P R := by
  intro x v w input pre
  obtain ⟨_,_,mid,p,i,hi⟩ := l input pre
  obtain ⟨y,z,post,out,j,hj⟩ := r p mid
  refine ⟨y,z,post,out,max i j,fun k hk => ?_⟩
  dsimp only
  rw [hi k (by omega)]
  exact hj k (by omega)

theorem branch (flag : Bool) (l : Correct f P Q) (r : Correct g P Q) :
    Correct (if flag then f else g) P Q := by cases flag <;> assumption

def both (P R : Inv) : Inv := fun t => ∃ x y, t = .pair lin lin x y ∧ P x ∧ R y

def parallel (f g : Run) (k : Nat) : Value → YutaRun.E Value
  | .pair a b => do return .pair (← f k a) (← g k b)
  | _ => .error "expected a pair"

theorem parallelSafe (l : Correct f P Q) (r : Correct g R S) :
    Correct (parallel f g) (both P R) (both Q S) := by
  rintro _ v w ⟨sim,own⟩ ⟨x,y,rfl,px,py⟩
  cases sim with
  | pair sx sy =>
    rename_i a b
    have parts (μ : Measure) : ∃ t : Nat × Nat,
        Own μ a t.1 ∧ Own μ b t.2 ∧ w μ = t.1 + t.2 := by
      have hv := own μ
      generalize w μ = k at hv ⊢
      cases hv with
      | pair u v => exact ⟨(_,_),u,v,rfl⟩
    let t := fun μ => Classical.choose (parts μ)
    have ht (μ) : Own μ a (t μ).1 ∧ Own μ b (t μ).2 ∧ w μ = (t μ).1 + (t μ).2 :=
      Classical.choose_spec (parts μ)
    obtain ⟨u,c,qu,pc,i,hi⟩ := l (w := fun μ => (t μ).1) ⟨sx,fun μ => (ht μ).1⟩ px
    obtain ⟨z,d,sz,pd,j,hj⟩ := r (w := fun μ => (t μ).2) ⟨sy,fun μ => (ht μ).2.1⟩ py
    refine ⟨_,.pair c d,⟨u,z,rfl,qu,sz⟩,⟨.pair pc.sim pd.sim,?_⟩,max i j,?_⟩
    · intro μ
      rw [(ht μ).2.2]
      exact .pair (pc.own μ) (pd.own μ)
    · intro k hk
      rw [parallel,hi k (by omega),hj k (by omega)]
      rfl

end B64Compose
