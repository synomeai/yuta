import YutaRun.Eliminate

namespace YutaRun.Direct.Elim
open Meaning

theorem unpack_sound {d : Decl} {v : Value} {j : Tag d} {xs : List Value}
    (h : unpack d v = .ok (j,xs)) :
    v = node d j xs ∧ xs.length = (row d j).length := by
  unfold unpack at h
  dsimp only at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl,rfl⟩ := h
  rename_i capEq ok
  have rev := congrArg List.reverse capEq
  simp at rev
  exact ⟨by rw [rev]; exact congrArg (fun c => Value.closure true c _) ok.1,ok.2⟩

def accepts (d : Decl) (pay : Value → Bool) : Nat → Value → Bool
  | 0,_ => false
  | n+1,v =>
    match unpack d v with
    | .error _ => false
    | .ok (j,xs) => ((row d j).zip xs).all fun
      | (.param,x) => pay x && live x
      | (.child,x) => accepts d pay n x

theorem accepts_sound {d : Decl} {P : Value → Prop} {pay : Value → Bool}
    (hp : ∀ x, pay x = true → P x) (n : Nat) (v : Value)
    (h : accepts d pay n v = true) : Built d P v := by
  induction n generalizing v with
  | zero => contradiction
  | succ n ih =>
    rw [accepts] at h
    split at h
    · contradiction
    rename_i j xs hu
    obtain ⟨rfl,len⟩ := unpack_sound hu
    have all := List.all_eq_true.mp h
    apply Built.make j xs len
    · intro x hx
      have ⟨p,l⟩ := Bool.and_eq_true_iff.mp (all (.param,x) hx)
      exact ⟨hp x p,l⟩
    · exact fun x hx => ih x (all (.child,x) hx)

end YutaRun.Direct.Elim
