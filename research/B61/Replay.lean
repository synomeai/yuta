import YutaLang.Laws

namespace B61.Check
open YutaLang YutaLang.Rows YutaLang.Laws YutaLang.Derivation

theorem accepted {op : Equation.Op} {whole : Bool} {g : Goal}
    (h : discharge op whole g = .ok ()) : Checked op whole g := by
  unfold discharge at h
  cases he : derive op g with
  | error => simp [he,bind,Except.bind] at h
  | ok r =>
    cases hm : requireMode r whole with
    | error => simp [he,hm,bind,Except.bind] at h
    | ok p => exact p.down

-- Reuse of a complete replay tree allows different costs. This does not
-- imply that the new implementation fits the checker budget.
def Simulates (old new : Equation.Op) : Prop :=
  ∀ input fuel answer rest, (old input).run fuel = (answer,rest) →
    ∃ fuel' rest', (new input).run fuel' = (answer,rest')

theorem transport {old new : Equation.Op} {whole : Bool} {g : Goal}
    (same : Simulates old new) (h : Checked old whole g) : Checked new whole g := by
  induction h with
  | leaf g fuel rest out run eq =>
    obtain ⟨f,r,hr⟩ := same _ _ _ _ run
    exact .leaf g f r out hr eq
  | split g fuel rest x k run mem nonempty enum _ ih =>
    obtain ⟨f,r,hr⟩ := same _ _ _ _ run
    exact .split g f r x k hr mem nonempty enum ih

theorem forwarding (op : Equation.Op) : Simulates op (Equation.forward op) := by
  intro input fuel answer rest run
  exact ⟨fuel+1, rest, run⟩

theorem reuseForward {op : Equation.Op} {whole : Bool} {g : Goal}
    (ok : discharge op whole g = .ok ()) :
    Checked (Equation.forward op) whole g :=
  transport (forwarding op) (accepted ok)

end B61.Check
