import YutaLang.Laws

namespace B61.Check
open YutaLang YutaLang.Rows YutaLang.Laws

private theorem eachStep {f : α → β → Except String α} {a b : α} {xs : List β}
    (ok : xs.foldlM f a = .ok b) :
    ∀ x ∈ xs, ∃ u v, f u x = .ok v := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldlM_cons] at ok
    cases h : f a x with
    | error e => simp [h,bind,Except.bind] at ok
    | ok c =>
      rw [h] at ok
      intro y hy
      rcases List.mem_cons.mp hy with rfl | mem
      · exact ⟨a,c,h⟩
      · exact ih ok y mem

def specialize (g : Goal) (x name : String) : Goal :=
  let sub := replace (.call x []) (.call name [])
  {g with input := sub g.input, output := sub g.output, vars := g.vars.erase x}

-- Evidence about the actual bounded algorithm. A successful visit supplies
-- all children of a requested split, not a single successful path.
inductive Checked (op : Equation.Op) (whole : Bool) : Goal → Prop where
  | leaf (g : Goal) (fuel rest out) :
      (op g.input).run fuel = (.ok (out,whole),rest) →
      (out == g.output) = true → Checked op whole g
  | split (g : Goal) (fuel rest x k) :
      (op g.input).run fuel = (.error (.need x k),rest) →
      x ∈ g.vars → k.root.ctors.isEmpty = false →
      k.root.decl.shape.rows.all List.isEmpty = true →
      (∀ name ∈ k.root.ctors, Checked op whole (specialize g x name)) →
      Checked op whole g

theorem allBranches {op : Equation.Op} {whole : Bool} {n g fuel left r}
    (ok : discharge.visit op whole n g fuel left = .ok r) : Checked op whole g := by
  induction n generalizing g fuel left r with
  | zero => rw [discharge.visit] at ok; contradiction
  | succ n ih =>
    rw [discharge.visit] at ok
    rcases h : (op g.input).run fuel with ⟨answer,rest⟩
    rw [h] at ok
    cases answer with
    | ok pair =>
      rcases pair with ⟨out,mode⟩
      by_cases m : mode = whole
      · subst mode
        by_cases val : (out == g.output) = true
        · exact .leaf g fuel rest out h val
        · simp [val,bind,Except.bind,throw] at ok
      · simp [m,bind,Except.bind,throw] at ok
    | error e =>
      cases e with
      | failed => contradiction
      | need x k =>
        by_cases mem : x ∈ g.vars
        · by_cases valid : (!k.root.ctors.isEmpty && k.root.decl.shape.rows.all List.isEmpty) = true
          · by_cases bound : k.root.ctors.length ≤ left
            · simp only [List.contains_iff_mem, mem, valid, bound, ite_true, bind, Except.bind] at ok
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at valid
              apply Checked.split g fuel rest x k h mem valid.1 valid.2
              intro name member
              obtain ⟨⟨u,v⟩,w,step⟩ := eachStep ok name member
              exact ih step
            · simp [mem,valid,bound,bind,Except.bind,throw] at ok
          · simp [mem,valid,bind,Except.bind,throw] at ok
        · simp [mem,bind,Except.bind,throw] at ok

theorem accepted {op : Equation.Op} {whole : Bool} {g : Goal}
    (h : discharge op whole g = .ok ()) : Checked op whole g := by
  unfold discharge at h
  cases he : discharge.visit op whole (g.vars.length+1) g 65536 4096 with
  | error => simp [he,bind,Except.bind] at h
  | ok r => exact allBranches he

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
