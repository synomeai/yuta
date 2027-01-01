import Yuta.Surface_Kernel

namespace Surface.Env

/-- A checked prefix may be shared by arbitrarily many different suffixes.
This includes failure of the new suffix and equality of the resulting log. -/
theorem resume_eq {base saved : Env} {prior : List Made}
    (accepted : base.checkChunk prior = some saved) (suffix : List Made) :
    base.checkChunk (prior ++ suffix) = saved.checkChunk suffix := by
  unfold checkChunk at *
  rw [List.foldlM_append,accepted]
  rfl

-- A trusted log records the input of each push. Env.know also appends
-- entries, so an arbitrary log cannot by itself certify this invariant.
private abbrev Log := List (Made × Yuta.Term.Env × Kernel)
private theorem history {base d : Env} (xs : List Made)
    (accepted : base.checkChunk xs = some d) (change : Made → Made)
    (hit : ∀ i, (change i == i) = true → change i = i) :
    ∃ old : Log, d.log = old.reverse ++ base.log ∧ old.map Prod.fst = xs ∧
      reviseFrom d old change = base.checkChunk (xs.map change) := by
  unfold checkChunk at *
  induction xs generalizing base with
  | nil =>
    simp only [List.foldlM_nil,Option.pure_def,Option.some.injEq] at accepted
    subst d
    exact ⟨[],rfl,rfl,rfl⟩
  | cons i xs ih =>
    rw [List.foldlM_cons] at accepted
    cases h : base.push i with
    | none => rw [h] at accepted; contradiction
    | some next =>
      rw [h] at accepted
      obtain ⟨old,log,names,eq⟩ := ih accepted
      have hn : next.log = (i,base.toEnv,base.kernel)::base.log := by
        unfold push at h
        cases q : base.kernel.push i <;> rw [q] at h <;> cases h <;> rfl
      refine ⟨(i,base.toEnv,base.kernel)::old,by simp [log,hn],by simp [names],?_⟩
      unfold reviseFrom
      rw [List.takeWhile_cons]
      by_cases same : (change i == i) = true
      · simp only [same,ite_true,List.length_cons,List.drop_succ_cons,Nat.succ_sub_succ,
          List.map_cons]
        rw [hit i same,List.foldlM_cons,h]
        exact eq
      · rw [ite_eq_right same]
        have back : d.log.drop (old.length + 1) = base.log := by
          rw [log,hn]
          simpa using (List.drop_left (l₁ := old.reverse ++ [(i,base.toEnv,base.kernel)]) (l₂ := base.log))
        simp only [List.length_nil,List.drop_zero,List.length_cons,Nat.sub_zero,back,names,checkChunk]

theorem revise_eq {base d : Env} {xs : List Made} (empty : base.log = [])
    (accepted : base.checkChunk xs = some d) (change : Made → Made)
    (hit : ∀ i, (change i == i) = true → change i = i) :
    d.revise change = base.checkChunk (xs.map change) := by
  obtain ⟨old,log,_,eq⟩ := history xs accepted change hit
  rw [empty,List.append_nil] at log
  unfold revise
  rwa [log,List.reverse_reverse]

-- Retyping a constant leaves aliases, bodies and modes alone. BEq Alias
-- deliberately ignores the table, so don't assume LawfulBEq Made.
def retype (f : String → Option Yuta.Term.Expr) : Made → Made
  | .const k b body =>
    match f k with
    | some ty => .const k {b with ty} body
    | none => .const k b body
  | i => i

theorem retype_eq {base d : Env} {xs : List Made} (empty : base.log = [])
    (accepted : base.checkChunk xs = some d) (f : String → Option Yuta.Term.Expr) :
    d.revise (retype f) = base.checkChunk (xs.map (retype f)) := by
  apply revise_eq empty accepted
  intro i eq
  cases i with
  | data => rfl
  | const k b body =>
    cases h : f k with
    | none => simp [retype,h]
    | some ty =>
      simp only [retype,h] at eq ⊢
      change (_ && ((_ && (ty == b.ty)) && _)) = true at eq
      simp only [Bool.and_eq_true] at eq
      exact congrArg (fun t => Made.const k {b with ty := t} body)
        (eq_of_beq eq.2.1.2)

#print axioms resume_eq
#print axioms retype_eq
end Surface.Env
