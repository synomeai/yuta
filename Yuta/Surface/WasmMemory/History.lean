import Yuta.Surface.WasmMemory.Schedule
namespace Surface.Wasm.Memory.Path
open Pool

def Dead (a : Facts) (r : Nat) := r ∈ a.retired ∧ a.roots.lookup r = none

structure History (a b : Facts) : Prop where
  log : a.log ⊆ b.log
  dead : ∀ r, Dead a r → Dead b r

variable {a b t : Facts} {ts : Types} {r v : Nat} {ds : List Nat} {xs : List Operand}
  {row : Row} {defs : Shapes}

theorem History.refl (a : Facts) : History a a :=
  ⟨List.Subset.refl _, fun _ h => h⟩
theorem History.trans (x : History a b) (y : History b t) : History a t :=
  ⟨List.Subset.trans x.log y.log,fun r d => y.dead r (x.dead r d)⟩

theorem removed (a : Facts) (r : Nat) (e : Event) : Dead (a.retire r e) r := by
  refine ⟨by simp [Facts.retire],?_⟩
  simp only [Facts.retire]
  induction a.roots with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨k,x⟩ := p
    by_cases h : k = r
    · simp [h,ih]
    · simp [h,beq_eq_false_iff_ne.mpr (Ne.symm h),List.lookup_cons,ih]

theorem retire_history (a : Facts) (r : Nat) (e : Event) : History a (a.retire r e) := by
  refine ⟨fun _ m => List.mem_cons_of_mem _ m,?_⟩
  rintro k ⟨m,h⟩
  refine ⟨List.mem_cons_of_mem _ m,?_⟩
  simp only [Facts.retire]
  generalize a.roots = l at *
  induction l with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨j,x⟩ := p
    by_cases eq : k = j
    · simp [eq] at h
    · simp only [List.lookup_cons,beq_eq_false_iff_ne.mpr eq] at h
      by_cases d : j = r <;> simp [d,List.lookup_cons,beq_eq_false_iff_ne.mpr eq,ih h]

theorem bind_history {k : Root} (e : a.bind v k = .ok b) : History a b := by
  unfold Facts.bind at e
  split at e
  · next scalar =>
      cases e
      refine ⟨fun _ m => List.mem_cons_of_mem _ m,?_⟩
      rintro j ⟨m,h⟩
      have ne : j ≠ v := by rintro rfl; simp [Facts.scalar,m] at scalar
      exact ⟨m,by simp [List.lookup_cons,beq_eq_false_iff_ne.mpr ne,h]⟩
  · contradiction

theorem test_bind {α β : Type} {job : Test α} {f : α → Test β} {y : β}
    (e : (job >>= f) = .ok y) : ∃ x, job = .ok x ∧ f x = .ok y := by
  cases job with
  | error => contradiction
  | ok x => exact ⟨x,rfl,e⟩

theorem history_loop {α : Type} {ls : List α} {step : α → Facts → Test (ForInStep Facts)}
    (e : forIn ls a step = .ok b)
    (one : ∀ x p y, step x p = .ok y → ∃ q, y = .yield q ∧ History p q) : History a b := by
  induction ls generalizing a with
  | nil => rw [List.forIn_nil] at e; cases e; exact .refl _
  | cons x ls ih =>
    rw [List.forIn_cons] at e
    obtain ⟨r,d,u⟩ := test_bind e
    obtain ⟨q,rfl,h⟩ := one x a r d
    exact h.trans (ih u)

theorem move_history (e : move defs a row xs = .ok b) : History a b := by
  unfold move at e
  dsimp only at e
  split at e
  · obtain ⟨u,d,h⟩ := test_bind e
    cases h
    apply history_loop d
    rintro ⟨k,x⟩ p y ok
    cases k <;> cases x <;> dsimp only at ok <;> split at ok <;> try contradiction
    all_goals cases ok
    all_goals first | exact ⟨_,rfl,.refl _⟩ | exact ⟨_,rfl,retire_history _ _ _⟩
  · contradiction

theorem row_history (e : a.bindRow ds row = .ok b) : History a b := by
  unfold Facts.bindRow at e
  dsimp only at e
  split at e
  · obtain ⟨u,d,h⟩ := test_bind e
    cases h
    apply history_loop d
    rintro ⟨k,x⟩ p y ok
    dsimp only at ok
    split at ok
    · cases x with
      | none => cases ok; exact ⟨_,rfl,.refl _⟩
      | some =>
        obtain ⟨z,b,q⟩ := test_bind ok
        cases q
        exact ⟨_,rfl,bind_history b⟩
    · contradiction
  · contradiction

theorem rename_history (e : rename ts a ds xs = .ok b) : History a b := by
  unfold rename at e
  dsimp only at e
  split at e
  · obtain ⟨u,d,h⟩ := test_bind e
    cases h
    apply history_loop d
    rintro ⟨k,x⟩ p y ok
    cases x with
    | const =>
      dsimp only at ok
      split at ok
      · split at ok
        · obtain ⟨z,b,q⟩ := test_bind ok
          cases q
          exact ⟨_,rfl,bind_history b⟩
        · contradiction
      · cases ok; exact ⟨_,rfl,.refl _⟩
    | var =>
      dsimp only at ok
      split at ok
      · obtain ⟨z,b,q⟩ := test_bind ok
        cases q
        exact ⟨_,rfl,(retire_history _ _ _).trans (bind_history b)⟩
      · split at ok
        · cases ok; exact ⟨_,rfl,.refl _⟩
        · contradiction
  · contradiction

end Surface.Wasm.Memory.Path
