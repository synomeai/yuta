import Yuta.Surface.WasmMemory.Ownership
namespace Surface.Wasm.Memory.Path

-- Projection closures return captures and do not change the heap.
def Unpack (invoke : Invoke) :=
  ∀ h req t ys, req.indirect = true → invoke h req = .ok (t,ys) → t = h

def Returned (s t : State) (r : Nat) :=
  ∃ n, Owned s.heap (s.val r) n ∧ s.gen r = s.heap.epoch (s.val r) ∧
    t.heap = push s.heap (s.val r) n ∧ s.val r ∈ t.heap.free n

variable {s t : State} {r v p i : Nat} {h : Heap} {c : Context} {ws : List Nat}

theorem load_gen {gen j : Nat} (e : load s.heap p i gen = .ok h j) :
    gen = s.heap.epoch p := by
  unfold load at e
  dsimp only at e
  split at e <;> try contradiction
  split at e <;> try contradiction
  split at e <;> simp_all

theorem returned_of_park {n q : Nat} (gen : s.gen r = s.heap.epoch (s.val r))
    (m : park s.heap (s.val r) n = .ok t.heap q) : Returned s t r := by
  obtain ⟨own,_,eq,_⟩ := park_inv m
  exact ⟨n,own,gen,eq,by rw [eq]; simp [push]⟩

theorem tag_return (g : Good s.heap) (d : openTag s v r ws = .ok t)
    (change : t.heap ≠ s.heap) : ws ≠ [] ∧ Returned s t r := by
  unfold openTag next at d
  split at d <;> try contradiction
  next u j eq =>
    cases d
    change u ≠ s.heap at change
    have ge : s.heap.entry ≤ s.val r := Nat.le_of_not_lt (fun lt => change (tag_old lt eq))
    have ns := Nat.not_lt_of_ge (Nat.le_trans g.table (Nat.le_trans g.entry ge))
    simp only [tag,ns,↓reduceIte] at eq
    cases a : load s.heap (s.val r) 0 (s.gen r) with
    | violation => simp [a] at eq
    | trap => simp [a] at eq
    | ok h z =>
      have gen := load_gen (s := s) a
      simp only [a,reclaim,Nat.not_lt_of_ge ge,↓reduceIte] at eq
      cases w : tagWidth ws z with
      | none => simp [w] at eq; exact False.elim (change eq.1.symm)
      | some n =>
        have nonempty : ws ≠ [] := by rintro rfl; cases w
        rw [w] at eq
        cases m : park s.heap (s.val r) n with
        | violation => simp [m] at eq
        | trap => simp [m] at eq
        | ok t q =>
          simp [m] at eq
          obtain ⟨rfl,rfl⟩ := eq
          exact ⟨nonempty,returned_of_park gen m⟩

theorem assign_other {ds : List Nat} {ys : List Value} (ne : r ∉ ds) :
    (assign s ds ys).val r = s.val r := by
  induction ds generalizing s ys with
  | nil => rfl
  | cons v vs ih =>
    simp at ne
    cases ys with
    | nil => rfl
    | cons x xs =>
      change (assign (bind s v x.1 x.2) vs xs).val r = _
      rw [ih ne.2]
      exact put_ne ne.1 _ _

theorem ptr_return (unpack : Unpack c.invoke) {req : Request} {xs : List Operand}
    {ds : List Nat} (ne : r ∉ ds) (get : request s r xs = .ok req)
    (ok : call c s ds req (some r) = .ok t) (change : t.heap ≠ s.heap) :
    Returned s t r := by
  unfold request at get
  split at get <;> try contradiction
  next _ _ ld =>
    cases get
    have gen := load_gen (s := s) ld
    unfold call at ok
    split at ok
    · contradiction
    next h ys e =>
      have eq := unpack _ _ _ _ rfl e
      subst h
      have dh := (assign_eq ds ys {barrier s with heap := s.heap}).1
      have dv := assign_other (s := {barrier s with heap := s.heap}) (ys := ys) ne
      simp only [next] at ok
      split at ok <;> try contradiction
      next u q rel =>
        cases ok
        change u ≠ s.heap at change
        cases ds with
        | nil =>
          simp [release,dh] at rel
          exact False.elim (change rel.1.symm)
        | cons d rest =>
          simp only [release,dv,dh,callPtr,reclaim] at rel
          split at rel
          · cases rel; contradiction
          split at rel
          · exact returned_of_park gen rel
          · cases rel; contradiction

theorem no_second {a b : State} (g : Good a.heap) (between : Frame t.heap a.heap)
    (first : Returned s t r) (second : Returned a b v)
    (same : a.val v = s.val r) : s.gen r < a.gen v := by
  obtain ⟨n,_,gen,eq,m⟩ := first
  obtain ⟨k,own,gen',_,_⟩ := second
  rw [gen,gen',same]
  rw [same] at own
  have d := between.mono (s.val r)
  have e : t.heap.epoch = s.heap.epoch := by rw [eq]; rfl
  rw [e] at d
  apply Nat.lt_of_le_of_ne d
  intro h
  have listed := between.free _ _ m (by rwa [e])
  have w := (g.listed _ _ listed).2.2.1
  exact own.1.2.2 (by rwa [← own.1.2.1,w])

end Surface.Wasm.Memory.Path
