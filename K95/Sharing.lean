import K95.Environment

namespace Yuta.K95
open K92 K93

-- One implementation per live key, scoped to a single deployment.
def Consistent (table : Key → IR) (slots : List SlotCode) :=
  ∀ k b, SlotCode.mk k (some b) ∈ slots → table k = b

def Valid (n : Nat) (table : Key → IR) (f : Frame) :=
  ∀ k v, f.loaded.lookup k = some v → run n [] (table k) = .ok v

def independently (n : Nat) (s : SlotCode) : Result Val :=
  match s.code with
  | none => .ok .empty
  | some b => run n [] b

-- No equality decision on closures is needed: the cache stores exactly
-- the value computed by the same pure evaluator at the same fuel.
theorem installation {n tab slots f out}
    (h : Consistent tab slots) (good : Valid n tab f)
    (done : installFrom n slots f = .ok out) :
    ∃ vs, slots.mapM (independently n) = .ok vs ∧
      out.values = vs.reverse ++ f.values := by
  induction slots generalizing f with
  | nil =>
    rw [installFrom] at done
    cases done
    exact ⟨[],rfl,rfl⟩
  | cons s ss ih =>
    have tail : Consistent tab ss := fun k b x => h k b (List.mem_cons_of_mem _ x)
    rcases s with ⟨k,_|b⟩
    · rw [installFrom] at done
      obtain ⟨vs,a,z⟩ := ih tail (by exact good) done
      refine ⟨.empty::vs,?_,?_⟩
      · rw [List.mapM_cons,a]; rfl
      · simpa using z
    · have current := h k b (by simp)
      rw [installFrom] at done
      cases look : f.loaded.lookup k with
      | some v =>
        rw [look] at done
        obtain ⟨vs,a,z⟩ := ih tail (by exact good) done
        refine ⟨v::vs,?_,?_⟩
        · have ev : independently n ⟨k,some b⟩ = .ok v := by
            rw [← current]; exact good k v look
          rw [List.mapM_cons,ev,a]; rfl
        · simpa using z
      | none =>
        rw [look] at done
        cases ev : run n [] b with
        | error e => rw [ev] at done; contradiction
        | ok v =>
          rw [ev] at done
          have next : Valid n tab ⟨v::f.values,(k,v)::f.loaded⟩ := by
            intro j w l
            simp only [List.lookup_cons] at l
            split at l
            · rename_i p
              have q : k = j := by
                change (j.origin == k.origin && j.slot == k.slot) = true at p
                simp at p; cases k; cases j; exact (by simp_all)
              cases q; cases l; rw [current]; exact ev
            · exact good j w l
          obtain ⟨vs,a,z⟩ := ih tail next done
          refine ⟨v::vs,?_,?_⟩
          · have r : independently n ⟨k,some b⟩ = .ok v := ev
            rw [List.mapM_cons,r,a]; rfl
          · simpa using z

theorem sharing {n tab slots out}
    (h : Consistent tab slots) (done : install n slots = .ok out) (b : IR) :
    (do let vs ← slots.mapM (independently n); run n vs.reverse b) =
      run n out.values b := by
  have empty : Valid n tab {} := by intro k v l; contradiction
  obtain ⟨vs,a,z⟩ := installation h empty done
  rw [a,z]; simp; rfl
end Yuta.K95

namespace Yuta.K95
open K92 K93
def tableOf (r : Registry) (n : Nat) (k : Key) : IR :=
  match codeFor r n k with | .ok b => b | .error _ => .hole

private theorem step {a : Except ε α} {f : α → Except ε β} {b : β}
    (h : a >>= f = .ok b) : ∃ x, a = .ok x ∧ f x = .ok b := by
  cases a with
  | error => contradiction
  | ok x => exact ⟨x,rfl,h⟩

theorem slotConsistency {r n keys ports slots}
    (h : emitSlots r n keys ports = .ok slots) :
    Consistent (tableOf r n) slots := by
  induction keys generalizing ports slots with
  | nil =>
    cases ports <;> simp [emitSlots] at h
    subst slots; simp [Consistent]
  | cons k ks ih =>
    cases ports with
    | nil => simp [emitSlots] at h
    | cons p ps =>
      rw [emitSlots] at h
      obtain ⟨c,hc,h⟩ := step h
      obtain ⟨tail,ht,h⟩ := step h
      cases h
      intro j x mem
      cases List.mem_cons.mp mem with
      | inr a => exact ih ht j x a
      | inl a =>
        cases a
        split at hc
        · cases z : codeFor r n k <;> rw [z] at hc <;> cases hc
          simp [tableOf,z]
        · cases hc

theorem compiledSharing {a n im f}
    (h : emitOpen a n = .ok im) (inst : install n im.slots = .ok f) :
    (do let vs ← im.slots.mapM (independently n); run n vs.reverse im.body) =
      run n f.values im.body := by
  unfold emitOpen at h
  obtain ⟨_,_,h⟩ := step h
  obtain ⟨_,_,h⟩ := step h
  obtain ⟨⟨⟩,_,h⟩ := step h
  dsimp only at h
  split at h
  · contradiction
  obtain ⟨_,slots,h⟩ := step h
  cases h
  exact sharing (slotConsistency slots) inst _
end Yuta.K95
