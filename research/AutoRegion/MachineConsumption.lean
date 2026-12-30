import Yuta.Kernel.OneContext.Consumption
import Yuta.Surface.Runs

namespace Surface.Machine
open UK2 UK3 OneContext
/-- A live argument cannot read the original function slot again.
The weight is essential: an erased argument can still mention it. -/
theorem appLast {d s i x u}
    (term : Admit d s true (.app (.var i) x) u) (last : Last u i) :
    ∃ m : YutaUsage.Mode, ∃ v, Admit d s m.consumes x v ∧
      u = plus (delta i) (times m.weight v) ∧ (m.live = true → (v i).get 1 = .none) := by
  cases term with
  | app _ _ f arg _ =>
    cases f
    refine ⟨_,_,arg,rfl,fun live => ?_⟩
    exact Classical.byContradiction fun h => used.scale live h (last.residual rfl)

theorem varPaid {d s i u} (h : Admit d s true (.var i) u) : (u i).get 1 ≠ .none := by
  cases h
  simp only [delta,beq_self_eq_true,ite_true]
  decide

-- Both projected fields remain available. The old name shifts by two.
theorem splitLast {d s i motive body u}
    (term : Admit d s true (.split (.var i) motive body) u) (last : Last u i) :
    ∃ ctx v, Admit d ctx true body v ∧ (v (i+2)).get 1 = .none := by
  cases term with
  | split _ _ x _ sub _ => exact ⟨_,_,sub,(last _ _ rfl (varPaid x)).2⟩

-- Includes recursive routes. Use the kernel's payment theorem for each
-- actual arm, not just an upper bound on the sum of the branches.
theorem elimLast {d s i key p m bs u}
    (term : Admit d s true (.elim key p m bs (.var i)) u) (last : Last u i) :
    ∀ arm ∈ bs, ∃ v, Admit d s true arm v ∧ (v i).get 1 = .none := by
  intro arm mem
  cases term with
  | elim _ lp lb _ x arms =>
    have right : arm ∈ (p.zip bs).map Prod.snd := by
      rwa [List.map_snd_zip (by omega)]
    obtain ⟨⟨bits,arm'⟩,memb,eq⟩ := List.mem_map.mp right
    change arm' = arm at eq
    subst arm'
    rename_i f _ _ _ _ _
    have all : (bits,arm) ∈ (f.shape.rows.zipIdx.zip (p.zip bs)).map Prod.snd := by
      rwa [List.map_snd_zip (by simp; omega)]
    obtain ⟨⟨row,rest⟩,member,eq⟩ := List.mem_map.mp all
    change rest = (bits,arm) at eq
    subst rest
    obtain ⟨v,ad,paid⟩ := armAt arms (fun _ h => (spentBill _).pays h) member
    have empty := (last _ _ rfl (varPaid x)).2
    exact ⟨v,ad,Classical.byContradiction fun usedArm =>
      paid i usedArm empty⟩

-- Forget only this slot. The frame may contain projected fields, other
-- arguments or closure captures. None of their values are changed.
theorem forgetSlot {d live g s r t u i}
    (frame : Frame d true live g s r (Asked s t u)) (dead : (u i).get 1 = .none) :
    Frame d true live (g.set i .absent) s r (Asked s t u) := by
  refine ⟨?_,frame.typed,?_,?_⟩
  · intro j v e
    rw [List.getElem?_set] at e
    split at e
    · split at e
      · cases e; exact .absent
      · contradiction
    · exact frame.loose j v e
  · intro j on asked
    simpa using frame.slot j on asked
  · intro j v on asked e
    have ne : i ≠ j := by intro eq; subst j; exact asked.1 dead
    exact frame.full j v on asked (by simpa [List.getElem?_set,ne] using e)

-- Specialize the existing correctness theorem for the continuation. The old
-- value need not be retained, even for the weak invariant on unused slots.
theorem afterUse {d live g s r t u i before after T c ty n}
    (last : Last u i) (parts : u = plus before after) (paid : used before i)
    (frame : Frame d true live g s r (Asked s t after))
    (ad : Admit d s true t after) (ev : Evals d T)
    (atT : place (run r ∘ s.sub) t = T)
    (gen : genAt (families d.sig) n s.sub live t = .ok c)
    (typed : Param.Types d.sig [] T ty) :
    Runs (fun m => evalAt m (g.set i .absent) c) (Holds d true · T) :=
  ev _ _ _ _ _ _ _ _ _ _ atT gen typed ad (forgetSlot frame (last _ _ parts paid).2)

end Surface.Machine
