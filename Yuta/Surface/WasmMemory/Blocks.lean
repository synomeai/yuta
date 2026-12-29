import Yuta.Surface.WasmMemory.Budget

namespace Surface.Wasm.Memory.Path
open Pool Pool.Budget

variable {ts : Types} {fuel : Nat} {ss out : List Facts} {s : Facts}
  {code : List Ins} {i : Ins}

-- Every checked incoming path contributes all its successors, including
-- all the joins of every arm, to the accumulator used by the suffix.
def CheckedIns (ts : Types) (fuel : Nat) (s : Facts) (out : List Facts) : Ins → Prop
  | .switch w cs ds => s.scalar w = true ∧
    ∀ c ys j, cs[j]? = some (c,ys) →
      ∃ a ends, Pool.arm ts s w cs.length j = .ok a ∧ Done (blocks ts fuel [a] c) ends ∧
        ∀ b ∈ ends, ∃ u ∈ out, rename ts b ds ys = .ok u
  | x => ∃ u ∈ out, scan ts s x = .ok u

theorem blocks_head (d : Done (blocks ts (fuel+1) ss (i::code)) out) :
    ∃ mid, (∀ a ∈ ss, CheckedIns ts fuel a mid i) ∧ Done (blocks ts fuel mid code) out := by
  rw [blocks.eq_3] at d
  obtain ⟨mid,loop,tail⟩ := d.bind
  refine ⟨mid,?_,tail⟩
  apply (Done.loop loop (fun a end_ => CheckedIns ts fuel a end_ i) ?_).2
  intro a acc r one
  obtain ⟨_,_,one⟩ := one.bind
  cases i with
  | switch w cs ds =>
    simp only at one
    split at one
    · next scalar =>
        obtain ⟨branches,each,done⟩ := one.bind
        split at done
        · exact False.elim done.bind.choose_spec.1.impossible
        have arms := Done.loop each (fun z end_ =>
          ∃ b ends, Pool.arm ts a w cs.length z.2 = .ok b ∧
            Done (blocks ts fuel [b] z.1.1) ends ∧
            ∀ t ∈ ends, ∃ u ∈ end_, rename ts t ds z.1.2 = .ok u)
        have sub : acc ⊆ branches ∧ ∀ z ∈ cs.zipIdx,
            ∃ b ends, Pool.arm ts a w cs.length z.2 = .ok b ∧
              Done (blocks ts fuel [b] z.1.1) ends ∧
              ∀ t ∈ ends, ∃ u ∈ branches, rename ts t ds z.1.2 = .ok u := by
          apply arms
          rintro ⟨⟨c,ys⟩,j⟩ before y hit
          obtain ⟨_,_,hit⟩ := hit.bind
          obtain ⟨b,armOk,hit⟩ := hit.bind
          obtain ⟨ends,inside,hit⟩ := hit.bind
          obtain ⟨next,joins,finish⟩ := hit.bind
          have renamed : before ⊆ next ∧ ∀ t ∈ ends, ∃ u ∈ next, rename ts t ds ys = .ok u := by
            apply (Done.loop joins (fun t end_ => ∃ u ∈ end_, rename ts t ds ys = .ok u))
            intro t prev y step
            obtain ⟨_,_,step⟩ := step.bind
            obtain ⟨u,ok,e⟩ := step.bind
            exact ⟨u::prev,e.pure,List.subset_cons_of_subset _ (List.Subset.refl _),
              fun _ incl => ⟨u,incl (by simp),ok.test⟩⟩
          refine ⟨next,finish.pure,renamed.1,fun _ incl => ⟨b,ends,armOk.test,inside,?_⟩⟩
          intro t m
          obtain ⟨u,p,q⟩ := renamed.2 t m
          exact ⟨u,incl p,q⟩
        refine ⟨branches,done.pure,sub.1,fun _ incl => ⟨scalar,?_⟩⟩
        intro c ys j h
        obtain ⟨b,ends,p,q,l⟩ := sub.2 ((c,ys),j) (List.mem_zipIdx_iff_getElem?.mpr h)
        refine ⟨b,ends,p,q,?_⟩
        intro t m
        obtain ⟨u,h,e⟩ := l t m
        exact ⟨u,incl h,e⟩
    · exact False.elim one.bind.choose_spec.1.impossible
  | set | call | callPtr =>
    obtain ⟨b,check,last⟩ := one.bind
    dsimp only at last
    split at last
    · exact False.elim last.bind.choose_spec.1.impossible
    exact ⟨b::acc,last.pure,List.subset_cons_of_subset _ (List.Subset.refl _),
      fun _ incl => ⟨b,incl (by simp),check.test⟩⟩

end Surface.Wasm.Memory.Path
