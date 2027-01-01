import Yuta.Surface_WasmMemory_Blocks

namespace Surface.Wasm.Memory.Path
open Pool Pool.Budget

def close (ts : Types) (id : Nat) (result : Row) (t : Facts) : Last → Test Facts
  | .give xs => move ts.defs t result xs
  | .again xs => finish ts t result id xs
  | .call j xs => finish ts t result j xs
  | _ => throw .indirect

def CheckedEnd (ts : Types) (id : Nat) (result : Row) (fuel : Nat)
    (t : Facts) (logs : List (List Event)) : Last → Prop
  | .switch w cs => t.scalar w = true ∧
    ∀ c e j, cs[j]? = some (c,e) →
      ∃ a sub, Pool.arm ts t w cs.length j = .ok a ∧
        Done (paths ts id result fuel a c e) sub ∧ sub ⊆ logs
  | e => ∃ u, close ts id result t e = .ok u ∧ u.roots.isEmpty = true ∧ u.log.reverse ∈ logs

theorem paths_head {ts : Types} {id fuel : Nat} {result : Row} {s : Facts}
    {code : List Ins} {e : Last} {logs : List (List Event)}
    (d : Done (paths ts id result (fuel+1) s code e) logs) :
    ∃ ends, Done (blocks ts 4096 [s] code) ends ∧
      ∀ t ∈ ends, CheckedEnd ts id result fuel t logs e := by
  rw [paths.eq_2] at d
  obtain ⟨ends,b,d⟩ := d.bind
  obtain ⟨out,loop,done⟩ := d.bind
  rw [done.pure]
  refine ⟨ends,b,?_⟩
  apply (Done.loop loop (fun t all => CheckedEnd ts id result fuel t all e) ?_).2
  intro t acc r one
  obtain ⟨_,_,one⟩ := one.bind
  cases e with
  | switch w cs =>
    simp only at one
    split at one
    · next scalar =>
      obtain ⟨mid,each,done⟩ := one.bind
      have sub : acc ⊆ mid ∧ ∀ z ∈ cs.zipIdx,
          ∃ a sub, Pool.arm ts t w cs.length z.2 = .ok a ∧
            Done (paths ts id result fuel a z.1.1 z.1.2) sub ∧ sub ⊆ mid := by
        apply Done.loop each (fun z all =>
          ∃ a sub, Pool.arm ts t w cs.length z.2 = .ok a ∧
            Done (paths ts id result fuel a z.1.1 z.1.2) sub ∧ sub ⊆ all)
        rintro ⟨⟨c,e⟩,j⟩ prev y hit
        obtain ⟨_,_,hit⟩ := hit.bind
        obtain ⟨a,armOk,hit⟩ := hit.bind
        obtain ⟨sub,inside,fin⟩ := hit.bind
        exact ⟨sub ++ prev,fin.pure,fun _ m => List.mem_append_right _ m,
          fun _ incl => ⟨a,sub,armOk.test,inside,fun _ m => incl (List.mem_append_left _ m)⟩⟩
      refine ⟨mid,done.pure,sub.1,fun _ incl => ⟨scalar,?_⟩⟩
      intro c e j h
      obtain ⟨a,logs,p,q,l⟩ := sub.2 ((c,e),j) (List.mem_zipIdx_iff_getElem?.mpr h)
      exact ⟨a,logs,p,q,List.Subset.trans l incl⟩
    · exact False.elim one.bind.choose_spec.1.impossible
  | give | again | call | callPtr =>
    obtain ⟨u,ok,last⟩ := one.bind
    dsimp only at last
    split at last
    · next empty =>
      obtain ⟨_,_,fin⟩ := last.bind
      exact ⟨u.log.reverse::acc,fin.pure,List.subset_cons_of_subset _ (List.Subset.refl _),
        fun _ incl => ⟨u,ok.test,empty,incl (by simp)⟩⟩
    · exact False.elim last.bind.choose_spec.1.impossible

end Surface.Wasm.Memory.Path
