import Yuta.Surface.WasmMemory.Packing
namespace Surface.Wasm.Memory.Path.LinearIR
open Pool

variable {D : Layout} {rs : List (Nat × Root)} {s t : State} {ns ss xs : Bank}
    {u z : View} {r v d : Nat} {k : Kind} {c : Context} {api : Interface} {tail : List Task}
variable {x : Cell} {j w : Word} {info : IR.Info} {fs : Option (List (Nat × Nat))}

theorem Stock.forget (b : Stock D u ns ss rs (x::xs)) : Stock D u ns ss rs xs := by
  obtain ⟨ys,h,m,lin⟩ := b.rest
  exact ⟨b.shared,b.publicCells,fun _ a => b.present (List.mem_cons_of_mem _ a),
    ys,h,m,(List.pairwise_cons.mp lin).2⟩

theorem Stock.drop (b : Stock D u ns ss rs (x::xs)) (uniq : (ns.map Cell.ptr).Nodup)
    (own : x.privateCell = true) (young : u.entry ≤ x.ptr) :
    Stock D u (removeAt ns x.ptr) ss rs xs := by
  obtain ⟨ys,h,m,lin⟩ := b.rest
  obtain ⟨sep,tail⟩ := List.pairwise_cons.mp lin
  have keep : xs ++ ys ⊆ removeAt ns x.ptr := by
    intro y mem
    have ne := (sep y mem).resolve_right (Nat.not_lt_of_ge young)
    exact List.mem_filter.mpr ⟨(List.append_subset.mpr ⟨b.forget.present,m⟩) mem,by simp [Ne.symm ne]⟩
  refine ⟨?_,b.publicCells,(List.append_subset.mp keep).1,ys,h,(List.append_subset.mp keep).2,tail⟩
  intro y a
  have ne : y.ptr ≠ x.ptr := by
    intro e
    have eq := bank_unique uniq (b.shared a) (b.present (by simp)) e
    rw [← eq,b.publicCells _ a] at own; contradiction
  exact List.mem_filter.mpr ⟨b.shared a,by simp [ne]⟩

theorem no_reclaim {p gen : Nat} {h : Heap} {j : Nat}
    (e : tag s.heap p gen [] = .ok h j) : h = s.heap := by
  unfold tag at e
  split at e <;> try contradiction
  next =>
    simp [reclaim,tagWidth] at e
    exact e.1.symm
  next bad => exact False.elim (bad _ _ e)


end Surface.Wasm.Memory.Path.LinearIR
