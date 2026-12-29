import Yuta.Surface.WasmMemory.Values
namespace Surface.Wasm.Memory.Path.LinearIR
open Pool

variable {D : Layout} {rs : List (Nat × Root)} {s t : State} {ns ss xs : Bank}
    {u z : View} {r v d : Nat} {a : Facts} {c : Context} {api : Interface} {tail : List Task}

theorem roots_keep {ys : Bank} (h : Roots D.defs u rs ys) (start : z.start = u.start)
    (same : ∀ r k, (r,k) ∈ rs → z.val r = u.val r ∧ z.gen r = u.gen r) :
    Roots D.defs z rs ys := by
  induction h with
  | nil => exact .nil
  | @cons r k rs xs ys tree cur rest ih =>
    obtain ⟨p,g⟩ := same r k (by simp)
    exact .cons (by rw [p,start]; exact tree) (by rw [g]; exact cur)
      (ih fun _ _ m => same _ _ (List.mem_cons_of_mem _ m))

theorem Stock.keep (b : Stock D u ns ss rs xs) (start : z.start = u.start)
    (entry : z.entry = u.entry)
    (same : ∀ r k, (r,k) ∈ rs → z.val r = u.val r ∧ z.gen r = u.gen r) :
    Stock D z ns ss rs xs := by
  obtain ⟨ys,h,m,l⟩ := b.rest
  exact ⟨b.shared,b.publicCells,b.present,ys,roots_keep (D := D) h start same,m,by rwa [entry]⟩

theorem reword (j : Word) : word j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)

theorem Stock.forest (h : Stock D u ns ss rs xs) (a : Facts) (eq : a.roots = rs) :
    Forest D.defs u a ns := by
  obtain ⟨ys,t,m,lin⟩ := h.rest
  exact ⟨ys,eq.symm ▸ t,m,(List.pairwise_append.mp lin).2.1⟩

end Surface.Wasm.Memory.Path.LinearIR
