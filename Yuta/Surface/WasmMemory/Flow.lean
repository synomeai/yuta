import Yuta.Surface.WasmMemory.Indirect
namespace Surface.Wasm.Memory.Path.LinearIR.Rows.Multi
open Pool
variable {h t u : Heap} {ns bs cs extra spent gained : Bank} {s z : State}
  {ts : Types} {a b : Facts} {abi : Targets} {c : Context} {k l : List Task}
  {p : UnpackTable} {w : Workers} {i : Nat} {sig : Signature} {vs ys : List Value}

-- A suspended caller is represented by an arbitrary extra suffix.
-- It is absent from the callee's local ledger and cannot be consumed.
structure Flow (h : Heap) (ns : Bank) (t : Heap) (bs : Bank) : Prop where
  good : Good t
  frame : Frame h t
  start : t.start = h.start
  sizes : t.sizes = h.sizes
  top : h.top ≤ t.top
  old : ∀ x ∈ ns, (x.ptr < h.entry ∨ x.privateCell = false) → x ∈ bs
  origin : ∀ x ∈ bs, x ∈ ns ∨ h.top ≤ x.ptr ∨ h.epoch x.ptr < x.gen

theorem Flow.refl (g : Good h) : Flow h ns h ns :=
  ⟨g,.refl _,rfl,rfl,Nat.le_refl _,fun _ m _ => m,fun _ m => .inl m⟩

theorem Flow.trans (one : Flow h ns t bs) (two : Flow t bs u cs) : Flow h ns u cs := by
  refine ⟨two.good,one.frame.trans two.frame,two.start.trans one.start,
    two.sizes.trans one.sizes,Nat.le_trans one.top two.top,?_,?_⟩
  · intro x m lt; exact two.old x (one.old x m lt) (by rwa [one.frame.entry])
  intro x m
  rcases two.origin x m with k | n | e
  · exact one.origin x k
  · exact .inr (.inl (Nat.le_trans one.top n))
  · exact .inr (.inr (Nat.lt_of_le_of_lt (one.frame.mono _) e))

theorem front (back : Backed h (ns ++ extra)) : Backed h ns := by
  have a := back.unique
  rw [List.map_append,List.nodup_append] at a
  exact ⟨a.1,fun x m => back.valid x (List.mem_append_left _ m)⟩

theorem rebase {D start ks} (given : Tuple D start ns ks vs spent)
    (sub : spent ⊆ bs) : Tuple D start bs ks vs spent := by
  induction given with
  | nil => exact .nil
  | cons head _ ih =>
    obtain ⟨ss,_,_,_,v,cur,lt⟩ := head
    obtain ⟨left,right⟩ := List.append_subset.mp sub
    refine .cons ⟨[],by simp,by simp,left,?_,⟨cur.1,by simp⟩,lt⟩ (ih right)
    cases v with
    | num => exact .num
    | tree tr => exact .tree tr

structure Reply (defs : Shapes) (h : Heap) (ns spent extra : Bank)
    (result : Row) (t : Heap) (ys : List Value) : Prop where
  witness : ∃ bs gained, Flow h ns t bs ∧ Backed t (bs ++ extra) ∧
    Tuple (layout defs) t.start bs (result.map erased) ys gained ∧ Exchange h ns spent bs gained

theorem tuple_private {D start ks} (tuple : Tuple D start ns ks vs spent) : Internal spent := by
  induction tuple with
  | nil => simp [Internal]
  | cons head _ ih =>
    obtain ⟨_,_,_,_,v,_⟩ := head
    cases v with
    | num => exact ih
    | tree tr =>
      intro x m
      exact (List.mem_append.mp m).elim (tr.internal x) (ih x)

theorem Flow.shared {ss : Bank} (flow : Flow h ns t bs)
    (sub : ss ⊆ ns) (pub : ∀ x ∈ ss, x.privateCell = false) : ss ⊆ bs :=
  fun x m => flow.old x (sub m) (.inr (pub x m))

theorem protect (back : Backed h (ns ++ extra)) (sub : spent ⊆ ns) :
    ∃ localBank rest, (localBank ++ rest).Perm ns ∧ (∀ x ∈ localBank, x ∈ spent ∨ x.privateCell = false) ∧ spent ⊆ localBank ∧
      (∀ x ∈ ns, x.privateCell = false → x ∈ localBank) ∧
      Backed h (localBank ++ (rest ++ extra)) := by
  classical
  let pick := fun x : Cell => decide (x ∈ spent ∨ x.privateCell = false)
  have eq := List.filter_append_perm pick ns
  refine ⟨_,_,eq,fun x m => of_decide_eq_true (List.mem_filter.mp m).2,
    fun x m => List.mem_filter.mpr ⟨sub m,decide_eq_true (Or.inl m)⟩,
    fun x m pub => List.mem_filter.mpr ⟨m,decide_eq_true (Or.inr pub)⟩,?_⟩
  rw [← List.append_assoc]
  have perm := eq.append_right extra
  exact ⟨(perm.map _).nodup_iff.mpr back.unique,fun x m => back.valid x (perm.mem_iff.mp m)⟩

theorem restore {localBank rest : Bank} {defs : Shapes} {row : Row}
    (perm : (localBank ++ rest).Perm ns) (only : ∀ x ∈ localBank, x ∈ spent ∨ x.privateCell = false)
    (flow : Flow h localBank t bs) (back : Backed t (bs ++ (rest ++ extra)))
    (out : Tuple (layout defs) t.start bs (row.map erased) ys gained)
    (lin : Linear t.entry gained) : Reply defs h ns spent extra row t ys := by
  rw [← List.append_assoc] at back
  have keep : ∀ x ∈ ns, (x ∉ spent ∨ x.ptr < h.entry) → x ∈ bs ++ rest := by
    intro x m e
    rcases List.mem_append.mp (perm.mem_iff.mpr m) with k|k
    · exact List.mem_append_left _ (flow.old x k (by
        rcases only x k with owned | pub
        · exact .inl (e.resolve_left (fun f => f owned))
        · exact .inr pub))
    · exact List.mem_append_right _ k
  refine ⟨_,_,⟨flow.good,flow.frame,flow.start,flow.sizes,flow.top,
    ?_,?_⟩,back,rebase out
    (fun _ m => List.mem_append_left _ (out.present m)),keep,?_,by rwa [flow.frame.entry] at lin⟩
  · intro x m lt
    rcases List.mem_append.mp (perm.mem_iff.mpr m) with k|k
    · exact List.mem_append_left _ (flow.old x k lt)
    · exact List.mem_append_right _ k
  · intro x m
    rcases List.mem_append.mp m with mb | mr
    · exact (flow.origin x mb).imp_left (fun k => perm.mem_iff.mp (List.mem_append_left _ k))
    · exact .inl (perm.mem_iff.mp (List.mem_append_right _ mr))
  · intro x m
    apply (flow.origin x (out.present m)).imp_left
    intro k
    exact (only x k).resolve_right (by rw [tuple_private out x m]; decide)

theorem Reply.retained {defs row} (reply : Reply defs h ns spent extra row t ys)
    (before : Backed h ns) :
    ∃ bs gained, Flow h ns t bs ∧ Backed t (bs ++ extra) ∧
      Tuple (layout defs) t.start bs (row.map erased) ys gained ∧ Exchange h ns spent bs gained ∧
      ∀ x ∈ ns, (x ∉ spent ∨ x.ptr < h.entry) →
      x ∈ bs ∧ t.epoch x.ptr = h.epoch x.ptr ∧
      ∀ j < x.width, t.mem (addr x.ptr j) = h.mem (addr x.ptr j) := by
  obtain ⟨bs,gained,flow,placed,tuple,ex⟩ := reply.witness
  have after := front placed
  refine ⟨bs,gained,flow,placed,tuple,ex,?_⟩
  intro x m sep
  have live := after.valid x (ex.kept x m sep)
  have old := before.valid x m
  refine ⟨ex.kept x m sep,live.gen.symm.trans old.gen,?_⟩
  intro j lt
  have get := List.getElem?_eq_getElem (show j < x.data.length from lt)
  exact (live.words _ _ get).trans (old.words _ _ get).symm

end Surface.Wasm.Memory.Path.LinearIR.Rows.Multi
