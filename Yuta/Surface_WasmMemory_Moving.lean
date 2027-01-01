import Yuta.Surface_WasmMemory_Values
namespace Surface.Wasm.Memory.Path.LinearIR
open Pool

variable {defs : Shapes} {u : View} {rs : List (Nat × Root)} {ns : Bank} {r : Nat} {kind : Root}
    {a b : Facts} {row : Row} {args : List Operand}

theorem pick (roots : Roots defs u rs ns) (distinct : (rs.map Prod.fst).Nodup)
    (get : rs.lookup r = some kind) :
    ∃ xs ys, Tree defs u.start kind (u.val r) xs ∧
      (∀ x rest, xs = x::rest → x.gen = u.gen r) ∧
      Roots defs u (rs.filter (·.1 != r)) ys ∧ (xs ++ ys).Perm ns := by
  induction roots with
  | nil => contradiction
  | @cons q k rest zs us tree cur tail ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp distinct
    by_cases eq : r = q
    · subst q
      simp at get
      subst k
      have filt : rest.filter (·.1 != r) = rest := by
        apply List.filter_eq_self.mpr
        intro x m
        have ne : x.1 ≠ r := fun h => no (List.mem_map.mpr ⟨x,m,h⟩)
        simp [ne]
      exact ⟨zs,us,tree,cur,by simpa [filt] using tail,.refl _⟩
    · simp [List.lookup_cons,beq_eq_false_iff_ne.mpr eq] at get
      obtain ⟨xs,ys,h,g,t,p⟩ := ih nd get
      refine ⟨xs,zs ++ ys,h,g,?_,?_⟩
      · simp [Ne.symm eq]; exact .cons tree cur t
      · rw [← List.append_assoc]
        exact (List.perm_append_comm.append_right ys).trans
          (by rw [List.append_assoc]; exact p.append_left _)

def MoveOne (defs : Shapes) (a : Facts) : Option String → Operand → Facts → Prop
  | none,x,t => a.scalar x = true ∧ t = a
  | some key,.const j,t => Pool.immediate defs key j = true ∧ t = a
  | some key,.var r,t => a.roots.lookup r = some (.cell key) ∧ t = a.retire r (.take r)

theorem move_cons {k : Option String} {x : Operand}
    (ok : move defs a (k::row) (x::args) = .ok b) :
    ∃ t, MoveOne defs a k x t ∧ move defs t row args = .ok b := by
  have len : row.length = args.length := by
    unfold move at ok
    dsimp only at ok
    split at ok
    · next h => simpa using h
    · contradiction
  cases k <;> cases x <;>
    simp [move,len,List.forIn_cons,MoveOne] at ok ⊢ <;>
    split at ok <;> try contradiction
  all_goals first | exact ⟨_,⟨by assumption,rfl⟩,ok⟩ | skip
  rename_i key v hit
  refine ⟨_,⟨?_,rfl⟩,ok⟩
  cases e : a.roots.lookup v with
  | none => rw [e] at hit; contradiction
  | some x =>
    rw [e] at hit
    cases x with
    | closure => contradiction
    | cell name =>
      change (name == key) = true at hit
      rw [eq_of_beq hit]

def BoundedConstants (defs : Shapes) (start : Nat) :=
  ∀ key j, Pool.immediate defs key j = true → j < start ∧ j < modulus

namespace Rows.Multi

-- Erasure permits a word to be copied, never to be dereferenced.

theorem move_args {bs : Bank} (small : BoundedConstants defs u.start)
    (wordSize : ∀ r, u.val r < modulus)
    (ok : move defs a row args = .ok b) (nd : (a.roots.map Prod.fst).Nodup)
    (roots : Roots defs u a.roots ns) (sub : ns ⊆ bs) :
    ∃ xs ys, Tuple (layout defs) u.start bs (row.map erased) (args.map (arg u)) xs ∧
      Roots defs u b.roots ys ∧ (xs ++ ys).Perm ns := by
  induction row generalizing a args ns with
  | nil =>
    cases args with
    | nil =>
      have e : a = b := Except.ok.inj ok
      subst b; exact ⟨[],ns,.nil,roots,.refl _⟩
    | cons => simp [move] at ok; contradiction
  | cons k row ih =>
    cases args with
    | nil => simp [move] at ok; contradiction
    | cons op args =>
      obtain ⟨t,h,next⟩ := move_cons ok
      cases k with
      | none =>
        obtain ⟨_,rfl⟩ := h
        obtain ⟨_,_,ch,rest,p⟩ := ih next nd roots sub
        have lt : (arg u op).1 < modulus := by
          cases op with
          | var => exact wordSize _
          | const n => exact (word n).isLt
        exact ⟨_,_,.cons (.num lt) ch,rest,p⟩
      | some key =>
        cases op with
        | const j =>
          obtain ⟨imm,rfl⟩ := h
          obtain ⟨_,_,ch,rest,p⟩ := ih next nd roots sub
          have tr : Tree defs u.start (.cell key) (arg u (.const j)).1 [] := by
            simp only [arg,word,Nat.mod_eq_of_lt (small key j imm).2]
            exact .imm (small key j imm).1 imm
          exact ⟨_,_,.cons ⟨by simp,tr,by simp,
            (word j).isLt⟩ ch,rest,p⟩
        | var r =>
          obtain ⟨get,rfl⟩ := h
          obtain ⟨xs,ys,tr,cur,rem,p⟩ := pick roots nd get
          have incl := List.append_subset.mp (show xs ++ ys ⊆ bs from fun _ m => sub (p.mem_iff.mp m))
          obtain ⟨zs,us,ch,rest,q⟩ := ih next (nd.sublist (List.filter_sublist.map _)) rem incl.2
          exact ⟨_,_,.cons ⟨incl.1,tr,cur,wordSize r⟩ ch,
            rest,by rw [List.append_assoc]; exact (q.append_left xs).trans p⟩

end Rows.Multi

-- Constructor fields keep the same footprint as a call tuple. Encoding
-- cannot truncate a pointer because each datum carries the word bound.
theorem Tuple.children {D : Layout} {start} {vs : List Value} {xs : Bank}
    (tuple : Tuple D start ns (row.map Rows.Multi.erased) vs xs) :
    Children D.defs start row (vs.map fun v => word v.1) xs := by
  induction row generalizing vs xs with
  | nil => cases tuple; exact .nil
  | cons k _ ih =>
    cases tuple with
    | @cons _ v left _ _ _ field tail =>
      have tree := field.shape
      cases k with
      | none =>
        change left = [] at tree
        subst left
        exact .skip (ih tail)
      | some key =>
        exact .child (by simpa only [word,Nat.mod_eq_of_lt field.bound] using
          (show Tree D.defs start (.cell key) v.1 left from tree)) (ih tail)

theorem linear_perm {start : Nat} {xs ys : Bank} (p : ys.Perm xs) (h : Linear start xs) : Linear start ys := by
  unfold Linear at *
  apply (p.pairwise_iff _).mpr h
  intro x y ne
  by_cases e : x.ptr = y.ptr
  · exact .inr (e ▸ ne.resolve_left (fun f => f e))
  · exact .inl (Ne.symm e)

theorem move_split (small : BoundedConstants defs u.start)
    (wordSize : ∀ r, u.val r < modulus)
    (ok : move defs a row args = .ok b) (nd : (a.roots.map Prod.fst).Nodup)
    (forest : Forest defs u a ns) :
    ∃ xs ys, Children defs u.start row (args.map fun op => word (arg u op).1) xs ∧
      Roots defs u b.roots ys ∧ xs ++ ys ⊆ ns ∧ Linear u.entry (xs ++ ys) := by
  obtain ⟨cells,roots,sub,lin⟩ := forest
  obtain ⟨xs,ys,tuple,rest,p⟩ := Rows.Multi.move_args small wordSize ok nd roots sub
  refine ⟨xs,ys,?_,rest,fun _ m => sub (p.mem_iff.mp m),linear_perm p lin⟩
  simpa only [List.map_map,Function.comp_def,layout] using tuple.children

-- An owned local cannot be smuggled through a none slot, even if
-- a preceding argument in the same move has just consumed that root.
theorem none_is_scalar (ok : move defs a row args = .ok b)
    (slot : (none,Operand.var r) ∈ row.zip args) : a.scalar (.var r) = true := by
  induction row generalizing a args with
  | nil => contradiction
  | cons k row ih =>
    cases args with
    | nil => simp at slot
    | cons x args =>
      obtain ⟨t,h,tail⟩ := move_cons ok
      rcases List.mem_cons.mp slot with e | m
      · cases e; exact h.1
      have d := ih tail m
      cases k with
      | none => obtain ⟨_,rfl⟩ := h; exact d
      | some key =>
        cases x with
        | const => obtain ⟨_,rfl⟩ := h; exact d
        | var q =>
          obtain ⟨_,rfl⟩ := h
          simp [Facts.scalar,Facts.retire] at d
          simp [Facts.scalar]
          refine ⟨?_,d.2.2⟩
          intro v root mem eq
          exact d.1 v root mem (by subst v; simpa using d.2.1) eq

theorem bounded_constants {h : Heap} (good : Good h)
    (sizes : ∀ key rows, defs.lookup key = some rows → rows.length ≤ h.start) :
    BoundedConstants defs h.start := by
  intro key j imm
  cases e : defs.lookup key with
  | none => simp [Pool.immediate,e] at imm
  | some rows =>
    simp [Pool.immediate,e] at imm
    have lt := (List.getElem?_eq_some_iff.mp imm).choose
    have below := Nat.lt_of_lt_of_le lt (sizes key rows e)
    have limitStart := Nat.le_trans good.table (Nat.le_trans good.entry
      (Nat.le_trans good.floor good.small))
    exact ⟨below,Nat.lt_trans (Nat.lt_of_lt_of_le below limitStart) (by decide)⟩

end Surface.Wasm.Memory.Path.LinearIR
