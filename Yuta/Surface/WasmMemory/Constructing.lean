import Yuta.Surface.WasmMemory.Renaming
namespace Surface.Wasm.Memory.Path.LinearIR
open Pool

variable {a b : Facts} {ts : Types} {args : List Operand}
    {j d : Nat} {key : Option String} {ns : Bank} {s t : State} {c : Context}

inductive Constructor (defs : Shapes) (j : Nat) : Root → Row → Prop where
  | data {name rows row} (shape : defs.lookup name = some rows) (tag : rows[j]? = some row)
      (ne : row ≠ []) : Constructor defs j (.cell name) row
  | closure {row} : Constructor defs j (.closure row) row

theorem scan_make (ok : scan ts a (.set d (.make (.const j::args) key)) = .ok b) :
    ∃ mid root row, Constructor ts.defs j root row ∧ move ts.defs a row args = .ok mid ∧
      mid.barrier.bind d root = .ok b := by
  cases key with
  | none =>
    simp only [scan] at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    obtain ⟨t,m,h⟩ := test_bind ok
    exact ⟨_,_,_,.closure,m,h⟩
  | some name =>
    simp only [scan] at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    next row eq =>
      split at ok <;> try contradiction
      next ne =>
        obtain ⟨t,m,h⟩ := test_bind ok
        obtain ⟨rows,shape,tag⟩ := Option.bind_eq_some_iff.mp eq
        exact ⟨_,_,_,.data shape tag (by simpa using ne),m,h⟩

theorem make_forest {api : Interface} {tail : List Task} {ys : List Value}
    (small : BoundedConstants ts.defs s.heap.start)
    (wordSize : ∀ r, s.val r < modulus) (tag : j < modulus) (size : args.length+1 < limit)
    (nd : (a.roots.map Prod.fst).Nodup)
    (ok : scan ts a (.set d (.make (.const j::args) key)) = .ok b)
    (f : Forest ts.defs (view s) a ns) (g : Good s.heap) (back : Backed s.heap ns)
    (e : setExp c s d (.make (.const j::args) key) = .ok t) :
    Forest ts.defs (view t) b (update c.plan api (view s) ns (view t) ys
      (.ins (.set d (.make (.const j::args) key))::tail)) := by
  obtain ⟨mid,root,row,con,m,bound⟩ := scan_make ok
  obtain ⟨xs,rest,ch,roots,sub,lin⟩ := move_split small wordSize m nd f
  unfold Facts.bind at bound
  split at bound <;> try contradiction
  next scalar =>
    cases bound
    have fresh : FreshName mid.roots d := by
      simp [Facts.scalar,Facts.barrier] at scalar
      intro q k mem eq
      subst q
      exact scalar.1 d k mem rfl
    simp only [setExp,build,next] at e
    split at e <;> try contradiction
    next h p made =>
      let nums := (.const j::args).map (fun op => (eval s op).1)
      have eff := make_safe (xs := nums) g (by simp [nums]) (by simpa [nums] using size) true c.grow
      rw [made] at eff
      have new := back.make g made eff
      have st := (make_layout made).2
      have ent := (make_frame g made).2.entry
      cases e
      let y := freshCell p (h.epoch p) nums
      let u := view (Path.bind {barrier s with heap := h} d p (h.epoch p))
      have words : y.data = word j :: args.map (fun op => word (arg (view s) op).1) := by
        simp [y,nums,freshCell,eval,reword,Function.comp_def]
        intro op _; cases op <;> rfl
      have tr : Tree ts.defs u.start root (u.val d) (y::xs) := by
        rw [show u.val d = p from put_at _ _ _,show u.start = (view s).start from st]
        cases con with
        | closure => exact .closure words rfl ch
        | data shape hit ne =>
          exact .cell shape (by simpa only [word,Nat.mod_eq_of_lt tag] using hit) ne words rfl ch
      have cur : ∀ x tail, y::xs = x::tail → x.gen = u.gen d := by
        intro x tail he; cases he; exact (put_at _ _ _).symm
      have keep : Roots ts.defs u mid.roots rest := by
        refine roots_keep (D := ⟨ts.defs,fun _ _ _ => none⟩) roots st ?_
        intro q k mem; exact ⟨put_ne (fresh q k mem) _ _,put_ne (fresh q k mem) _ _⟩
      simp only [update,view,Path.bind,put_at]
      refine ⟨(y::xs) ++ rest,.cons tr cur keep,List.cons_subset_cons _ sub,?_⟩
      change Linear h.entry (y::(xs ++ rest))
      rw [ent]
      refine List.pairwise_cons.mpr ⟨?_,lin⟩
      intro z mem
      exact .inl (fun eq => (List.nodup_cons.mp new.unique).1 (List.mem_map.mpr ⟨z,sub mem,eq.symm⟩))

end Surface.Wasm.Memory.Path.LinearIR
