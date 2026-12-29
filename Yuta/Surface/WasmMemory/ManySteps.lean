import Yuta.Surface.WasmMemory.MultiRules
namespace Surface.Wasm.Memory.Path.LinearIR.Rows.Multi
open Pool

variable {ts : Types} {u z : View} {ns bs xs ss : Bank} {s t : State} {ms : List Phase}
  {r v d : Nat} {c : Context} {api : Interface} {ys : List Value} {tail : List Task}
  {D : Layout} {a b : Facts} {Γ : Env} {plan : PoolPlan} {l : List Task}

theorem bind_shift {x g : Nat} :
    Shift (view s) (view (Path.bind s d x g)) ns ns d :=
  ⟨rfl,rfl,rfl,fun _ ne => put_ne ne _ _,fun _ ne => put_ne ne _ _,
    fun _ m _ => m,List.Subset.refl _,by
      intro r i src ne neq old
      simpa only [Memo,Ref,view,Path.bind,put_ne ne,put_ne neq] using old,fun _ m _ => m⟩

theorem Resource.bind {x g : Nat} (res : Resource D ts a (view s) ns Γ ms)
    (clear : Clear Γ d) (avoid : Avoid ms d) (fresh : FreshName a.roots d) :
    Resource D ts a (view (Path.bind s d x g)) ns Γ ms := by
  obtain ⟨ss,xs,locals,saved,stock⟩ := res
  exact ⟨ss,xs,locals.shift (bind_shift (ns := ns)) clear,saved.shift bind_shift avoid,
    stock.keep rfl rfl fun q k m => ⟨put_ne (fresh q k m) _ _,put_ne (fresh q k m) _ _⟩⟩

theorem bind_bound {x g : Nat} (small : Bounds s) (lt : x < modulus) :
    Bounds (Path.bind s d x g) := by
  intro q
  by_cases e : q = d
  · subst q; simpa [Path.bind,put_at] using lt
  · simpa [Path.bind,put_ne e] using small q

theorem retain {ds : List Nat} (locals : Locals D (view s) ss Γ) (saved : Saved ts (view s) ns ms xs)
    (clear : ∀ d ∈ ds, Clear Γ d) (avoid : ∀ d ∈ ds, Avoid ms d) :
    Locals D (view (assign s ds ys)) ss Γ ∧ Saved ts (view (assign s ds ys)) ns ms xs := by
  induction ds generalizing s ys with
  | nil => exact ⟨locals,saved⟩
  | cons d ds ih =>
    cases ys with
    | nil => exact ⟨locals,saved⟩
    | cons y ys =>
      exact ih (s := Path.bind s d y.1 y.2) (ys := ys)
        (locals.shift (bind_shift (ns := ns)) (clear d (by simp)))
        (saved.shift bind_shift (avoid d (by simp))) (fun q m => clear q (by simp [m]))
        (fun q m => avoid q (by simp [m]))

theorem Locals.assign {ds : List Nat} (h : Locals D (view s) ss Γ)
    (clear : ∀ q ∈ ds, Clear Γ q) (start : t.heap.start = s.heap.start)
    (val : t.val = (Path.assign s ds ys).val)
    (gen : t.gen = (Path.assign s ds ys).gen) : Locals D (view t) ss Γ := by
  have moved := (retain (ys := ys) h (Saved.nil (ts := {}) (ns := [])) clear
    (by simp [Avoid])).1
  apply moved.keep
  · simp only [view,(assign_eq _ _ _).1,start]
  · exact fun _ _ _ => ⟨congrFun val _,congrFun gen _⟩

theorem Saved.renamed {ds : List Nat} {args : List Operand}
    (old : Saved ts (view s) ns ms xs)
    (keep : Saved ts (view (assign s ds (args.map (eval s)))) ns ms xs) :
    Saved ts (view (assign s ds (args.map (eval s)))) ns (renameTargets ms ds args) xs := by
  unfold renameTargets
  split
  · next r table n ms d q =>
      split
      · next eq =>
          subst q
          cases old with
          | target known =>
            cases keep with
            | target _ tail =>
              refine .target ?_ tail
              intro x m ref
              exact known x m (by simpa [Ref,view,assign,eval,Path.bind,put_at] using ref)
      · exact keep
  · exact keep

theorem Resource.join {ds : List Nat} {args : List Operand}
    (res : Resource D ts a (view s) ns Γ ms) (small : BoundedConstants ts.defs s.heap.start)
    (avoid : ∀ d ∈ ds, Avoid ms d) (clear : ∀ d ∈ ds, Clear Γ d)
    (fresh : ∀ d ∈ ds, d ∉ a.roots.map Prod.fst) (apart : ∀ d ∈ ds, Operand.var d ∉ args)
    (nd : (a.roots.map Prod.fst).Nodup) (ok : rename ts a ds args = .ok b) :
    Resource D ts b (view (assign s ds (args.map (eval s)))) ns Γ (renameTargets ms ds args) := by
  obtain ⟨ss,xs,locals,saved,stock⟩ := res
  obtain ⟨p,q⟩ := retain (ys := args.map (eval s)) locals saved clear avoid
  obtain ⟨used,tr,sub,lin⟩ := stock.rest
  obtain ⟨zs,roots,perm⟩ := rename_roots small fresh apart nd ok tr
  refine ⟨ss,xs,p,saved.renamed q,stock.shared,stock.publicCells,stock.present,zs,roots,
    fun _ m => sub (perm.mem_iff.mp m),?_⟩
  simp only [view,(assign_eq _ _ _).1]
  exact linear_perm (perm.append_left _) lin

theorem Resource.make {ys : Receipt} {args : List Operand} {key : Option String}
    (res : Resource D ts a (view s) ns Γ ms) (clear : Clear Γ d)
    (ok : setExp c s d (.make args key) = .ok t)
    (forest : Forest ts.defs (view t) b
      (update c.plan api (view s) ns (view t) ys (.ins (.set d (.make args key))::tail))) :
    Resource D ts b (view t)
      (update c.plan api (view s) ns (view t) ys (.ins (.set d (.make args key))::tail)) Γ [] := by
  obtain ⟨ss,_,locals,_,stock⟩ := res
  refine ⟨ss,[],?_,.nil,fun _ m => List.mem_cons_of_mem _ (stock.shared m),
    stock.publicCells,by simp,forest⟩
  simp only [setExp,build,next] at ok
  split at ok <;> try contradiction
  next h p e =>
    cases ok
    exact locals.keep (make_layout e).2 fun q k m =>
      ⟨put_ne (clear q k m) _ _,put_ne (clear q k m) _ _⟩

theorem scalar_bound {h : Heap} {p g j : Nat} (good : Good s.heap)
    (e : tag s.heap p g [] = .ok h j) : j < modulus := by
  simp only [Memory.tag,reclaim,tagWidth] at e
  by_cases lt : p < s.heap.start
  · simp [lt] at e
    have := good.small
    have := Nat.lt_of_lt_of_le lt (Nat.le_trans good.table (Nat.le_trans good.entry good.floor))
    unfold modulus; unfold limit at *; omega
  · simp [lt,load] at e
    split at e <;> try contradiction
    next _ _ _ eq =>
      split at eq <;> try contradiction
      split at eq <;> try contradiction
      split at eq <;> try contradiction
      cases eq
      simp at e
      rw [← e.2]; exact Fin.isLt _
    next bad => exact False.elim (bad _ _ e)

end Surface.Wasm.Memory.Path.LinearIR.Rows.Multi
