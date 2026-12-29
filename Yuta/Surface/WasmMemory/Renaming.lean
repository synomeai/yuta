import Yuta.Surface.WasmMemory.Moving
import Yuta.Surface.WasmMemory.Packing
namespace Surface.Wasm.Memory.Path.LinearIR
open Pool

variable {a b : Facts} {ts : Types} {ds : List Nat} {args : List Operand}
    {r d : Nat} {x : Operand} {ns : Bank} {s : State}

inductive Change (ts : Types) (a : Facts) (d : Nat) : Operand → Facts → Prop where
  | scalar {op} : Change ts a d op a
  | constant {key j t} (imm : Pool.immediate ts.defs key j = true)
      (added : a.bind d (.cell key) = .ok t) : Change ts a d (.const j) t
  | transfer {r root t} (get : a.roots.lookup r = some root)
      (added : (a.retire r (.take r)).bind d root = .ok t) : Change ts a d (.var r) t

theorem rename_cons (ok : rename ts a (d::ds) (x::args) = .ok b) :
    d ∉ ds ∧ ∃ t, Change ts a d x t ∧ rename ts t ds args = .ok b := by
  have hd : d ∉ ds ∧ ds.Nodup ∧ ds.length = args.length := by
    unfold rename at ok
    dsimp only at ok
    split at ok
    · next h => simpa [and_assoc] using h
    · contradiction
  refine ⟨hd.1,?_⟩
  simp [rename,hd.1,hd.2.1,hd.2.2,List.forIn_cons] at ok ⊢
  obtain ⟨z,step,rest⟩ := test_bind ok
  cases x with
  | const =>
    dsimp only at step
    split at step
    · split at step <;> try contradiction
      obtain ⟨t,e,h⟩ := test_bind step
      cases h
      exact ⟨_,.constant (by assumption) e,rest⟩
    · cases step; exact ⟨_,.scalar,rest⟩
  | var =>
    dsimp only at step
    split at step
    · obtain ⟨t,e,h⟩ := test_bind step
      cases h
      exact ⟨_,.transfer (by assumption) e,rest⟩
    · split at step <;> try contradiction
      cases step; exact ⟨_,.scalar,rest⟩

theorem change_roots (small : BoundedConstants ts.defs s.heap.start)
    (fresh : d ∉ a.roots.map Prod.fst) (nd : (a.roots.map Prod.fst).Nodup)
    (h : Change ts a d x b) (roots : Roots ts.defs (view s) a.roots ns) :
    (b.roots.map Prod.fst).Nodup ∧
    (∀ q ∈ b.roots.map Prod.fst, q = d ∨ q ∈ a.roots.map Prod.fst) ∧
    ∃ out, Roots ts.defs (view (Path.bind s d (eval s x).1 (eval s x).2)) b.roots out ∧
      out.Perm ns := by
  have keep : ∀ {ys rs}, Roots ts.defs (view s) rs ys → rs ⊆ a.roots →
      Roots ts.defs (view (Path.bind s d (eval s x).1 (eval s x).2)) rs ys := by
    intro ys rs t sub
    refine roots_keep (D := ⟨ts.defs,fun _ _ _ => none⟩) t rfl ?_
    intro q k m
    have ne : q ≠ d := fun eq => fresh (List.mem_map.mpr ⟨(q,k),sub m,eq⟩)
    exact ⟨put_ne ne _ _,put_ne ne _ _⟩
  cases h with
  | scalar => exact ⟨nd,fun _ m => .inr m,ns,keep roots (List.Subset.refl _),.refl _⟩
  | @constant key j t imm e =>
    unfold Facts.bind at e
    split at e <;> try contradiction
    cases e
    refine ⟨List.nodup_cons.mpr ⟨fresh,nd⟩,fun q m => List.mem_cons.mp m,ns,?_,.refl _⟩
    refine .cons (xs := []) ?_ (by simp) (keep roots (List.Subset.refl _))
    simp only [view,Path.bind,put_at,eval,word,Nat.mod_eq_of_lt (small key j imm).2]
    exact .imm (small key j imm).1 imm
  | @transfer r root t get e =>
    unfold Facts.bind at e
    split at e <;> try contradiction
    cases e
    obtain ⟨xs,ys,tr,cur,rem,p⟩ := pick roots nd get
    have sub : ((a.retire r (.take r)).roots.map Prod.fst).Sublist (a.roots.map Prod.fst) :=
      List.filter_sublist.map _
    refine ⟨List.nodup_cons.mpr ⟨fun m => fresh (sub.subset m),nd.sublist sub⟩,
      fun _ m => (List.mem_cons.mp m).imp_right (fun l => sub.subset l),xs ++ ys,?_,p⟩
    refine .cons ?_ ?_ (keep rem (List.filter_sublist.subset))
    · simpa only [view,Path.bind,eval,put_at] using tr
    · simpa only [view,Path.bind,eval,put_at] using cur

-- Simultaneous assignment agrees with the sequential scan when no join
-- destination shadows a live root or a later source.
theorem rename_roots (small : BoundedConstants ts.defs s.heap.start)
    (fresh : ∀ d ∈ ds, d ∉ a.roots.map Prod.fst)
    (apart : ∀ d ∈ ds, Operand.var d ∉ args)
    (nd : (a.roots.map Prod.fst).Nodup)
    (ok : rename ts a ds args = .ok b) (roots : Roots ts.defs (view s) a.roots ns) :
    ∃ out, Roots ts.defs (view (assign s ds (args.map (eval s)))) b.roots out ∧ out.Perm ns := by
  induction ds generalizing a args s ns with
  | nil =>
    cases args with
    | nil =>
      have eq : a = b := Except.ok.inj ok
      subst b
      exact ⟨ns,roots,.refl _⟩
    | cons => simp [rename] at ok; contradiction
  | cons d ds ih =>
    cases args with
    | nil => simp [rename] at ok; contradiction
    | cons x args =>
      obtain ⟨ne,t,h,next⟩ := rename_cons ok
      obtain ⟨nd',sub,ys,tr,p⟩ := change_roots small (fresh d (by simp)) nd h roots
      let u := Path.bind s d (eval s x).1 (eval s x).2
      have clean : ∀ q ∈ ds, q ∉ t.roots.map Prod.fst := by
        intro q m mq
        rcases sub q mq with rfl | old
        · exact ne m
        · exact fresh q (by simp [m]) old
      have same : args.map (eval s) = args.map (eval u) := by
        apply List.map_congr_left
        intro op m
        cases op with
        | const => rfl
        | var q =>
          have diff : q ≠ d := by
            intro e; subst q; exact apart d (by simp) (by simp [m])
          simp [eval,u,Path.bind,put_ne diff]
      obtain ⟨out,done,q⟩ := ih (s := u) small clean
        (fun q m bad => apart q (by simp [m]) (by simp [bad])) nd' next tr
      rw [List.map_cons,same]
      exact ⟨out,done,q.trans p⟩

theorem rename_forest (small : BoundedConstants ts.defs s.heap.start)
    (fresh : ∀ d ∈ ds, d ∉ a.roots.map Prod.fst)
    (apart : ∀ d ∈ ds, Operand.var d ∉ args)
    (nd : (a.roots.map Prod.fst).Nodup)
    (ok : rename ts a ds args = .ok b) (f : Forest ts.defs (view s) a ns) :
    Forest ts.defs (view (assign s ds (args.map (eval s)))) b ns := by
  obtain ⟨xs,t,sub,lin⟩ := f
  obtain ⟨ys,r,p⟩ := rename_roots small fresh apart nd ok t
  refine ⟨ys,r,fun _ m => sub (p.mem_iff.mp m),?_⟩
  change Linear (assign s ds (args.map (eval s))).heap.entry ys
  rw [(assign_eq _ _ _).1]
  exact linear_perm p lin

end Surface.Wasm.Memory.Path.LinearIR
