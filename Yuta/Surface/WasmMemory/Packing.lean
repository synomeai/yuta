import Yuta.Surface.WasmMemory.Values
namespace Surface.Wasm.Memory.Path.LinearIR
open Pool

variable {D : Layout} {rs : List (Nat × Root)} {s t : State} {ns ss xs : Bank}
    {u z : View} {r v d : Nat} {k : Kind} {c : Context} {api : Interface} {tail : List Task}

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

inductive Packs (D : Layout) (j : Word) (k : Kind) : Option String → Kind → Prop where
  | box {key rows} (shape : D.defs.lookup key = some rows)
      (row : rows[j.val]? = some [k.field]) (decl : D.shared key j.val 0 = k.scalarType)
      (ok : Storable k) : Packs D j k (some key) (.box key j k)
  | clo (ok : Storable k) : Packs D j k none (.clo j k)

def mk (d r : Nat) (j : Word) (key : Option String) :=
  Ins.set d (.make [.const j.val,.var r] key)

theorem reword (j : Word) : word j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)

theorem pack_step {j : Word} {key : Option String} {kind : Kind} {ys : List Value}
    (p : Packs D j k key kind) (fresh : FreshName rs d)
    (loc : Local D (view s) ns rs r k) (g : Good s.heap) (b : Backed s.heap ns)
    (step : Step c s (.ins (mk d r j key)::tail) t l) :
    l = tail ∧ Local D (view t)
      (update c.plan api (view s) ns (view t) ys (.ins (mk d r j key)::tail)) rs d kind := by
  obtain ⟨ss,xs,stock,obj,cur,bound⟩ := loc
  cases step with
  | set e =>
    simp only [setExp,build,next,eval,List.map_cons,List.map_nil,reword] at e
    split at e <;> try contradiction
    next h q made =>
      cases e
      have effect := make_safe (xs := [j.val,s.val r]) g (by simp) (by simp [limit]) true c.grow
      rw [made] at effect
      have after := b.make g made effect
      have st := (make_layout made).2
      have ent := (make_frame g made).2.entry
      let x := freshCell q (h.epoch q) [j.val,s.val r]
      have ne : ∀ y ∈ ns, q ≠ y.ptr := by
        intro y m eq
        have no : q ∉ ns.map Cell.ptr := (List.nodup_cons.mp after.unique).1
        exact no (eq.symm ▸ List.mem_map_of_mem m)
      let z := view (Path.bind {barrier s with heap := h} d q (h.epoch q))
      have qv : z.val d = q := put_at _ _ _
      have qg : z.gen d = h.epoch q := put_at _ _ _
      have keep : Stock D z ns ss rs xs := stock.keep st ent (by
        intro a i m
        exact ⟨put_ne (fresh a i m) _ _,put_ne (fresh a i m) _ _⟩)
      obtain ⟨rest,roots,sub,lin⟩ := keep.rest
      have newStock : Stock D z (x::ns) ss rs (x::xs) := by
        refine ⟨fun _ m => List.mem_cons_of_mem _ (stock.shared m),stock.publicCells,
          List.cons_subset_cons _ stock.present,rest,roots,fun _ m => List.mem_cons_of_mem _ (sub m),?_⟩
        exact List.pairwise_cons.mpr ⟨fun y m => .inl (ne y
          ((List.append_subset.mpr ⟨stock.present,sub⟩) m)),lin⟩
      have newObj : ValueAt D z.start ss kind q (x::xs) := by
        have w : x.data = [j,word (s.val r)] := by simp [x,freshCell,reword]
        have child : ValueAt D z.start ss k (word (s.val r)).val xs := by
          change ValueAt D h.start ss k (s.val r % modulus) xs
          change s.val r < modulus at bound
          rw [st,Nat.mod_eq_of_lt bound]; exact obj
        cases p with
        | box a b dec ok => exact .box a b dec ok w rfl child
        | clo ok => exact .clo ok w rfl child
      have small : q < modulus := by
        have pos := effect.1.2.1.1.1
        have width := effect.1.2.1.1.2.1
        exact Nat.lt_trans (effect.1.1.range (p := q) (by omega)).2 (by decide)
      refine ⟨rfl,?_⟩
      simp only [mk,update,arg,List.map_cons,List.map_nil,reword,view,Path.bind,put_at]
      change Local D z (x::ns) rs d kind
      unfold Local
      rw [qv,qg]
      refine ⟨ss,x::xs,newStock,newObj,⟨?_,?_⟩,small⟩
      · intro y tail eq; cases eq; rfl
      · intro y m eq; exact False.elim (ne y (stock.shared m) eq.symm)

end Surface.Wasm.Memory.Path.LinearIR
