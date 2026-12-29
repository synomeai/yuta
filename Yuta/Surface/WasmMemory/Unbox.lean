import Yuta.Surface.WasmMemory.Payload
namespace Surface.Wasm.Memory.Path.LinearIR
open Pool

variable {ts : Types} {a b : Facts} {s t : State} {ns : Bank} {c : Context} {api : Interface}
    {v r : Nat} {rows : List Row} {key : String} {tail : List Task} {ys : List Value}

def Pending (defs : Shapes) (u : View) (ns : Bank) (rs : List (Nat × Root))
    (r v : Nat) (rows : List Row) (ss extra : Bank := []) :=
  ∃ row, rows[u.val v]? = some row ∧ Payload defs u ns rs r v (u.val v) row none ss extra

theorem unbox {ss extra : Bank}
    (nd : (a.roots.map Prod.fst).Nodup) (root : a.roots.lookup r = some (.cell key))
    (shape : ts.defs.lookup key = some rows) (hit : widths c.plan v r = rowWidths rows)
    (fresh : FreshName a.roots v) (ne : r ≠ v)
    (bank : Stock (layout ts.defs) (view s) ns ss a.roots extra) (g : Good s.heap) (back : Backed s.heap ns)
    (ok : setExp c s v (.tag (.var r)) = .ok t) :
    Pending ts.defs (view t)
      (update c.plan api (view s) ns (view t) ys (.ins (.set v (.tag (.var r)))::tail))
      (a.roots.filter (·.1 != r)) r v rows ss extra ∧ t.heap.start = s.heap.start ∧
      (∀ q, t.val q < modulus ∨ t.val q = s.val q) := by
  obtain ⟨all,roots,inc,lin⟩ := bank.rest
  change Roots ts.defs (view s) a.roots all at roots
  obtain ⟨xs,rest,tr,cur,keep,p⟩ := pick roots nd root
  have sub : xs ++ rest ⊆ ns := fun _ m => inc (p.mem_iff.mp m)
  have stock : Stock (layout ts.defs) (view s) ns ss (a.roots.filter (·.1 != r)) (xs ++ extra) := by
    refine ⟨bank.shared,bank.publicCells,List.append_subset.mpr ⟨(List.append_subset.mp sub).1,
      bank.present⟩,rest,keep,(List.append_subset.mp sub).2,linear_perm ?_ lin⟩
    rw [List.append_assoc]
    apply (show (xs ++ (extra ++ rest)).Perm ((extra ++ xs) ++ rest) by
      rw [← List.append_assoc]; exact List.perm_append_comm.append_right _).trans
    exact
      (by rw [List.append_assoc]; exact p.append_left _)
  have f : FreshName (a.roots.filter (·.1 != r)) v :=
    fun q k m => fresh q k (List.mem_filter.mp m).1
  generalize eq : (view s).val r = q at tr
  cases tr with
  | imm small empty =>
    have lt : s.val r < s.heap.start := by change (view s).val r < (view s).start; rwa [eq]
    have old : ¬ (view s).entry ≤ (view s).val r :=
      Nat.not_le_of_lt (Nat.lt_of_lt_of_le lt (Nat.le_trans g.table g.entry))
    simp only [setExp,openTag,Memory.immediate g lt,next] at ok
    cases ok
    simp only [update,old,false_and,↓reduceIte]
    refine ⟨⟨[],?_,[],[],stock.keep rfl rfl ?_,.nil,by simp⟩,rfl,?_⟩
    · simp [Pool.immediate,shape] at empty
      simpa only [view,afterTag,Path.bind,put_at,← eq] using empty
    · intro a k h; exact ⟨put_ne (f a k h) _ _,put_ne (f a k h) _ _⟩
    · intro a
      by_cases e : a = v
      · subst a
        have h := Nat.lt_of_lt_of_le lt (Nat.le_trans g.table (Nat.le_trans g.entry g.floor))
        exact .inl (by simp [afterTag,Path.bind,put_at]; have := g.small; unfold limit at this; unfold modulus; omega)
      · exact .inr (put_ne e _ _)
  | @cell _ rs j row x ws children lookup tag nonempty data own fields =>
    rw [shape] at lookup; cases lookup
    have m : x ∈ ns := stock.present (by simp)
    have live := back.valid x m
    have ref : Ref (view s) r x := ⟨eq.symm,cur x children rfl⟩
    have rd := header_read g live ref data
    have ptr : s.val r = x.ptr := eq
    have width : s.heap.width x.ptr = ws.length+1 := by rw [live.live.2.1]; simp [Cell.width,data]
    have ge := Nat.le_trans g.table (g.fit x.ptr (by omega)).1
    have sel : (widths c.plan v r)[j.val]? = some (ws.length+1) := by
      simp [hit,rowWidths,tag,nonempty,fields.length]
    have ww := width_correct sel (by omega)
    have non : widths c.plan v r ≠ [] := by intro h; simp [h] at sel
    have bounds : ∀ q, put s.val v j.val q < modulus ∨ put s.val v j.val q = s.val q := by
      intro a; by_cases e : a = v
      · subst a; simp [put_at]
      · exact .inr (put_ne e _ _)
    rw [ptr] at rd
    simp only [setExp,openTag,Memory.tag,ptr,Nat.not_lt_of_ge ge,↓reduceIte,rd,reclaim,ww] at ok
    by_cases old : x.ptr < s.heap.entry
    · simp only [old,↓reduceIte,next] at ok
      cases ok
      simp only [update,eq,show ¬ (view s).entry ≤ x.ptr from Nat.not_le_of_lt old,false_and,↓reduceIte]
      refine ⟨?_,rfl,bounds⟩
      unfold Pending
      simp only [view,afterTag,Path.bind,put_at]
      refine ⟨row,tag,children,ws,stock.forget.keep rfl rfl ?_,fields,?_⟩
      · intro a k h; exact ⟨put_ne (f a k h) _ _,put_ne (f a k h) _ _⟩
      · intro i w h
        exact .inl ⟨x,m,⟨eq.symm.trans (put_ne ne _ _).symm,
          ref.2.trans (put_ne ne _ _).symm⟩,old,by simpa [data] using h⟩
    · have young : (view s).entry ≤ x.ptr := Nat.le_of_not_lt old
      simp only [old,↓reduceIte] at ok
      cases parkEq : park s.heap x.ptr (ws.length+1) with
      | trap | violation => rw [parkEq] at ok; contradiction
      | ok h q =>
        rw [parkEq] at ok
        cases ok
        obtain ⟨_,_,rfl,rfl⟩ := park_inv parkEq
        simp only [update,eq,young,non,ne_eq,not_false_eq_true,and_self,↓reduceIte]
        let z : Ticket := ⟨v,r,j.val,s.val r,s.gen r,s.heap.mem,none⟩
        refine ⟨?_,rfl,bounds⟩
        unfold Pending
        simp only [view,afterTag,Path.bind,put_at]
        refine ⟨row,tag,children,ws,(stock.drop back.unique own young).keep rfl rfl ?_,fields,?_⟩
        · intro a k h; exact ⟨put_ne (f a k h) _ _,put_ne (f a k h) _ _⟩
        · intro i w h
          refine .inr ⟨permit z,?_,rfl,put_ne ne _ _,put_ne ne _ _,rfl,rfl,rfl,?_,?_⟩
          · have le : s.heap.entry ≤ s.val r := by rw [ptr]; exact young
            simp [le,ww,z]
          · change i+1 < s.heap.width (s.val r)
            rw [ptr,width]; exact Nat.succ_lt_succ (List.getElem?_eq_some_iff.mp h).choose
          · change s.heap.mem (addr (s.val r) (i+1)) = w
            rw [ptr]; exact live.words _ _ (by simpa [data] using h)

end Surface.Wasm.Memory.Path.LinearIR
