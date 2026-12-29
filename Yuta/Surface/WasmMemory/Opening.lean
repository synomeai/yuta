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

def Loan (u : View) (ns : Bank) (r v : Nat) (j w : Word) (fs : Option (List (Nat × Nat))) :=
  (∃ x ∈ ns, Ref u r x ∧ x.ptr < u.entry ∧ x.data = [j,w]) ∨
  (∃ z ∈ u.permissions, z.root = r ∧ u.val r = z.ptr ∧ u.gen r = z.gen ∧
    z.tag = v ∧ z.arm = j.val ∧ z.fields = fs ∧ 1 < u.width z.ptr ∧ z.saved 1 = w)

def Opened (D : Layout) (u : View) (ns : Bank) (rs : List (Nat × Root))
    (r v : Nat) (j : Word) (k : Kind) (fs : Option (List (Nat × Nat))) :=
  u.val v = j.val ∧ ∃ ss xs w, Stock D u ns ss rs xs ∧
    ValueAt D u.start ss k w.val xs ∧ Loan u ns r v j w fs

theorem tag_step {key : String} {ys : List Value}
    (hit : (widths c.plan v r)[j.val]? = some 2) (fresh : FreshName rs v) (ne : r ≠ v)
    (loc : Local D (view s) ns rs r (.box key j k)) (g : Good s.heap) (b : Backed s.heap ns)
    (step : Step c s (.ins (.set v (.tag (.var r)))::tail) t l) :
    l = tail ∧ Opened D (view t)
      (update c.plan api (view s) ns (view t) ys (.ins (.set v (.tag (.var r)))::tail))
      rs r v j k none := by
  obtain ⟨ss,xs,stock,obj,cur,_⟩ := loc
  generalize eq : (view s).val r = p at obj
  cases obj with
  | @box _ _ x _ w _ children _ _ _ _ data own child =>
    have m : x ∈ ns := stock.present (by simp)
    have live := b.valid x m
    have ref : Ref (view s) r x := ⟨eq.symm,cur.1 x children rfl⟩
    have rd := header_read g live ref data
    have ptr : s.val r = x.ptr := eq
    have width : s.heap.width x.ptr = 2 := by rw [live.live.2.1]; simp [Cell.width,data]
    have ge := Nat.le_trans g.table (g.fit x.ptr (by omega)).1
    have ww := width_correct hit (by decide)
    have non : widths c.plan v r ≠ [] := by intro h; simp [h] at hit
    cases step with
    | set ok =>
      rw [ptr] at rd
      simp only [setExp,openTag,tag,ptr,Nat.not_lt_of_ge ge,↓reduceIte,rd,reclaim,ww] at ok
      by_cases old : x.ptr < s.heap.entry
      · simp only [old,↓reduceIte,next] at ok
        cases ok
        simp only [update,show (view s).val r = x.ptr from eq,
          show ¬ (view s).entry ≤ x.ptr from Nat.not_le_of_lt old,false_and,↓reduceIte]
        refine ⟨trivial,put_at _ _ _,ss,children,w,stock.forget.keep rfl rfl ?_,child,.inl
          ⟨x,m,⟨?_,?_⟩,old,data⟩⟩
        · intro a i h; exact ⟨put_ne (fresh a i h) _ _,put_ne (fresh a i h) _ _⟩
        · exact eq.symm.trans (put_ne ne _ _).symm
        · exact ref.2.trans (put_ne ne _ _).symm
      · have young : (view s).entry ≤ x.ptr := Nat.le_of_not_lt old
        simp only [old,↓reduceIte] at ok
        cases parkEq : park s.heap x.ptr 2 with
        | trap | violation => rw [parkEq] at ok; contradiction
        | ok h q =>
          rw [parkEq] at ok
          cases ok
          obtain ⟨_,_,rfl,rfl⟩ := park_inv parkEq
          simp only [update,eq,young,non,ne_eq,not_false_eq_true,and_self,↓reduceIte]
          let z : Ticket := ⟨v,r,j.val,s.val r,s.gen r,s.heap.mem,none⟩
          refine ⟨trivial,put_at _ _ _,ss,children,w,
            (stock.drop b.unique own young).keep rfl rfl ?_,child,
            .inr ⟨permit z,?_,rfl,put_ne ne _ _,put_ne ne _ _,rfl,rfl,rfl,?_,?_⟩⟩
          · intro a i h; exact ⟨put_ne (fresh a i h) _ _,put_ne (fresh a i h) _ _⟩
          · have le : s.heap.entry ≤ s.val r := by rw [ptr]; exact young
            simp [view,afterTag,Path.bind,le,ww,z]
          · change 1 < s.heap.width (s.val r); rw [ptr,width]; decide
          · change s.heap.mem (addr (s.val r) 1) = w
            rw [ptr]; exact live.words _ _ (by simp [data])

end Surface.Wasm.Memory.Path.LinearIR
