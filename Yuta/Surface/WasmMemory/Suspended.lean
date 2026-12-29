import Yuta.Surface.WasmMemory.RowSteps

namespace Surface.Wasm.Memory.Path.LinearIR.Rows.Multi
open Pool

-- A local construction may put a shared reference into a non-owned field.
-- Keep its equality both in the live record and in every ticket for r.
def Memo (u : View) (ns : Bank) (r i src : Nat) :=
  (∀ x ∈ ns, Ref u r x → ∃ w, x.data[i+1]? = some w ∧ w.val = u.val src) ∧
  (∀ z ∈ u.permissions, z.root = r → (z.saved (i+1)).val = u.val src)

-- The bank index is the concatenation of all unread child forests.
inductive Saved (ts : Types) (u : View) (ns : Bank) : List Phase → Bank → Prop where
  | pending {r v rows row ws xs ms ys}
      (hit : rows[u.val v]? = some row)
      (ch : Children ts.defs u.start row ws xs)
      (loan : ∀ i w, ws[i]? = some w → Slot u ns r v (u.val v) i w none)
      (tail : Saved ts u ns ms ys) :
      Saved ts u ns (.pending r v rows :: ms) (xs ++ ys)
  | active {r v j row ws xs ms ys}
      (ch : Children ts.defs u.start row ws xs)
      (loan : ∀ i w, ws[i]? = some w → Slot u ns r v j i w (some (slots ts.info v j)))
      (tail : Saved ts u ns ms ys) :
      Saved ts u ns (.active r v j row :: ms) (xs ++ ys)
  | memo {r i src ms xs} (h : Memo u ns r i src)
      (tail : Saved ts u ns ms xs) : Saved ts u ns (.memo r i src::ms) xs
  | target {r allowed n ms xs}
      (known : ∀ x ∈ ns, Ref u r x → ∃ j ws, x.data = j::ws ∧ ws.length = n ∧ (j,n) ∈ allowed)
      (tail : Saved ts u ns ms xs) : Saved ts u ns (.target r allowed n::ms) xs
  | nil : Saved ts u ns [] []

def Avoid (ms : List Phase) (d : Nat) :=
  ∀ m ∈ ms, match m with
    | .pending r v _ | .active r v .. => r ≠ d ∧ v ≠ d
    | .memo r _ src => r ≠ d ∧ src ≠ d
    | .target r .. => r ≠ d

variable {ts : Types} {u z : View} {ns bs xs ss : Bank} {s t : State} {ms : List Phase}
  {r v d : Nat} {c : Context} {api : Interface} {ys : List Value} {tail : List Task}

structure Shift (u z : View) (ns bs : Bank) (d : Nat) : Prop where
  start : z.start = u.start
  entry : z.entry = u.entry
  width : z.width = u.width
  val : ∀ q, q ≠ d → z.val q = u.val q
  gen : ∀ q, q ≠ d → z.gen q = u.gen q
  keep : ∀ x ∈ ns, x.ptr < u.entry → x ∈ bs
  subset : bs ⊆ ns
  memo : ∀ {r i src}, r ≠ d → src ≠ d → Memo u ns r i src → Memo z bs r i src
  permits : ∀ x ∈ u.permissions, x.tag ≠ d → x ∈ z.permissions

theorem Shift.slot (h : Shift u z ns bs d) (ne : r ≠ d) (tv : v ≠ d)
    {j i : Nat} {w : Word} {fs} (a : Slot u ns r v j i w fs) : Slot z bs r v j i w fs := by
  rcases a with ⟨x,m,ref,old,data⟩ | ⟨x,m,root,p,g,tag,arm,f,l,w⟩
  · exact .inl ⟨x,h.keep x m old,⟨ref.1.trans (h.val r ne).symm,
      ref.2.trans (h.gen r ne).symm⟩,by rwa [h.entry],data⟩
  · exact .inr ⟨x,h.permits x m (tag.symm ▸ tv),root,(h.val r ne).trans p,
      (h.gen r ne).trans g,tag,arm,f,by rwa [h.width],w⟩

theorem Saved.shift (a : Saved ts u ns ms xs) (h : Shift u z ns bs d) (fresh : Avoid ms d) :
    Saved ts z bs ms xs := by
  induction a with
  | nil => exact .nil
  | @memo r i src _ _ known _ ih =>
    have ne : r ≠ d ∧ src ≠ d := fresh _ List.mem_cons_self
    exact .memo (h.memo ne.1 ne.2 known) (ih (fun m mem => fresh m (List.mem_cons_of_mem _ mem)))
  | @target r _ _ _ _ known _ ih =>
    have ne : r ≠ d := fresh _ List.mem_cons_self
    refine .target ?_ (ih (fun m mem => fresh m (List.mem_cons_of_mem _ mem)))
    intro x m ref
    exact known x (h.subset m) ⟨ref.1.trans (h.val r ne),ref.2.trans (h.gen r ne)⟩
  | @pending r v rows row ws left rest right hit ch loan _ ih =>
    have ne : r ≠ d ∧ v ≠ d := fresh _ (by exact List.mem_cons_self)
    apply Saved.pending (row := row) (ws := ws) (by rwa [h.val v ne.2]) (by rwa [h.start])
    · rw [h.val v ne.2]; exact fun i w m => h.slot ne.1 ne.2 (loan i w m)
    · exact ih (fun m mem => fresh m (List.mem_cons_of_mem _ mem))
  | @active r v j row ws left rest right ch loan _ ih =>
    have ne : r ≠ d ∧ v ≠ d := fresh _ (by exact List.mem_cons_self)
    exact .active (ws := ws) (by rwa [h.start]) (fun i w m => h.slot ne.1 ne.2 (loan i w m))
      (ih (fun m mem => fresh m (List.mem_cons_of_mem _ mem)))

theorem arm_shift (info : IR.Info) (j : Nat) :
    Shift (view s) (view (Path.arm info s (.var v) j)) ns ns v := by
  refine ⟨rfl,rfl,rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ m _ => m,List.Subset.refl _,?_,?_⟩
  · intro r i src _ _ h
    refine ⟨h.1,?_⟩
    intro z m root
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    have old := h.2 (permit y) (List.mem_map_of_mem hy)
    unfold Path.activate at root ⊢
    split at root
    · next h => simp only [h,↓reduceIte]; exact old root
    · next h => simp only [h]; exact old root
  intro z m ne
  obtain ⟨x,h,rfl⟩ := List.mem_map.mp m
  have same : Path.activate info v j x = x := by
    simp [Path.activate,show x.tag ≠ v from ne]
  exact List.mem_map_of_mem (same ▸ (show Path.activate info v j x ∈ s.tickets.map
    (Path.activate info v j) from List.mem_map_of_mem h))

theorem tag_layout {h b : Heap} {p g j : Nat} {ws : List Nat}
    (e : tag h p g ws = .ok b j) :
    b.start = h.start ∧ b.entry = h.entry ∧ b.width = h.width := by
  unfold tag at e
  split at e
  · generalize eq : reclaim h p _ = y at e
    cases y <;> try contradiction
    cases e
    unfold reclaim at eq
    split at eq
    · cases eq; exact ⟨rfl,rfl,rfl⟩
    split at eq
    · obtain ⟨_,_,rfl,_⟩ := park_inv eq
      exact ⟨rfl,rfl,rfl⟩
    · cases eq; exact ⟨rfl,rfl,rfl⟩
  · rename_i x hx
    cases x <;> simp_all

theorem tag_shift (back : Backed s.heap ns)
    (source : s.heap.entry ≤ s.val r → ∃ x ∈ ns, Ref (view s) r x) (e : setExp c s v (.tag (.var r)) = .ok t) :
    Shift (view s) (view t) ns
      (update c.plan api (view s) ns (view t) ys (.ins (.set v (.tag (.var r)))::tail)) v := by
  simp only [setExp,openTag,next] at e
  split at e <;> try contradiction
  next h j eq =>
    cases e
    obtain ⟨st,en,wd⟩ := tag_layout eq
    refine ⟨st,en,wd,fun _ ne => put_ne ne _ _,fun _ ne => put_ne ne _ _,?_,?_,?_,?_⟩
    · intro x m old
      simp only [update]
      split
      · next young =>
          have ne := Nat.ne_of_lt (Nat.lt_of_lt_of_le old young.1)
          exact List.mem_filter.mpr ⟨m,by simp [ne]⟩
      · exact m
    · simp only [update]; split
      · exact fun _ m => (List.mem_filter.mp m).1
      · exact List.Subset.refl _
    · intro q i src nq nsr old
      constructor
      · intro x m ref
        have sub : x ∈ ns := by
          simp only [update] at m
          split at m
          · exact (List.mem_filter.mp m).1
          · exact m
        simpa only [view,afterTag,Path.bind,put_ne nq,put_ne nsr] using
          old.1 x sub (by simpa only [Ref,view,afterTag,Path.bind,put_ne nq] using ref)
      · intro z mem root
        simp only [view,afterTag,Path.bind,put_ne nsr] at mem ⊢
        split at mem
        · next issue =>
          rw [List.map_cons] at mem
          rcases List.mem_cons.mp mem with eq | prev
          · subst z
            change r = q at root
            subst q
            obtain ⟨x,m,ref⟩ := source (by simp at issue; exact issue.1)
            obtain ⟨w,data,value⟩ := old.1 x m ref
            change (s.heap.mem (addr (s.val r) (i+1))).val = s.val src
            rw [← (show x.ptr = s.val r from ref.1),(back.valid x m).words _ _ data]
            exact value
          · exact old.2 z prev root
        · exact old.2 z mem root
    · intro z m _
      simp only [view,afterTag,Path.bind] at *
      split <;> simp [m]

end Surface.Wasm.Memory.Path.LinearIR.Rows.Multi
