import Yuta.Surface.WasmMemory.RowSound

namespace Surface.Wasm.Memory.Path.LinearIR.Rows.Multi
open Pool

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
  | target {r j n ms xs}
      (known : ∀ x ∈ ns, Ref u r x → ∃ ws, x.data = j::ws ∧ ws.length = n)
      (tail : Saved ts u ns ms xs) : Saved ts u ns (.target r j n::ms) xs
  | nil : Saved ts u ns [] []

def Avoid (ms : List Phase) (d : Nat) :=
  ∀ m ∈ ms, match m with
    | .pending r v _ | .active r v .. => r ≠ d ∧ v ≠ d
    | .free => True
    | .target .. => False

variable {ts : Types} {u z : View} {ns bs xs ss : Bank} {s t : State} {ms : List Phase}
  {r v d : Nat} {c : Context} {api : Interface} {ys : List Value} {tail : List Task}

structure Shift (u z : View) (ns bs : Bank) (d : Nat) : Prop where
  start : z.start = u.start
  entry : z.entry = u.entry
  width : z.width = u.width
  val : ∀ q, q ≠ d → z.val q = u.val q
  gen : ∀ q, q ≠ d → z.gen q = u.gen q
  keep : ∀ x ∈ ns, x.ptr < u.entry → x ∈ bs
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
  | target => exact False.elim (fresh _ List.mem_cons_self)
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
  refine ⟨rfl,rfl,rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ m _ => m,?_⟩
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

theorem tag_shift (e : setExp c s v (.tag (.var r)) = .ok t) :
    Shift (view s) (view t) ns
      (update c.plan api (view s) ns (view t) ys (.ins (.set v (.tag (.var r)))::tail)) v := by
  simp only [setExp,openTag,next] at e
  split at e <;> try contradiction
  next h j eq =>
    cases e
    obtain ⟨st,en,wd⟩ := tag_layout eq
    refine ⟨st,en,wd,fun _ ne => put_ne ne _ _,fun _ ne => put_ne ne _ _,?_,?_⟩
    · intro x m old
      simp only [update]
      split
      · next young =>
          have ne := Nat.ne_of_lt (Nat.lt_of_lt_of_le old young.1)
          exact List.mem_filter.mpr ⟨m,by simp [ne]⟩
      · exact m
    · intro z m _
      simp only [view,afterTag,Path.bind] at *
      split <;> simp [m]

end Surface.Wasm.Memory.Path.LinearIR.Rows.Multi
