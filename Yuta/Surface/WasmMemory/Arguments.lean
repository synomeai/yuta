import Yuta.Surface.WasmMemory.Many
namespace Surface.Wasm.Memory.Path.LinearIR.Rows.Multi
open Pool

variable {ts : Types} {u z : View} {ns bs xs ss : Bank} {s t : State} {ms : List Phase}
  {r v d : Nat} {c : Context} {api : Interface} {ys : List Value} {tail : List Task}
  {D : Layout} {a b : Facts} {Γ : Env} {plan : PoolPlan} {l : List Task}

variable {defs : Shapes} {row : Row} {args : List Operand}

-- Erasure permits a word to be copied, never to be dereferenced.
def erased : Option String → Kind
  | none => .num
  | some key => .tree key

theorem move_args (small : BoundedConstants defs u.start)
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
        exact ⟨_,_,.cons ⟨[],by simp,by simp,by simp,.num,by simp [CurrentAt],lt⟩ ch,rest,p⟩
      | some key =>
        cases op with
        | const j =>
          obtain ⟨imm,rfl⟩ := h
          obtain ⟨_,_,ch,rest,p⟩ := ih next nd roots sub
          have tr : Tree defs u.start (.cell key) (arg u (.const j)).1 [] := by
            simp only [arg,word,Nat.mod_eq_of_lt (small key j imm).2]
            exact .imm (small key j imm).1 imm
          exact ⟨_,_,.cons ⟨[],by simp,by simp,by simp,.tree tr,by simp [CurrentAt],
            (word j).isLt⟩ ch,rest,p⟩
        | var r =>
          obtain ⟨get,rfl⟩ := h
          obtain ⟨xs,ys,tr,cur,rem,p⟩ := pick roots nd get
          have incl := List.append_subset.mp (show xs ++ ys ⊆ bs from fun _ m => sub (p.mem_iff.mp m))
          obtain ⟨zs,us,ch,rest,q⟩ := ih next (nd.sublist (List.filter_sublist.map _)) rem incl.2
          exact ⟨_,_,.cons ⟨[],by simp,by simp,incl.1,.tree tr,⟨cur,by simp⟩,wordSize r⟩ ch,
            rest,by rw [List.append_assoc]; exact (q.append_left xs).trans p⟩

def attach : List Nat → Row → List (Nat × Root) → Option (List (Nat × Root))
  | [], [], rs => some rs
  | d::ds, k::ks, rs =>
    if d ∈ rs.map Prod.fst then none else attach ds ks (addField rs d k)
  | _, _, _ => none

theorem install {ds : List Nat} {rs out : List (Nat × Root)} {rest : Bank}
    (small : Bounds s) (ok : attach ds row rs = some out)
    (given : Tuple (layout defs) s.heap.start ns (row.map erased) ys xs)
    (roots : Roots defs (view s) rs rest) (sub : rest ⊆ ns)
    (lin : Linear s.heap.entry (xs ++ rest)) :
    Bounds (assign s ds ys) ∧ ∃ zs, Roots defs (view (assign s ds ys)) out zs ∧
      zs ⊆ ns ∧ Linear s.heap.entry zs := by
  induction ds generalizing row rs rest s ys xs with
  | nil =>
    cases row <;> try contradiction
    cases ok; cases given
    exact ⟨small,_,roots,sub,lin⟩
  | cons d ds ih =>
    cases row with
    | nil => contradiction
    | cons k ks =>
      simp only [attach] at ok
      split at ok <;> try contradiction
      next fresh =>
        cases given with
        | @cons _ y left _ vs right field tail =>
          obtain ⟨_,_,_,inc,obj,cur,lt⟩ := field
          let z := Path.bind s d y.1 y.2
          have bound : Bounds z := by
            intro q
            by_cases e : q = d
            · subst q; simpa [z,Path.bind,put_at] using lt
            · simpa [z,Path.bind,put_ne e] using small q
          have keep : Roots defs (view z) rs rest := by
            refine roots_keep (D := layout defs) roots rfl ?_
            intro q k m
            have ne : q ≠ d := fun e => fresh (e ▸ List.mem_map_of_mem (f := Prod.fst) m)
            exact ⟨put_ne ne _ _,put_ne ne _ _⟩
          have tree := obj.project
          cases k with
          | none =>
            change left = [] at tree
            subst left; exact ih bound ok tail keep sub lin
          | some key =>
            change Tree defs s.heap.start (.cell key) y.1 left at tree
            apply ih (s := z) (rest := left ++ rest) bound ok tail _ (List.append_subset.mpr ⟨inc,sub⟩)
            · apply linear_perm _ lin
              rw [← List.append_assoc]; exact List.perm_append_comm.append_right _
            · refine .cons ?_ ?_ keep
              · simpa only [view,z,Path.bind,put_at] using tree
              · simpa only [view,z,Path.bind,put_at] using cur.1

end Surface.Wasm.Memory.Path.LinearIR.Rows.Multi
