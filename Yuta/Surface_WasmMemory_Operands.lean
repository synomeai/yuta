import Yuta.Surface_WasmMemory_Transfer
namespace Surface.Wasm.Memory.Path
open Pool

variable {s : State} {ns : Bank} {x : Cell} {r v i off : Nat} {ts : Types} {info : IR.Info}

theorem live_read (g : Good s.heap) (b : Resides s.heap x)
    (d : Ref (view s) r x) (lt : i < x.width) :
    load s.heap (s.val r) i (s.gen r) =
      .ok s.heap (s.heap.mem (addr (s.val r) i)).val := by
  obtain ⟨⟨pos,w,f⟩,e,_,_⟩ := b
  have p : x.ptr = s.val r := d.1
  have q : x.gen = s.gen r := d.2
  rw [← p,← q]
  simp [load,w,g.valid pos w,Nat.not_le_of_lt lt,f,e]

theorem header_read {j : Word} {data : List Word} (g : Good s.heap)
    (b : Resides s.heap x) (d : Ref (view s) r x) (z : x.data = j::data) :
    load s.heap (s.val r) 0 (s.gen r) = .ok s.heap j.val := by
  rw [live_read g b d b.live.1,← (show x.ptr = s.val r from d.1),
    b.words 0 j (by simp [z])]

theorem scalar_tag (g : Good s.heap) (back : Backed s.heap ns)
    (a : ScalarBox (view s) ns r) (v : Nat) :
    ∃ t, openTag s v r [] = .ok t := by
  rcases a with small | ⟨x,m,d,_⟩
  · simp [openTag,Memory.immediate g (show s.val r < s.heap.start from small),next]
  · have b := back.valid _ m
    have ge := Nat.le_trans g.table (g.fit x.ptr (by rw [b.live.2.1]; exact b.live.1)).1
    rw [show x.ptr = s.val r from d.1] at ge
    have h : ∀ j, tagWidth [] j = none := by intro j; simp [tagWidth]
    simp only [openTag,tag,Nat.not_lt_of_ge ge,↓reduceIte,live_read g b d b.live.1,h,reclaim]
    simp [next]

theorem field_read (g : Good s.heap) (ready : Ready info s) (back : Backed s.heap ns)
    (d : Field info (view s) ns v r off) :
    off % 8 = 0 ∧ ∃ t j, read s v r (off/8) = .ok t j := by
  obtain ⟨i,rfl,pos,old|loan⟩ := d
  · obtain ⟨x,m,ref,_,lt⟩ := old
    have rd := live_read g (back.valid _ m) ref lt
    rw [show 8*i/8 = i by omega]
    exact ⟨by omega,s.heap,_,by simp only [read,rd]; rfl⟩
  · obtain ⟨z,m,root,ptr,gen,active,decl,lt⟩ := loan
    obtain ⟨x,mem,rfl⟩ := List.mem_map.mp m
    rw [show 8*i/8 = i by omega]
    exact ⟨by omega,_,_,read_active (s := s) (r := r) (v := v) (i := i)
      g ready mem ptr gen root active decl lt⟩

def rowWidths (rows : List Row) := rows.map fun row => if row.isEmpty then 0 else row.length+1

theorem owned_tag {a : Facts} {key : String} {rows : List Row}
    (g : Good s.heap) (back : Backed s.heap ns) (forest : Forest ts.defs (view s) a ns)
    (root : a.roots.lookup r = some (.cell key)) (shape : ts.defs.lookup key = some rows)
    (reg : ∀ n ∈ rowWidths rows, 0 < n → n ∈ s.heap.sizes) (v : Nat) :
    ∃ t, openTag s v r (rowWidths rows) = .ok t := by
  obtain ⟨xs,tree,sub,cur⟩ := forest.get root
  generalize eq : (view s).val r = addr_ at tree
  cases tree with
  | imm small _ =>
    have lt : s.val r < s.heap.start := show (view s).val r < (view s).start by rwa [eq]
    simp [openTag,Memory.immediate g lt,next]
  | @cell _ rs j row x payload children lookup tag ne data own fields =>
    rw [shape] at lookup
    cases lookup
    have m : x ∈ ns := sub (by simp)
    have b := back.valid x m
    have w : x.width = row.length+1 := by simp [Cell.width,data,fields.length]
    have pos := b.live.1
    have sel : (rowWidths rows)[j.val]? = some x.width := by simp [rowWidths,tag,ne,w]
    have p : s.val r = x.ptr := eq
    have gen : s.gen r = s.heap.epoch x.ptr := (cur x children rfl).symm.trans b.gen
    have small := g.address (p := x.ptr) (by rw [b.live.2.1]; exact pos)
    have head : s.heap.mem x.ptr = j := by rw [← small]; exact b.words 0 j (by simp [data])
    have boxed := tag_box g b.live (ws := rowWidths rows) (by rwa [head])
      (reg _ (List.mem_of_getElem? sel) pos) (b.internal own)
    simp only [openTag,p,gen,boxed.1,next]
    exact ⟨_,rfl⟩

end Surface.Wasm.Memory.Path
