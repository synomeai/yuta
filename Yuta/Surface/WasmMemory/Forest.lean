import Yuta.Surface.WasmMemory.Schedule

namespace Surface.Wasm.Memory.Path
open Pool

-- Descriptions contain no live/free bit and no proof about linear memory.
structure Cell where
  ptr : Nat
  gen : Nat
  privateCell : Bool
  data : List Word

abbrev Bank := List Cell

def Cell.width (x : Cell) := x.data.length
def Cell.ref (x : Cell) : Value := (x.ptr,x.gen)

structure Resides (h : Heap) (x : Cell) : Prop where
  live : Live h x.ptr x.width
  gen : x.gen = h.epoch x.ptr
  internal : x.privateCell = true → h.entry ≤ x.ptr → h.outside x.ptr = false
  words : ∀ i w, x.data[i]? = some w → h.mem (addr x.ptr i) = w

structure Backed (h : Heap) (ns : Bank) : Prop where
  unique : (ns.map Cell.ptr).Nodup
  valid : ∀ x ∈ ns, Resides h x

-- An owned child is followed only through a some field. The footprint
-- records occurrences, so a repeated edge produces a repeated address.
mutual
inductive Tree (defs : Shapes) (start : Nat) : Root → Nat → Bank → Prop where
  | imm {key j} (small : j < start) (empty : Pool.immediate defs key j = true) :
      Tree defs start (.cell key) j []
  | cell {key rows j row x payload children}
      (shape : defs.lookup key = some rows) (tag : rows[j.val]? = some row) (nonempty : row ≠ [])
      (data : x.data = j :: payload) (own : x.privateCell = true)
      (fields : Children defs start row payload children) :
      Tree defs start (.cell key) x.ptr (x::children)
  | closure {row x j payload children}
      (data : x.data = j :: payload) (own : x.privateCell = true)
      (fields : Children defs start row payload children) :
      Tree defs start (.closure row) x.ptr (x::children)
inductive Children (defs : Shapes) (start : Nat) : Row → List Word → Bank → Prop where
  | nil : Children defs start [] [] []
  | skip {row ws xs w} (tail : Children defs start row ws xs) :
      Children defs start (none::row) (w::ws) xs
  | child {key row ws xs ys w} (head : Tree defs start (.cell key) w.val xs)
      (tail : Children defs start row ws ys) :
      Children defs start (some key::row) (w::ws) (xs ++ ys)
end

-- Project away the heap contents, free lists and ownership bits.
structure Permit where
  root : Nat
  ptr : Nat
  gen : Nat
  tag : Nat
  arm : Nat
  fields : Option (List (Nat × Nat))
  saved : Nat → Word

def permit (x : Ticket) : Permit := ⟨x.root,x.ptr,x.gen,x.tag,x.arm,x.fields,fun i => x.before (addr x.ptr i)⟩

structure View where
  val : Nat → Nat
  gen : Nat → Nat
  start : Nat
  entry : Nat
  sizes : List Nat
  width : Nat → Nat
  permissions : List Permit

def view (s : State) : View :=
  ⟨s.val,s.gen,s.heap.start,s.heap.entry,s.heap.sizes,s.heap.width,s.tickets.map permit⟩

def Ref (u : View) (r : Nat) (x : Cell) := x.ptr = u.val r ∧ x.gen = u.gen r

inductive Roots (defs : Shapes) (u : View) : List (Nat × Root) → Bank → Prop where
  | nil : Roots defs u [] []
  | cons {r k rs xs ys} (tree : Tree defs u.start k (u.val r) xs)
      (current : ∀ x rest, xs = x::rest → x.gen = u.gen r)
      (tail : Roots defs u rs ys) : Roots defs u ((r,k)::rs) (xs ++ ys)

-- The bank has one record per address. Only pre-entry occurrences can repeat.
def Linear (entry : Nat) (xs : Bank) :=
  xs.Pairwise fun x y => x.ptr ≠ y.ptr ∨ x.ptr < entry

def Forest (defs : Shapes) (u : View) (a : Facts) (ns : Bank) :=
  ∃ used, Roots defs u a.roots used ∧ used ⊆ ns ∧ Linear u.entry used

def ScalarBox (u : View) (ns : Bank) (r : Nat) :=
  u.val r < u.start ∨ ∃ x ∈ ns, Ref u r x ∧ x.privateCell = false

def Field (info : IR.Info) (u : View) (ns : Bank) (v r off : Nat) :=
  ∃ i, off = 8*i ∧ 0 < i ∧
    ((∃ x ∈ ns, Ref u r x ∧ x.ptr < u.entry ∧ i < x.width) ∨
     (∃ z ∈ u.permissions, z.root = r ∧ u.val r = z.ptr ∧ u.gen r = z.gen ∧
       z.fields = some (slots info z.tag z.arm) ∧ (v,i) ∈ slots info z.tag z.arm ∧
       i < u.width z.ptr))

theorem Children.length {defs start row ws ns} (d : Children defs start row ws ns) :
    ws.length = row.length := by
  induction row generalizing ws ns with
  | nil => cases d; rfl
  | cons k row ih =>
    cases d with
    | skip t | child _ t => simp [ih t]

theorem Roots.get {defs u rs ns r k} (d : Roots defs u rs ns) (m : (r,k) ∈ rs) :
    ∃ xs, Tree defs u.start k (u.val r) xs ∧ xs ⊆ ns ∧
      ∀ x rest, xs = x::rest → x.gen = u.gen r := by
  induction d with
  | nil => contradiction
  | @cons q key tail xs ys tree current _ ih =>
    rcases List.mem_cons.mp m with e | m
    · cases e
      exact ⟨_,tree,fun _ h => List.mem_append_left _ h,current⟩
    · obtain ⟨_,t,sub,c⟩ := ih m
      exact ⟨_,t,fun _ h => List.mem_append_right _ (sub h),c⟩

theorem Forest.get {defs u a ns r k} (forest : Forest defs u a ns)
    (m : a.roots.lookup r = some k) :
    ∃ xs, Tree defs u.start k (u.val r) xs ∧ xs ⊆ ns ∧
      ∀ x rest, xs = x::rest → x.gen = u.gen r := by
  obtain ⟨_,t,inc,_⟩ := forest
  obtain ⟨l₁,l₂,e,_⟩ := List.lookup_eq_some_iff.mp m
  obtain ⟨_,tr,sub,cur⟩ := t.get (r := r) (k := k) (by simp [e])
  exact ⟨_,tr,fun _ h => inc (sub h),cur⟩

theorem forest_separate {h : Heap} {a : Facts} {u : View} {defs ns}
    (b : Backed h ns) (f : Forest defs u a ns) :
    ∃ used, Roots defs u a.roots used ∧ Linear u.entry used ∧
      ∀ x ∈ used, Resides h x := by
  obtain ⟨xs,d,sub,nd⟩ := f
  exact ⟨xs,d,nd,fun x m => b.valid x (sub m)⟩

theorem bank_unique {ns : Bank} (nd : (ns.map Cell.ptr).Nodup)
    {x y : Cell} (m : x ∈ ns) (n : y ∈ ns) (eq : x.ptr = y.ptr) : x = y := by
  induction ns with
  | nil => contradiction
  | cons z zs ih =>
    obtain ⟨ne,tail⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp m with rfl | a <;> rcases List.mem_cons.mp n with rfl | b
    · rfl
    · exact False.elim (ne (eq.symm ▸ List.mem_map_of_mem b))
    · exact False.elim (ne (eq ▸ List.mem_map_of_mem a))
    · exact ih tail a b

end Surface.Wasm.Memory.Path
