import Yuta.Surface.WasmMemory.Separation
namespace Surface.Wasm.Memory.Path.LinearIR
open Pool

-- A refinement of the one-field fragment. The annotation distinguishes
-- numeric and shared fields, both erased to none in Pool.
structure Layout where
  defs : Shapes
  shared : String → Nat → Nat → Option String

inductive Kind where
  | num
  | tree (key : String)
  | shared (key : String)
  | imm (key : String)
  | box (key : String) (j : Word) (child : Kind)
  | clo (j : Word) (child : Kind)
  deriving DecidableEq

def Kind.field : Kind → Option String
  | .tree key | .imm key | .box key .. => some key
  | _ => none

def Kind.root : Kind → Option Root
  | .clo _ k => some (.closure [k.field])
  | k => k.field.map Root.cell

def Kind.scalarType : Kind → Option String
  | .shared key => some key
  | _ => none

def Storable (k : Kind) := k.root = k.field.map Root.cell

-- This graph is not linear. The same child may occur on any number of edges.
-- The finite derivation includes every reachable shared box.
inductive Shared (D : Layout) (start : Nat) (ss : Bank) : String → Nat → Prop where
  | imm {key j} (small : j < start) (empty : Pool.immediate D.defs key j = true) :
      Shared D start ss key j
  | node {key rows x j row ws} (m : x ∈ ss) (shape : D.defs.lookup key = some rows)
      (tag : rows[j.val]? = some row) (ne : row ≠ []) (words : x.data = j :: ws)
      (size : ws.length = row.length)
      (edge : ∀ i k w name, row[i]? = some k → ws[i]? = some w →
        (k <|> D.shared key j.val i) = some name → Shared D start ss name w.val) :
      Shared D start ss key x.ptr

inductive ValueAt (D : Layout) (start : Nat) (ss : Bank) : Kind → Nat → Bank → Prop where
  | tree {key p xs} (h : Tree D.defs start (.cell key) p xs) : ValueAt D start ss (.tree key) p xs
  | num {n} : ValueAt D start ss .num n []
  | shared {key p} (graph : Shared D start ss key p) : ValueAt D start ss (.shared key) p []
  | imm {key j} (small : j < start) (empty : Pool.immediate D.defs key j = true) :
      ValueAt D start ss (.imm key) j []
  | box {key rows x j w k xs} (shape : D.defs.lookup key = some rows)
      (row : rows[j.val]? = some [k.field]) (decl : D.shared key j.val 0 = k.scalarType)
      (ok : Storable k) (words : x.data = [j,w]) (own : x.privateCell = true)
      (child : ValueAt D start ss k w.val xs) :
      ValueAt D start ss (.box key j k) x.ptr (x::xs)
  | clo {x j w k xs} (ok : Storable k) (words : x.data = [j,w]) (own : x.privateCell = true)
      (child : ValueAt D start ss k w.val xs) :
      ValueAt D start ss (.clo j k) x.ptr (x::xs)

variable {D : Layout} {start p : Nat} {ss xs : Bank} {k : Kind}

def Projects (defs : Shapes) (start : Nat) (k : Kind) (p : Nat) (xs : Bank) :=
  match k.root with
  | none => xs = []
  | some r => Tree defs start r p xs

theorem toChild {w : Word} (ok : Storable k) (t : Projects D.defs start k w.val xs) :
    Children D.defs start [k.field] [w] xs := by
  unfold Projects at t
  rw [ok] at t
  cases e : k.field <;> rw [e] at t
  · change xs = [] at t
    subst xs; exact .skip .nil
  · simpa using Children.child (ys := []) (w := w)
      (show Tree D.defs start (.cell _) w.val xs from t) .nil

theorem ValueAt.project (v : ValueAt D start ss k p xs) : Projects D.defs start k p xs := by
  induction v with
  | tree h => exact h
  | num | shared => rfl
  | imm l e => exact Tree.imm l e
  | box a b _ ok data own _ ih =>
    exact Tree.cell a b (by simp) data own (toChild ok ih)
  | clo ok data own _ ih => exact Tree.closure data own (toChild ok ih)

-- A word read from a field is reattached to the current generation.
def CurrentAt (ss xs : Bank) (p gen : Nat) :=
  (∀ x tail, xs = x::tail → x.gen = gen) ∧
  (∀ x ∈ ss, x.ptr = p → x.gen = gen)

def FreshName (rs : List (Nat × Root)) (d : Nat) := ∀ r k, (r,k) ∈ rs → r ≠ d

structure Stock (D : Layout) (u : View) (ns ss : Bank) (rs : List (Nat × Root))
    (xs : Bank) : Prop where
  shared : ss ⊆ ns
  publicCells : ∀ x ∈ ss, x.privateCell = false
  present : xs ⊆ ns
  rest : ∃ ys, Roots D.defs u rs ys ∧ ys ⊆ ns ∧ Linear u.entry (xs ++ ys)

def Local (D : Layout) (u : View) (ns : Bank) (rs : List (Nat × Root)) (r : Nat) (k : Kind) :=
  ∃ ss xs, Stock D u ns ss rs xs ∧ ValueAt D u.start ss k (u.val r) xs ∧
    CurrentAt ss xs (u.val r) (u.gen r) ∧ u.val r < modulus

def names (rs : List (Nat × Root)) (r : Nat) (k : Kind) :=
  match k.root with
  | none => rs
  | some root => (r,root)::rs

variable {u : View} {ns : Bank} {rs : List (Nat × Root)} {r : Nat} {a : Facts}

theorem Local.forest (l : Local D u ns rs r k) (eq : a.roots = names rs r k) :
    Forest D.defs u a ns := by
  obtain ⟨ss,xs,b,v,cur,_⟩ := l
  obtain ⟨ys,t,sub,lin⟩ := b.rest
  have tr := v.project
  unfold Projects at tr
  unfold names at eq
  cases e : k.root <;> rw [e] at tr eq
  · change xs = [] at tr
    subst xs
    exact ⟨ys,eq.symm ▸ t,sub,lin⟩
  · refine ⟨xs ++ ys,?_,List.append_subset.mpr ⟨b.present,sub⟩,lin⟩
    rw [eq]
    exact .cons tr cur.1 t

theorem Local.scalar (l : Local D u ns rs r (.shared key)) : ScalarBox u ns r := by
  obtain ⟨ss,xs,b,v,cur,_⟩ := l
  generalize e : u.val r = p at v
  cases v with
  | shared g =>
    cases g with
    | imm small => exact .inl (by rwa [e])
    | node m => exact .inr ⟨_,b.shared m,⟨e.symm,cur.2 _ m e.symm⟩,b.publicCells _ m⟩

end Surface.Wasm.Memory.Path.LinearIR
