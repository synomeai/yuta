import Yuta.Surface.WasmMemory.Separation
namespace Surface.Wasm.Memory.Path.LinearIR
open Pool

structure Layout where
  defs : Shapes
  shared : String → Nat → Nat → Option String

inductive Kind where
  | num
  | tree (key : String)
  deriving DecidableEq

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

theorem ValueAt.project {D : Layout} {start p : Nat} {ss xs : Bank} {k : Kind}
    (v : ValueAt D start ss k p xs) :
    match k with
    | .num => xs = []
    | .tree key => Tree D.defs start (.cell key) p xs := by
  cases v with
  | num => rfl
  | tree h => exact h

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


end Surface.Wasm.Memory.Path.LinearIR
