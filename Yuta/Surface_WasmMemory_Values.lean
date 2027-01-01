import Yuta.Surface_WasmMemory_Separation
namespace Surface.Wasm.Memory.Path.LinearIR
open Pool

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

def layout (defs : Shapes) : Layout := ⟨defs,fun _ _ _ => none⟩

-- Only the owned footprint travels with a value. Shared references are
-- tracked by Stock and Locals, independently of the transferred cells.
structure Datum (D : Layout) (start : Nat) (ns : Bank) (k : Kind) (v : Value) (xs : Bank) : Prop where
  present : xs ⊆ ns
  shape : match k with
    | .num => xs = []
    | .tree key => Tree D.defs start (.cell key) v.1 xs
  current : ∀ x tail, xs = x::tail → x.gen = v.2
  bound : v.1 < modulus

theorem Datum.num {D start ns v} (lt : v.1 < modulus) : Datum D start ns .num v [] :=
  ⟨by simp,rfl,by simp,lt⟩

inductive Tuple (D : Layout) (start : Nat) (ns : Bank) :
    List Kind → List Value → Bank → Prop where
  | nil : Tuple D start ns [] [] []
  | cons {k v xs ks vs ys} (head : Datum D start ns k v xs)
      (tail : Tuple D start ns ks vs ys) :
      Tuple D start ns (k::ks) (v::vs) (xs ++ ys)

structure Stock (D : Layout) (u : View) (ns ss : Bank) (rs : List (Nat × Root))
    (xs : Bank) : Prop where
  shared : ss ⊆ ns
  publicCells : ∀ x ∈ ss, x.privateCell = false
  present : xs ⊆ ns
  rest : ∃ ys, Roots D.defs u rs ys ∧ ys ⊆ ns ∧ Linear u.entry (xs ++ ys)

end Surface.Wasm.Memory.Path.LinearIR
