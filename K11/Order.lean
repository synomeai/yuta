import K11.Environment
namespace Yuta.K11.Order

-- The file order witnesses a strict rank for eager imports.
inductive Kind | signature | proof | init | call deriving DecidableEq
structure Edge where
  src : Nat
  dst : Nat
  kind : Kind

def admissible (n : Nat) (e : Edge) : Bool :=
  e.src < n && e.dst < n && (e.kind == .call || e.dst < e.src)

inductive Requires (es : List Edge) : Nat → Nat → Prop
  | edge (e : Edge) (member : e ∈ es) (strict : e.kind ≠ .call) : Requires es e.src e.dst
  | trans : Requires es a b → Requires es b c → Requires es a c

theorem earlier {n : Nat} {es : List Edge} (ok : es.all (admissible n) = true)
    {i j} (p : Requires es i j) : j < i := by
  induction p with
  | edge e h s =>
    have a := List.all_eq_true.mp ok e h
    simp [admissible,s] at a
    exact a.2
  | trans _ _ x y => exact Nat.lt_trans y x

theorem acyclic {n : Nat} {es : List Edge} (ok : es.all (admissible n) = true) (i : Nat) :
    ¬ Requires es i i := fun h => Nat.lt_irrefl i (earlier ok h)

end Yuta.K11.Order
