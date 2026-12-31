import research.StructuralOrigin.Balance

/-! Extract exposed positions before asking anything about use.
none is a rigid position, some i refers to the i-th slot of the context. -/
namespace Yuta.Structural
open YutaUsage Yuta.Term Yuta.Metatheory Yuta.Typing

abbrev Atom := Option Nat
abbrev Mask := Nat → Bool

def leave (b : Grant) : Atom → List Atom
  | none => [none]
  | some 0 => if b == .copied then [] else [none]
  | some (i+1) => [some i]

def edges (d : Sig) : Expr → List Atom
  | .var i => [some i]
  | .univ _ | .pi .many .. => []
  | .app f _ => edges d f
  | .lam _ _ _ t => (edges d t).flatMap (leave .index)
  | .sigma b c a t =>
    (if Carries b then edges d a else []) ++
    (if Carries c then (edges d t).flatMap (leave b) else [])
  | .fam k xs =>
    match (d.find k).bind Decl.share with
    | none => [none]
    | some positions => positions.flatMap fun i =>
        if h : i < xs.length then edges d xs[i] else [none]
  | _ => [none]
termination_by t => sizeOf t
decreasing_by
  all_goals first | decreasing_tactic | (have := List.sizeOf_lt_of_mem (List.getElem_mem h); simp_wf; omega)

def released (m : Mask) : Atom → Bool
  | none => false
  | some i => m i

def Clear (m : Mask) (l : List Atom) := ∀ a ∈ l, released m a = true

theorem appendClear (m : Mask) (x y) : Clear m (x ++ y) ↔ Clear m x ∧ Clear m y := by
  simp [Clear]; grind

theorem flatClear {X : Type} (m : Mask) (l : List X) (f : X → List Atom) :
    Clear m (l.flatMap f) ↔ ∀ a ∈ l, Clear m (f a) := by
  simp only [Clear,List.mem_flatMap]; grind

/-- Preserve the original public type annotations. -/
def mask (g : Ctx) (i : Nat) : Bool := match g[i]? with
  | some b => b.mode == .copied
  | none => false

/-- Multiplicity of *logical* requests at every exposed slot. -/
def Accounts (m : Mask) (l : List Atom) (n : Nat) :=
  ∀ a ∈ l, balance (!(released m a)) 1 n

def Supports (d : Sig) (m : Mask) (t : Expr) (n : Nat) :=
  ∃ u, Star t u ∧ Accounts m (edges d u) n

theorem accounts (m l n) : Accounts m l n ↔ n = 1 ∨ Clear m l := by
  by_cases h : n = 1
  · simp [Accounts,balance,h]
  · simp [Accounts,Clear,balance,h]

theorem supports (d m t n) :
    Supports d m t n ↔ n = 1 ∨ ∃ u, Star t u ∧ Clear m (edges d u) := by
  constructor
  · rintro ⟨u,r,h⟩
    exact ((accounts _ _ _).mp h).imp_right (fun c => ⟨_,r,c⟩)
  · rintro (rfl|⟨u,r,c⟩)
    · exact ⟨_,.refl,(accounts _ _ _).mpr (.inl rfl)⟩
    · exact ⟨_,r,(accounts _ _ _).mpr (.inr c)⟩

def Diagonal (d m t) := Supports d m t 2

theorem structural (d m t) :
    (Supports d m t 0 ↔ Diagonal d m t) ∧ (Diagonal d m t ↔ ∀ n, Supports d m t n) := by
  simp only [Diagonal,supports]
  constructor
  · simp
  · refine ⟨?_,fun h => h 2⟩
    intro h n
    exact .inr (h.resolve_left (by decide))

/-- A caller of a non-consuming slot never acquires the resource.
An actual hand-off generates one request per path, including hidden ones. -/
def Hand (d : Sig) (m : Mask) (b : Binder) :=
  Preserves (Supports d m b.ty) (Accept b.mode)
    (fun w => if Carries b.mode then w.length else 1)

def Provide (d : Sig) (m : Mask) (b : Grant) (x : Expr) :=
  b = .copied → Diagonal d m x

def Supply (d : Sig) (m : Mask) (need : List Nat) (xs : List Expr) :=
  ∀ i ∈ need, ∀ x, xs[i]? = some x → Diagonal d m x

end Yuta.Structural
