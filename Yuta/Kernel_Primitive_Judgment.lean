import Yuta.Kernel_Primitive_Basic

namespace Yuta.Primitive
open Yuta.Term Yuta.Metatheory
abbrev Judgment := Ctx → Expr → Expr → Prop

def Variables (J : Judgment) := ∀ {g : Ctx} {i : Nat} {b : Binder}, g[i]? = some b →
    J g (.var i) (lift (i+1) b.ty)

structure Laws (J : Judgment) : Prop where
  variableRule : Variables J
  universes : ∀ g l, J g (.univ l) (.univ (l+1))
  conversion : ∀ {g x a b}, J g x a → Join a b → J g x b
  unique : ∀ {g x a b}, J g x a → J g x b → Join a b
  transport : ∀ {g h x a s}, J g x a → ContextMap J s g h → J h (run s x) (run s a)
  preservation : ∀ {g x a y}, J g x a → Star x y → J g y a

theorem laws {d : Yuta.Typing.Sig} (ok : Yuta.Typing.Tidy d) : Laws (Yuta.Typing.Types d) :=
  ⟨fun e => .var e,fun _ _ => .univ,fun j e => .conv j e,
    Yuta.Typing.typeUnique,fun j m => Yuta.Typing.substitution ok j m,Yuta.Typing.multiType ok⟩

/-- On the very same table, two policies disagree only about whether its
global constant is accessible. Neither policy changes the syntax or Red. -/
def table : Yuta.Typing.Sig := {holes := [⟨"a",.index (.univ 0),none⟩]}
def visible (yes : Bool) (d : Yuta.Typing.Sig) : Judgment :=
  Yuta.Typing.Types (if yes then d else {d with holes := []})

theorem choices :
    Laws (visible true table) ∧ Laws (visible false table) ∧
    visible true table [] (.global "a") (.univ 0) ∧
    ¬ visible false table [] (.global "a") (.univ 0) := by
  have ok : Yuta.Typing.Tidy table := by
    constructor
    · intro k c p
      simp [table,Yuta.Typing.Sig.hole?] at p
      obtain ⟨_,rfl⟩ := p
      simp [fixedAt,Binder.index,mapVars]
    · intro k f p; cases p
  have no : Yuta.Typing.Tidy {} := by constructor <;> intro _ _ p <;> cases p
  refine ⟨laws ok,laws no,Yuta.Typing.Derivation.global (c := ⟨"a",.index (.univ 0),none⟩) rfl,?_⟩
  intro j
  obtain ⟨_,o,_join⟩ := Yuta.Typing.Types.origin (d := {}) j
  cases o; rename_i e
  cases e

theorem faithful {J K : Judgment} (j : Variables J) (k : Variables K) :
    ContextMap J = ContextMap K ↔ J = K := by
  refine ⟨?_,fun e => congrArg ContextMap e⟩
  intro eq
  funext g x a
  have left := ContextMap.single_iff (J := J) (g := g) (x := x) (b := Binder.index a) j
  rw [eq] at left
  exact propext (left.symm.trans (ContextMap.single_iff k))
end Yuta.Primitive
