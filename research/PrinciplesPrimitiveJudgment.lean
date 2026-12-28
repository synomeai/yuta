import research.PrinciplesPrimitiveBasic

namespace Yuta.Primitive
open UK2 UK3
abbrev Judgment := Ctx → Expr → Expr → Prop

def Arrows (J : Judgment) (s : UK3.Sub) (g h : Ctx) :=
  ∀ (i : Nat) (b : Binder), g[i]? = some b → J h (s i) (run s (lift (i+1) b.ty))

def Variables (J : Judgment) := ∀ {g : Ctx} {i : Nat} {b : Binder}, g[i]? = some b →
    J g (.var i) (lift (i+1) b.ty)

structure Laws (J : Judgment) : Prop where
  variableRule : Variables J
  universes : ∀ g l, J g (.univ l) (.univ (l+1))
  conversion : ∀ {g x a b}, J g x a → Join a b → J g x b
  unique : ∀ {g x a b}, J g x a → J g x b → Join a b
  transport : ∀ {g h x a s}, J g x a → Arrows J s g h → J h (run s x) (run s a)
  preservation : ∀ {g x a y}, J g x a → Star x y → J g y a

theorem laws {d : Param.Sig} (ok : Param.Tidy d) : Laws (Param.Types d) :=
  ⟨fun e => .var e,fun _ _ => .univ,fun j e => .conv j e,
    Param.typeUnique,fun j m => Param.substitution ok j m,Param.multiType ok⟩

/-- On the very same table, two policies disagree only about whether its
global constant is accessible. Neither policy changes the syntax or Red. -/
def table : Param.Sig := {holes := [⟨"a",.index (.univ 0),none⟩]}
def visible (yes : Bool) (d : Param.Sig) : Judgment :=
  Param.Types (if yes then d else {d with holes := []})

theorem choices :
    Laws (visible true table) ∧ Laws (visible false table) ∧
    visible true table [] (.global "a") (.univ 0) ∧
    ¬ visible false table [] (.global "a") (.univ 0) := by
  have ok : Param.Tidy table := by
    constructor
    · intro k c p
      simp [table,Param.Sig.hole?] at p
      obtain ⟨_,rfl⟩ := p
      simp [fixedAt,Binder.index,mapVars]
    · intro k f p; cases p
  have no : Param.Tidy {} := by constructor <;> intro _ _ p <;> cases p
  refine ⟨laws ok,laws no,Param.Types.global (c := ⟨"a",.index (.univ 0),none⟩) rfl,?_⟩
  intro j
  obtain ⟨_,o,_⟩ := Param.Types.origin (d := {}) j
  rw [Param.Origin] at o
  obtain ⟨_,e,_⟩ := o
  cases e

/-- An abstract reconstruction independent of the specific typing rules. -/
theorem recover {J : Judgment} (p : Variables J) (g : Ctx) (x A : Expr) :
    Arrows J (plug [x]) (.index A :: g) g ↔ J g x A := by
  have val : plug [x] 0 = x := rfl
  have rest (i : Nat) : plug [x] (i+1) = .var i := by simp [plug]
  constructor
  · intro m
    have j := m 0 (.index A) rfl
    rw [val,runPlug,Param.dropOne] at j
    exact j
  · intro j i b e
    rw [runPlug]
    cases i with
    | zero =>
      cases e
      rw [val,Param.dropOne]
      exact j
    | succ i =>
      rw [rest,← lift_add,Param.dropOne]
      exact p (by simpa using e)

theorem section_iff {d : Param.Sig} {g : Ctx} {x A : Expr} :
    Param.Maps d (plug [x]) (.index A :: g) g ↔ Param.Types d g x A :=
  recover (J := Param.Types d) (fun e => .var e) g x A

theorem faithful {J K : Judgment} (j : Laws J) (k : Laws K) :
    Arrows J = Arrows K ↔ J = K := by
  refine ⟨?_,fun e => congrArg Arrows e⟩
  intro eq
  funext g x a
  exact propext (by rw [← recover j.variableRule,eq,recover k.variableRule])
end Yuta.Primitive
