import Yuta.Kernel_CoGeneration_Family
import Yuta.Kernel_CompositionOrigin_Comprehension

/-! Context extension as a two-level indexed tree. The first choice
selects g, so the second rule has exactly A g as its space of labels. -/
namespace CoGeneration.Extension
open CompositionOrigin.Comprehension
variable {G : Type} (A : G → Type)

def labels : Option G → Type
  | none => G
  | some g => A g

def arity : Option G → Type
  | none => Unit
  | some _ => Empty

def ext : Sig (Option G) where
  Rule := labels A
  Pos i _ := arity i
  next
    | none,g,_ => some g
    | some _,_,p => nomatch p

abbrev Ctx := Tree (ext A) none
def old : Ctx A → G
  | .node g _ => g
def entry {g : G} : Tree (ext A) (some g) → A g
  | .node x _ => x
def top : ∀ c : Ctx A, A (old A c)
  | .node _ k => entry A (k ())

def pair (g : G) (x : A g) : Ctx A :=
  .node g (fun _ => .node x (fun p => nomatch p))

theorem eta (c : Ctx A) : pair A (old A c) (top A c) = c := by
  cases c with
  | node g k =>
    have h (u : Tree (ext A) (some g)) (f : ∀ p, Tree (ext A) ((ext A).next (some g) (entry A u) p)) :
        Tree.node (S := ext A) (i := some g) (entry A u) f = u := by
      cases u with
      | node x l => exact congrArg (Tree.node x) (funext fun p => nomatch p)
    exact congrArg (Tree.node g) (funext fun p => by change Unit at p; cases p; exact h (k ()) _)

theorem represents : Represents (old A) (top A) := by
  apply (representation ..).mpr
  exact ⟨fun z => pair A z.1 z.2,fun _ => rfl,eta A⟩

variable {R : G → Type} (F : ∀ g, A g → R g → Prop)
def budget : Option G → Type
  | none => Unit
  | some g => R g

def allowed : Law (ext A) (budget (R := R))
  | none,_,_,_ => True
  | some g,x,r,_ => F g x r

theorem funded (g : G) (x : A g) (r : R g) :
    (∃ u : Joint (allowed A F) (some g) r, entry A (erase _ _ u) = x) ↔ F g x r := by
  constructor
  · rintro ⟨u,rfl⟩
    cases u with
    | node a _ => exact a.ok
  · intro e
    exact ⟨.node ⟨x,(fun p => nomatch p),e⟩ (fun p => nomatch p),rfl⟩

end CoGeneration.Extension
