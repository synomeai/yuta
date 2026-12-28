import Yuta.Kernel.Parameters.Idle

/-! Count the tree traversal, excluding the callback and the shared table.
The list spine contributes one visit per constructor, including nil. -/
namespace UK2.Reuse
open Param.IdleTest (size listSize)

structure Count (α : Type) where
  edit : Option α
  visits : Nat
  made : Nat

variable {α : Type} (f : Nat → Nat → Expr)

def node (v : Option α) (visits made : Nat) : Count α :=
  ⟨v,visits,made + if v.isNone then 0 else 1⟩

mutual
def counted (d : Nat) : Expr → Count Expr
  | .univ _ | .global _ => ⟨none,1,0⟩
  | .var i => ⟨index f d i,1,0⟩
  | .pi k b a t =>
    let x := counted d a
    let y := counted (d+1) t
    node (two (Expr.pi k b) a t x.edit y.edit) (1+x.visits+y.visits) (x.made+y.made)
  | .lam k b a t =>
    let x := counted d a
    let y := counted (d+1) t
    node (two (Expr.lam k b) a t x.edit y.edit) (1+x.visits+y.visits) (x.made+y.made)
  | .sigma b c a t =>
    let x := counted d a
    let y := counted (d+1) t
    node (two (Expr.sigma b c) a t x.edit y.edit) (1+x.visits+y.visits) (x.made+y.made)
  | .app a t =>
    let x := counted d a
    let y := counted d t
    node (two Expr.app a t x.edit y.edit) (1+x.visits+y.visits) (x.made+y.made)
  | .pack a b c =>
    let x := counted d a
    let y := counted d b
    let z := counted d c
    node (three Expr.pack a b c x.edit y.edit z.edit)
      (1+x.visits+y.visits+z.visits) (x.made+y.made+z.made)
  | .split a b c =>
    let x := counted d a
    let y := counted (d+1) b
    let z := counted (d+2) c
    node (three Expr.split a b c x.edit y.edit z.edit)
      (1+x.visits+y.visits+z.visits) (x.made+y.made+z.made)
  | .fam k xs =>
    let r := countedList d xs
    node (one (Expr.fam k) xs r.edit) (1+r.visits) r.made
  | .intro k j xs =>
    let r := countedList d xs
    node (one (Expr.intro k j) xs r.edit) (1+r.visits) r.made
  | .elim k p a bs c =>
    let x := counted d a
    let y := countedList d bs
    let z := counted d c
    node (three (Expr.elim k p) a bs c x.edit y.edit z.edit)
      (1+x.visits+y.visits+z.visits) (x.made+y.made+z.made)
def countedList (d : Nat) : List Expr → Count (List Expr)
  | [] => ⟨none,1,0⟩
  | a::as =>
    let x := counted d a
    let y := countedList d as
    node (two List.cons a as x.edit y.edit) (1+x.visits+y.visits) (x.made+y.made)
end

/-- Mark just the variables with a different image and count their
internal ancestors, once per occurrence even when several children change. -/
structure Marks where
  clean : Bool
  ancestors : Nat

def mark (clean : Bool) (n : Nat) : Marks := ⟨clean,n + if clean then 0 else 1⟩
def unary (x : Marks) := mark x.clean x.ancestors
def binary (x y : Marks) := mark (x.clean && y.clean) (x.ancestors+y.ancestors)
def ternary (x y z : Marks) :=
  mark (x.clean && y.clean && z.clean) (x.ancestors+y.ancestors+z.ancestors)

mutual
def marks (d : Nat) : Expr → Marks
  | .global _ | .univ _ => ⟨true,0⟩
  | .var i => ⟨i < d || f d (i-d) == .var i,0⟩
  | .pi _ _ a t | .lam _ _ a t | .sigma _ _ a t => binary (marks d a) (marks (d+1) t)
  | .app a t => binary (marks d a) (marks d t)
  | .pack a b c => ternary (marks d a) (marks d b) (marks d c)
  | .split a b c => ternary (marks d a) (marks (d+1) b) (marks (d+2) c)
  | .fam _ xs | .intro _ _ xs => unary (listMarks d xs)
  | .elim _ _ m bs x => ternary (marks d m) (listMarks d bs) (marks d x)
def listMarks (d : Nat) : List Expr → Marks
  | [] => ⟨true,0⟩
  | x::xs => binary (marks d x) (listMarks d xs)
end

private theorem one_none {β} (g : α → β) x a :
    (one g x a).isNone = a.isNone := by cases a <;> rfl

private theorem two_none {β γ} (g : α → β → γ) x y a b :
    (two g x y a b).isNone = (a.isNone && b.isNone) := by cases a <;> cases b <;> rfl

private theorem three_none {β γ δ} (g : α → β → γ → δ) x y z a b c :
    (three g x y z a b c).isNone = (a.isNone && b.isNone && c.isNone) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem index_none (d i) :
    (index f d i).isNone = (i < d || f d (i-d) == .var i) := by
  unfold index
  split
  · rename_i h; simp [h]
  rename_i h
  simp only [h,decide_false,Bool.false_or]
  cases f d (i-d) <;> try rfl
  rename_i j
  by_cases e : i = j
  · subst j; simp
  · simp [e,Ne.symm e]

theorem counted_eq (d t) :
    counted f d t = ⟨visit f d t,size t,(marks f d t).ancestors⟩ ∧
    (visit f d t).isNone = (marks f d t).clean := by
  induction t using Expr.rec (motive_2 := fun xs => ∀ d,
      countedList f d xs = ⟨visitList f d xs,listSize xs,(listMarks f d xs).ancestors⟩ ∧
      (visitList f d xs).isNone = (listMarks f d xs).clean) generalizing d <;>
    simp only [counted,countedList,visit,visitList,size,listSize,marks,listMarks,
      node,unary,binary,ternary,mark,one_none,two_none,three_none,index_none, *] <;>
    simp

theorem unchanged (d t) (h : mapVars f d t = t) : marks f d t = ⟨true,0⟩ := by
  induction t using Expr.rec (motive_2 := fun xs => ∀ d,
      xs.map (mapVars f d) = xs → listMarks f d xs = ⟨true,0⟩) generalizing d with
  | var i =>
    rw [mapVars] at h
    split at h <;> simp_all [marks]
  | _ => simp_all [mapVars,marks,listMarks,unary,binary,ternary,mark]

theorem tree_cost (d t) (small : Shared.large t = false) :
    (counted f d t).edit.getD t = Shared.varsFast f d t ∧
    (counted f d t).visits = size t ∧
    (counted f d t).made = (marks f d t).ancestors := by
  rw [(counted_eq f d t).1,Shared.varsFast,small]
  exact ⟨rfl,rfl,rfl⟩

theorem no_rebuild (d t) (h : mapVars f d t = t) :
    visit f d t = none ∧ (counted f d t).made = 0 := by
  obtain ⟨e,s⟩ := counted_eq f d t
  rw [unchanged f d t h] at e s
  exact ⟨Option.isNone_iff_eq_none.mp s,by rw [e]⟩

end UK2.Reuse
