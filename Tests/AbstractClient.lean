import research.AbstractClient

namespace Yuta.K2.Tests.AbstractClient
open Conv Conv.AbstractClient Mixed

def lists : SetOps (List Nat) where
  add := List.cons
  ask q xs := xs.any (fun k => q == k)
  law _ _ _ := rfl

-- An unordered tree, deliberately without a balancing invariant.
inductive Tree where
  | empty
  | leaf (key : Nat)
  | fork (left right : Tree)

def member (q : Nat) : Tree → Bool
  | .empty => false
  | .leaf k => q == k
  | .fork l r => member q l || member q r

def trees : SetOps Tree where
  add k t := .fork (.leaf k) t
  ask := member
  law _ _ _ := rfl

def convert : List Nat → Tree
  | [] => .empty
  | k :: xs => trees.add k (convert xs)

def upgrade : Migration lists trees where
  move := convert
  preserves xs := by
    induction xs with
    | nil => exact fun _ => rfl
    | cons k xs ih => exact ih.add k

theorem migrated (xs ks : List Nat) (k q : Nat) :
    run lists k q (ks.foldl (fun x i => lists.add i x) xs) =
    run trees k q (ks.foldl (fun x i => trees.add i x) (convert xs)) :=
  afterMove upgrade xs ks k q

-- This conversion has the right function type and loses data.
theorem forgetful : ¬ Related lists trees [7] .empty := by
  intro h
  have e := h 7
  contradiction

-- Same representation, two valid interpretations. Sharing raw bits
-- across the boundary silently changes a membership observation.
def complement : SetOps (Nat → Bool) where
  add k f := fun q => !(q == k || !(f q))
  ask q f := !(f q)
  law k q f := by simp

def direct : SetOps (Nat → Bool) where
  add k f := fun q => q == k || f q
  ask q f := f q
  law _ _ _ := rfl

theorem rawMix : run direct 1 2 (fun _ => false) ≠ run complement 1 2 (fun _ => false) := by
  rw [behavior,behavior]
  decide

def flip : Migration direct complement where
  move f := fun q => !(f q)
  preserves f q := by simp [direct,complement]

-- Old, New : Type. λ(op : New → New). λ(x : Old). op x
def cross : Term 2 := .lam .once .linear (.pi .once .linear (.var 0) (.var 1))
  (.lam .once .linear (.var 2) (.app (.var 1) (.var 0)))

theorem crossDenied {A : Term 2} : ¬ Typed types cross A := by
  intro h
  cases h with
  | lam _ _ _ outer =>
    cases outer with
    | lam _ _ _ inner =>
      cases inner with
      | app f p x eq =>
        cases f
        cases x
        obtain ⟨_,_,e,l,_⟩ := p.parts
        cases e
        rw [rigid l] at eq
        have bad : (3 : Fin 4) = 2 := (sameSlot _ _).mp eq
        contradiction

-- K2 admits merging two erased reusable slots. Well-typed renaming
-- preserves success, but need not preserve rejection.
def one := Ctx.bind .nil .ghostReuse (.univ 0)
def merge : Ren 2 1 := fun _ => 0

theorem legalMerge : Admissible types one merge := by
  refine ⟨⟨?_,?_⟩,(checkBounds_exact _).mp (by decide)⟩
  · intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => have : i = 0 := by omega
                subst i; rfl
  · intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => have : i = 0 := by omega
                subst i; rfl

#guard (Conv.check 8 types cross).isNone
#guard (Conv.compile 8 one (ren merge cross)).isSome
example : ¬ Scope (id : Fin 2 → Fin 2) merge := by
  intro h
  have bad : (0 : Fin 2) = 1 := (h.exactOrigins 0 1).mp rfl
  contradiction

-- With explicit conversion, retain distinct variables and consume x once.
-- λ(move : Old → New). λ(op : New → New). λ(x : Old). op (move x)
def bridged : Term 2 := .lam .once .linear (.pi .once .linear (.var 1) (.var 1))
  (.lam .once .linear (.pi .once .linear (.var 1) (.var 2))
    (.lam .once .linear (.var 3) (.app (.var 1) (.app (.var 2) (.var 0)))))
#guard (Conv.compile 8 types bridged).isSome

-- Either two distinct declarations or two aliases of one declaration.
def separate : Fin 2 → Fin 2 := id
def aliases : Fin 2 → Fin 2 := fun _ => 0
#guard checkScope types separate id
#guard checkScope types separate (fun i => if i = 0 then 1 else 0)
#guard !(checkScope one separate merge)
#guard checkScope one aliases merge
#guard !(checkScope types aliases id)
#guard !(checkScope api separate (fun i => if i = 0 then 0 else 1))
#guard checkScope api separate (fun i => if i = 0 then 2 else 3)

def swapSlots (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0
#guard checkScope types separate swapSlots
#guard checkImports types some separate id
#guard !(checkImports types some separate swapSlots)
#guard checkImports types (some ∘ swapSlots) separate swapSlots
#guard checkImports one (fun _ => some 0) aliases merge
#guard !(checkImports one (fun _ => none) aliases merge)

end Yuta.K2.Tests.AbstractClient
