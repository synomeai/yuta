import research.Universality.Universal

namespace Universality.Vectors
open Binding.Derived CompositionOrigin.Telescope Counter

abbrev G := Sigma (fun _ : Unit => Bool)
def ctx : Tel G := .snoc .nil (fun _ => Bool)
def capture : Col Nat ctx := ⟨(),fun d => d % 2 == 0⟩
abbrev V (n : Nat) (_ : G) := Vector Bool n

def emit {X : Type} (refund : Bool) (x : X) : Op plus X where
  run h := if h = 0 then none else some (x,if refund then h else h-1)
  localize := by
    intro h y k f w e z
    change w = h + f at z
    subst w
    split at e
    · contradiction
    · cases e
      refine ⟨_,ite_eq_right (by omega),?_⟩
      unfold plus
      split <;> omega

def loop (refund : Bool) : Loop nat plus V where
  start := .ret (fun _ => #v[])
  step _ := .ask fun z => emit refund (z.2.push z.1.2)

def word (b : Bool) : (n : Nat) → Vector Bool n
  | 0 => #v[]
  | n+1 => (word b n).push b

def need (r : Bool) (n : Nat) := if r then min 1 n else n
def left (r : Bool) (n h : Nat) := if r then h else h-n

def formula (r : Bool) (n : Nat) : Loop.Policy Nat V n :=
  fun g Q h => need r n ≤ h ∧ Q (word g.2 n) (left r n h)

/-- Check a closed form against just the two equations. Uniqueness
then proves it at every length, including length zero. -/
theorem closed (r : Bool) : formula r = ((loop r).rights standard).val := by
  apply ((loop r).rights standard).unique
  constructor
  · funext g Q h
    change (need r 0 ≤ h ∧ Q (word g.2 0) (left r 0 h)) =
      (∃ x k, some (#v[],h) = some (x,k) ∧ Q x k)
    cases r <;> simp only [need,left,word,Bool.false_eq_true,ite_false,ite_true,Nat.sub_zero,Nat.min_zero,Nat.zero_le,true_and,Option.some.injEq,Prod.mk.injEq]
    all_goals
      apply propext
      constructor
      · exact fun b => ⟨_,_,⟨rfl,rfl⟩,b⟩
      · rintro ⟨_,_,⟨rfl,rfl⟩,b⟩; exact b
  · intro n
    funext g Q h
    apply propext
    change (need r (n+1) ≤ h ∧ Q ((word g.2 n).push g.2) (left r (n+1) h)) ↔
      (need r n ≤ h ∧ wp (emit r ((word g.2 n).push g.2)) Q (left r n h))
    cases r <;> simp only [wp,emit,need,left,Bool.false_eq_true,ite_false,ite_true]
    all_goals
      split
      · simp only [reduceCtorEq,false_and,exists_false,and_false,iff_false,not_and]
        intros
        omega
      · simp only [Option.some.injEq,Prod.mk.injEq]
        constructor
        · rintro ⟨a,b⟩
          refine ⟨by omega,_,_,⟨rfl,rfl⟩,?_⟩
          simpa only [Nat.sub_sub] using b
        · rintro ⟨a,_,_,⟨rfl,rfl⟩,b⟩
          refine ⟨by omega,?_⟩
          simpa only [Nat.sub_sub] using b

theorem exact (r : Bool) (n d h : Nat) (Q : Vector Bool n → Nat → Prop) :
    Safe (((loop r).pull (read ctx capture)).run standard n) d h Q ↔
      need r n ≤ h ∧ Q (word (d % 2 == 0) n) (left r n h) := by
  rw [Loop.fundamental,← closed]
  rfl

theorem succeeds (r : Bool) (n d h : Nat) :
    (eval (((loop r).pull (read ctx capture)).run standard n) d h).isSome = true ↔
    need r n ≤ h := by
  have e := exact r n d h (fun _ _ => True)
  constructor
  · intro a
    obtain ⟨⟨x,k⟩,b⟩ := Option.isSome_iff_exists.mp a
    exact (e.mp (((point ..).mpr b).imp fun _ ⟨l,u,_,v⟩ => ⟨l,u,trivial,v⟩)).1
  · intro a
    obtain ⟨x,k,b,_⟩ := e.mpr ⟨a,trivial⟩
    exact Option.isSome_iff_exists.mpr ⟨_,b⟩

def test (r : Bool) (n d h : Nat) :=
  (eval (((loop r).pull (read ctx capture)).run standard n) d h).map fun z =>
    (z.1.toList,z.2)
#guard test false 0 1 0 == some ([],0)
#guard test false 3 0 2 == none
#guard test false 3 0 3 == some ([true,true,true],0)
#guard test true 3 1 1 == some ([false,false,false],1)
#guard test true 1 1 0 == none
end Universality.Vectors
