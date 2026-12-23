import research.B52.Schema

/- Exact occurrence counts before saturation, for a fixed traversal of
   finite trees and a fixed local nonnegative charge per constructor. -/
namespace B52
open YutaRun Direct InductiveReview
variable {d : Decl} {A : Type}

def calls : List Op → Nat
  | [] => 0
  | .down::os => calls os + 1
  | _::os => calls os

-- Keep positions: equal children at different positions must both be billed.
def bill : (os : List Op) → ((i : Fin os.length) → os.get i = .down → Nat) → Nat
  | [],_ => 0
  | o::os,f => (if h : o = .down then f 0 h else 0) +
      bill os (fun i e => f i.succ e)

theorem constantBill (os : List Op) (n : Nat) :
    bill os (fun _ _ => n) = calls os * n := by
  induction os with
  | nil => simp [bill,calls]
  | cons o os h => cases o <;> simp [bill,calls,Nat.add_mul,Nat.add_comm] <;> exact h

def childIndex (p : Policy d) (j : Tag d) (i : Fin (plan p j).length)
    (e : (plan p j).get i = .down) : Kid d j := by
  have aux (os : List Op) (i : Fin os.length) (he : os.get i = .down) :
      {k : Fin (os.map Op.field).length // (os.map Op.field).get k = .child} :=
    ⟨⟨i.val,by simp⟩, by simp [List.get_eq_getElem] at he ⊢; rw [he]; rfl⟩
  unfold Kid At Pos
  rw [← original p j]
  exact aux _ i e

abbrev Cost (d : Decl) := Tag d → Nat

def cost (p : Policy d) (c : Cost d) : Tree d A → Nat :=
  fold fun j _ next => c j + bill (plan p j) (fun i e => next (childIndex p j i e))

def Balanced (p : Policy d) (c : Cost d) (n : Nat) :=
  ∀ j, c j + calls (plan p j) * n = n

instance (p : Policy d) (c : Cost d) (n : Nat) : Decidable (Balanced p c n) := by
  unfold Balanced; infer_instance

theorem sufficient (p : Policy d) (c : Cost d) (n : Nat) (h : Balanced p c n)
    (t : Tree d A) : cost p c t = n := by
  induction t with
  | roll j a k ih =>
    change c j + bill _ (fun i e => cost p c (k (childIndex p j i e))) = n
    simp only [ih,constantBill,h j]

-- One inhabitant and one payload suffice to test necessity, no enumeration.
theorem exactCost (p : Policy d) (c : Cost d) (n : Nat) (seed : Tree d A) (a : A) :
    (∀ t : Tree d A, cost p c t = n) ↔ Balanced p c n := by
  refine ⟨fun h j => ?_,sufficient p c n⟩
  have u := h (.roll j (fun _ => a) (fun _ => seed))
  change c j + bill (plan p j) (fun _ _ => cost p c seed) = n at u
  rw [h seed,constantBill] at u
  exact u

-- Synthesize the unique place(s) to spend a single unthreaded obligation.
def required (p : Policy d) : Cost d := fun j => 1 - calls (plan p j)
theorem linear (p : Policy d) (c : Cost d) :
    Balanced p c 1 ↔ (∀ j, calls (plan p j) ≤ 1) ∧ c = required p := by
  constructor
  · intro h
    have q (j : Tag d) : c j + calls (plan p j) = 1 := by simpa using h j
    exact ⟨fun j => by have := q j; omega,
      funext fun j => by have := q j; unfold required; omega⟩
  · rintro ⟨le,rfl⟩ j
    have := le j
    simp only [required,Nat.mul_one]; omega

-- Tests which saturate only the independent per-tag upper bounds can
-- reject a safe program. Either leaf can spend the sole obligation.
def two : Decl := ⟨⟨false,[[],[]]⟩,rfl⟩
example : Balanced (uniform .fold : Policy two) (fun _ => 1) 1 := by decide
example : ¬ Balanced (uniform .fold : Policy two) (fun j => j.val) 1 := by decide
end B52

namespace B52
open YutaRun.Direct
variable {d : Decl}

-- Inverse problem: fixed local charges, choose a traversal. This is only
-- a resource witness, not evidence that it computes the desired function.
def pick : List Field → Nat → Bool
  | [],_ => false
  | .param::_,0 => false
  | .param::bs,i+1 => pick bs i
  | .child::_,0 => true
  | .child::_,_+1 => false

theorem noCalls (bs : List Field) :
    calls (schedule (fun _ => false) bs) = 0 := by
  induction bs with
  | nil => rfl
  | cons b bs ih => cases b <;> exact ih

theorem oneCall (bs : List Field) (h : Field.child ∈ bs) :
    calls (schedule (pick bs) bs) = 1 := by
  induction bs with
  | nil => contradiction
  | cons b bs ih =>
    cases b with
    | param => exact ih (by simpa using h)
    | child => exact congrArg Nat.succ (noCalls bs)

theorem noChildren (bs : List Field) (h : Field.child ∉ bs) (p : Nat → Bool) :
    calls (schedule p bs) = 0 := by
  induction bs generalizing p with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | param => exact ih (by simpa using h) (p ∘ Nat.succ)
    | child => simp at h

def synth (c : Cost d) : Policy d :=
  fun j => if c j = 0 then pick (row d j) else fun _ => false

theorem complete (c : Cost d) :
    (∃ p, Balanced p c 1) ↔ Balanced (synth c) c 1 := by
  refine ⟨?_,fun h => ⟨_,h⟩⟩
  rintro ⟨p,h⟩ j
  specialize h j
  simp only [Nat.mul_one,plan] at h ⊢
  unfold synth
  split
  · have child : Field.child ∈ row d j := by
      by_cases q : Field.child ∈ row d j
      · exact q
      · rw [noChildren _ q] at h; omega
    rw [oneCall _ child]; omega
  · rw [noCalls]; omega
end B52

namespace B52
open YutaRun.Direct Tests.Direct InductiveReview

-- Swapping the two children preserves this cost problem. It cannot
-- preserve a deterministic route that delegates the obligation once.
def leafCharge : Cost treeD := fun j => if j.val = 0 then 1 else 0
theorem breaksSymmetry (p : Policy treeD) (h : Balanced p leafCharge 1) :
    p fork 0 ≠ p fork 1 := by
  have u := h fork
  change 0 + calls [if p fork 0 then .down else .keep,
                    if p fork 1 then .down else .keep] * 1 = 1 at u
  cases a : p fork 0 <;> cases b : p fork 1 <;> simp [a,b,calls] at u ⊢

-- A field with no inhabitants removes a constructor from the reachable
-- inputs. In that case a failed all-tags test is not a refutation.
def opt : Decl := ⟨⟨true,[[],[.param]]⟩,rfl⟩
def absentOnly : Cost opt := fun j => if j.val = 0 then 1 else 0
example : ¬ Balanced (uniform .inspect) absentOnly 1 := by decide
example (t : Tree opt Empty) : cost (uniform .inspect) absentOnly t = 1 := by
  cases t with
  | roll j a k =>
    match j with
    | ⟨0,_⟩ => rfl
    | ⟨1,_⟩ => exact nomatch a ⟨⟨0,by exact Nat.zero_lt_succ 0⟩,rfl⟩
end B52
