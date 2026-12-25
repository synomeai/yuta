import YutaCore.Substitution
import K10.Zero.Syntax

/-! Only this test target imports both generations. Compare arbitrary open
terms, including the annotations and both binders of split. -/
namespace YutaCore.Compare
open YutaUsage
open Yuta.K10

def calls : Calls → Z.Calls
  | .once => .once
  | .many => .many

def mode : Mode → Z.Mode
  | .index => .index
  | .pass .linear => .pass .linear
  | .pass .erased => .pass .erased
  | .pass .reuse => .pass .reuse
  | .pass .ghostReuse => .pass .ghostReuse

def backCalls : Z.Calls → Calls
  | .once => .once
  | .many => .many

def backMode : Z.Mode → Mode
  | .index => .index
  | .pass .linear => .pass .linear
  | .pass .erased => .pass .erased
  | .pass .reuse => .pass .reuse
  | .pass .ghostReuse => .pass .ghostReuse

def toZero : {n : Nat} → Term n → Z.Term n
  | _, .var i => .var i
  | _, .univ i => .univ i
  | _, .pi k b a t => .pi (calls k) (mode b) (toZero a) (toZero t)
  | _, .lam k b a t => .lam (calls k) (mode b) (toZero a) (toZero t)
  | _, .app f x => .app (toZero f) (toZero x)
  | _, .sigma b c a t => .sigma (mode b) (mode c) (toZero a) (toZero t)
  | _, .pack s x y => .pack (toZero s) (toZero x) (toZero y)
  | _, .split p r t => .split (toZero p) (toZero r) (toZero t)

def fromZero : {n : Nat} → Z.Term n → Term n
  | _, .var i => .var i
  | _, .univ i => .univ i
  | _, .pi k b a t => .pi (backCalls k) (backMode b) (fromZero a) (fromZero t)
  | _, .lam k b a t => .lam (backCalls k) (backMode b) (fromZero a) (fromZero t)
  | _, .app f x => .app (fromZero f) (fromZero x)
  | _, .sigma b c a t => .sigma (backMode b) (backMode c) (fromZero a) (fromZero t)
  | _, .pack s x y => .pack (fromZero s) (fromZero x) (fromZero y)
  | _, .split p r t => .split (fromZero p) (fromZero r) (fromZero t)

variable {n m : Nat}

theorem roundTrip (t : Term n) : fromZero (toZero t) = t := by
  have c (k : Calls) : backCalls (calls k) = k := by cases k <;> rfl
  have b (u : Mode) : backMode (mode u) = u := by
    cases u with
    | index => rfl
    | pass a => cases a <;> rfl
  induction t <;> simp [fromZero, toZero, *]

theorem roundTripZero (t : Z.Term n) : toZero (fromZero t) = t := by
  have c (k : Z.Calls) : calls (backCalls k) = k := by cases k <;> rfl
  have b (u : Z.Mode) : mode (backMode u) = u := by
    cases u with
    | index => rfl
    | pass a => cases a <;> rfl
  induction t <;> simp [fromZero, toZero, *]

theorem renames (ρ : Ren n m) (t : Term n) :
    toZero (ren ρ t) = Z.ren ρ (toZero t) := by
  induction t generalizing m <;> simp only [ren, toZero, Z.ren, *] <;> rfl

theorem lifts (σ : Sub n m) :
    toZero ∘ under σ = Z.under (toZero ∘ σ) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => exact renames Fin.succ (σ j)

theorem substitutes (σ : Sub n m) (t : Term n) :
    toZero (sub σ t) = Z.sub (toZero ∘ σ) (toZero t) := by
  induction t generalizing m <;> simp [sub, toZero, Z.sub, lifts, *]

end YutaCore.Compare
