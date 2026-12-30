import Yuta.Kernel.OneContext.Consumption
import Ownership

/-! A budgeted derivation partitions the private rights of a heap with a
given owner assignment. The assignment is a proof premise. No permission
to free a shared address follows from charging a linear name. -/
namespace OneContext.CheckedRights
open UK2 UK3 Param
open YutaUsage (Mode Q rank)
variable {D : Fams} {S : Scope} {t a : Expr} {u : Uses} {i : Nat}
local notation "lin" => Mode.pass YutaUsage.PassMode.linear
local notation "loan" => Mode.pass YutaUsage.PassMode.reuse

def used (u : Uses) (i : Nat) := (u i).get 1 ≠ 0

theorem schedule {xs ys : List Uses} (p : xs.Perm ys) (rest : Uses) :
    xs.foldr plus rest = ys.foldr plus rest := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [List.foldr_cons,ih]
  | swap x y xs => simp only [List.foldr_cons,← plusAssoc]; rw [plusComm y x]
  | trans _ _ h k => exact h.trans k

-- Residual state of a prefix, before closing the entire frame.
-- A linear name can be drawn once, reuse remains available.
def left (S : Scope) (x : Uses) (i : Nat) : Option Mode :=
  match S.names[i]? with
  | some (.pass .linear) => if (x i).get 1 == 0 then some lin else none
  | m => m

theorem keepLoan (x : Uses) (h : S.names[i]? = some loan) :
    left S x i = some loan := by simp [left,h]

theorem parts {x y : Uses} (cap : Budget S.frame (plus x y))
    (h : S.names[i]? = some lin) :
    ((x i).get 1 = .once ∧ (y i).get 1 = .none ∧ left S x i = none) ∨
    ((x i).get 1 = .none ∧ (y i).get 1 = .once ∧ left S x i = some lin) := by
  have p := cap i ⟨lin,.univ 0⟩ (by simp [Scope.frame,h])
  have step : (plus x y i).get 1 = .once := by rw [p.exact rfl]; rfl
  rcases routeOnce step with ⟨a,b⟩|⟨a,b⟩
  · left; refine ⟨a,b,?_⟩
    change (x i).get 1 = .once at a
    simp [left,h,a]
  · right; refine ⟨a,b,?_⟩
    change (x i).get 1 = .none at a
    simp [left,h,a]; decide

theorem residual {x y : Uses} (cap : Budget S.frame (plus x y))
    (h : S.names[i]? = some lin) :
    left S x i = some lin ↔ used y i := by
  rcases parts cap h with ⟨_,b,r⟩|⟨_,b,r⟩ <;> rw [r,used,b] <;> decide

theorem liveOf {u : Uses} {m : Mode} (cap : Budget S.frame u)
    (atM : S.names[i]? = some m) (read : used u i) : m.live = true := by
  have k := (cap i ⟨m,.univ 0⟩ (by simp [Scope.frame,atM]) 1).2
  change rank ((u i).get 1) ≤ rank (m.weight.get 1) at k
  unfold used at read
  generalize (u i).get 1 = q at *
  cases m with
  | pass p => cases p <;> cases q <;> revert read k <;> decide
  | _ => cases q <;> revert read k <;> decide

theorem overlap {x y : Uses} {m : Mode} (cap : Budget S.frame (plus x y))
    (atM : S.names[i]? = some m) (l : used x i) (r : used y i) :
    m = loan := by
  have use : used (plus x y) i := by
    change (x i).get 1 + (y i).get 1 ≠ 0
    unfold used at l r
    revert l r
    cases (x i).get 1 <;> cases (y i).get 1 <;> decide
  have modes : m = lin ∨ m = loan := by
    have e := liveOf cap atM use
    cases m with
    | pass p => cases p <;> first | contradiction | simp
    | _ => contradiction
  rcases modes with rfl|ok
  · rcases parts cap atM with ⟨_,h,_⟩|⟨h,_,_⟩
    · exact (r h).elim
    · exact (l h).elim
  · exact ok

namespace Ledger
open Research.Ownership
-- The owner assignment is an input invariant. Never infer it from a grade.
def piece (L : Rights) (owner : Addr → Option Nat) (x : Uses) : Rights :=
  fun p => match owner p with
    | none => none
    | some j => if (x j).get 1 == 0 then none else L p

def privatePart (L : Rights) (owner : Addr → Option Nat) : Rights :=
  fun p => if (owner p).isSome then L p else none

def common (L : Rights) (owner : Addr → Option Nat) : Rights :=
  fun p => if (owner p).isSome then none else L p

theorem split {x y : Uses} (cap : Budget S.frame (plus x y))
    (h : Heap) (owner : Addr → Option Nat)
    (valid : ∀ p j, owner p = some j → S.names[j]? = some lin) :
    Research.Ownership.Join (piece (active h) owner x) (piece (active h) owner y)
      (privatePart (active h) owner) ∧
    Valid h (privatePart (active h) owner) (common (active h) owner) := by
  constructor
  · intro p
    cases e : owner p with
    | none => simp [piece,privatePart,e]
    | some j =>
      rcases parts cap (valid p j e) with ⟨a,b,_⟩|⟨a,b,_⟩ <;>
        simp [piece,privatePart,e,a,b,show (0 : Q) = .none from rfl]
  · intro p
    cases e : owner p <;> simp [privatePart,common,e]

/-- No guessed split, address order, dynamic flag or fabricated private
ownership. Shared rights stay with the caller. -/
theorem checkedSplit (r : TermOK D S t a u) (h : Heap) (owner : Addr → Option Nat)
    (valid : ∀ p j, owner p = some j → S.names[j]? = some lin) :
    let x := (S.consume t).elim UK3.zero delta
    let y := (S.remaining t u)
    Research.Ownership.Join (piece (active h) owner x) (piece (active h) owner y)
      (privatePart (active h) owner) ∧
    Research.Ownership.Join (piece (active h) owner y) (piece (active h) owner x)
      (privatePart (active h) owner) ∧
    Valid h (privatePart (active h) owner) (common (active h) owner) ∧
    (∀ j, S.names[j]? = some lin → (left S x j = some lin ↔ used y j)) ∧
    (∀ j, S.names[j]? = some loan → left S x j = some loan) := by
  have cap : Budget S.frame u := r.budget
  rw [r.partition] at cap
  obtain ⟨j,v⟩ := split cap h owner valid
  exact ⟨j,j.comm,v,fun _ e => residual cap e,fun _ e => keepLoan _ e⟩
/-- Project private rights by comparing just the owner and operand.
The none/none case must not transfer a shared ticket. -/
def select (op : Option Nat) (owner : Addr → Option Nat) (L : Rights) (p : Addr) :=
  match owner p with
  | none => (none,none)
  | some j => if op = some j then (L p,none) else (none,L p)

theorem select_eq (r : TermOK D S t a u) (owner : Addr → Option Nat)
    (valid : ∀ p j, owner p = some j → S.names[j]? = some lin)
    (L : Rights) (p : Addr) :
    select (S.consume t) owner L p =
      (piece L owner ((S.consume t).elim UK3.zero delta) p,piece L owner (S.remaining t u) p) := by
  cases e : owner p with
  | none => simp [select,piece,e]
  | some j =>
    have h : u j = 1 :=
      (r.budget j ⟨lin,.univ 0⟩ (by simp [Scope.frame,valid p j e])).exact rfl
    have z : (0 : Count).get 1 = 0 := rfl
    have one : (1 : Count).get 1 ≠ 0 := by decide
    cases o : (S.consume t) with
    | none => simp [select,piece,e,Scope.remaining,o,UK3.zero,h,z,one]
    | some i =>
      by_cases eq : i = j
      · subst i; simp [select,piece,e,Scope.remaining,o,delta,z,one]
      · simp [select,piece,e,Scope.remaining,o,delta,eq,h,z,one]
end Ledger
end OneContext.CheckedRights
