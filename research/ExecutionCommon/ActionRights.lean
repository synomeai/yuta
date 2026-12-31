import ActionWalk
import Yuta.Ownership.Ownership

/-! Ownership here is per logical name. The ledger may assign many
tickets to one name, but each ticket has one owner. A shared owner is
retained by the caller. No assumption that names are machine addresses. -/
namespace Yuta.Admission.Actions
open Yuta.Term Yuta.Metatheory Yuta.Typing Surface.Machine
open YutaUsage (Grant Q Rig)
variable {D : Fams} {S : Scope} {t a : Expr} {i : Nat}
local notation "lin" => Grant.linear
local notation "loan" => Grant.reuse

def Action.batch : List Action → Action
  | [] => .none
  | x::xs => x.add (batch xs)

theorem Action.order {xs ys : List Action} (p : xs.Perm ys) :
    (batch xs).den = (batch ys).den := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [batch,denAdd,ih]
  | swap x y xs =>
    simp only [batch,denAdd,← plusAssoc]
    rw [plusComm y.den x.den]
  | trans _ _ h k => exact h.trans k

theorem Action.schedule {xs ys : List Action} (p : xs.Perm ys) (i : Nat) (n : Count) :
    (batch xs).run i n = (batch ys).run i n := by
  rw [(batch xs).shift,(batch ys).shift]
  exact congrArg (fun u : Uses => u i + n) (order p)

-- Residual state of a prefix, before closing the entire frame.
-- A linear name can be drawn once, reuse remains available.
def left (S : Scope) (x : Action) (i : Nat) : Option Grant :=
  match S.names[i]? with
  | some m => if m.runtime == .once && (x.run i 0).get 1 != 0 then none else some m
  | none => none

theorem keepLoan (x : Action) (h : S.names[i]? = some loan) :
    left S x i = some loan := by simp [left,h,Grant.reuse]

theorem parts {x y : Action} (cap : Budget S.frame (x.add y).den)
    (h : S.names[i]? = some lin) :
    ((x.den i).get 1 = .once ∧ (y.den i).get 1 = .none ∧ left S x i = none) ∨
    ((x.den i).get 1 = .none ∧ (y.den i).get 1 = .once ∧ left S x i = some lin) := by
  rw [Action.denAdd] at cap
  have p := cap i ⟨lin,.univ 0⟩ (by simp [Scope.frame,h])
  have step : (plus x.den y.den i).get 1 = .once := by rw [p.exact rfl]; rfl
  rcases routeOnce step with ⟨a,b⟩|⟨a,b⟩
  · left; refine ⟨a,b,?_⟩
    change (x.run i 0).get 1 = .once at a
    simp [left,h,a,Grant.linear]; rfl
  · right; refine ⟨a,b,?_⟩
    change (x.run i 0).get 1 = .none at a
    simp [left,h,a,Grant.linear]; decide

theorem residual {x y : Action} (cap : Budget S.frame (x.add y).den)
    (h : S.names[i]? = some lin) :
    left S x i = some lin ↔ used y.den i := by
  rcases parts cap h with ⟨_,b,r⟩|⟨_,b,r⟩ <;> rw [r,used,b] <;> decide

theorem overlap {x y : Action} {m : Grant} (cap : Budget S.frame (x.add y).den)
    (atM : S.names[i]? = some m) (l : used x.den i) (r : used y.den i) :
    m = loan := by
  rw [Action.denAdd] at cap
  have bound := (cap i ⟨m,.univ 0⟩ (by simp [Scope.frame,atM]) 1).2
  change YutaUsage.rank ((x.den i).get 1 + (y.den i).get 1) ≤ _ at bound
  unfold used at l r
  have sat : (x.den i).get 1 + (y.den i).get 1 = .many := by
    generalize (x.den i).get 1 = a at *
    generalize (y.den i).get 1 = b at *
    cases a <;> cases b <;> first | contradiction | rfl
  rw [sat,Grant.runtime_eq] at bound
  rcases m.cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> revert bound <;> decide

variable {α : Type}
-- None is the common owner. Only linear owners can delegate a ticket.
def takes (owner : α → Option Nat) (x : Action) (k : α) :=
  ∃ j, owner k = some j ∧ used x.den j

theorem partition {x y : Action} (cap : Budget S.frame (x.add y).den)
    (owner : α → Option Nat) (valid : ∀ k j, owner k = some j → S.names[j]? = some lin)
    (k : α) :
    (owner k = none ∧ ¬ takes owner x k ∧ ¬ takes owner y k) ∨
    (takes owner x k ∧ ¬ takes owner y k) ∨
    (takes owner y k ∧ ¬ takes owner x k) := by
  cases h : owner k with
  | none => simp [takes,h]
  | some j =>
    rcases parts cap (valid k j h) with ⟨a,b,_⟩|⟨a,b,_⟩ <;>
      simp [takes,h,used,a,b,show (0 : Q) = .none from rfl]

namespace Issuance
def code (r : Issuance D S t a) := r.output.code (S.names.map (·.live))

theorem direct (r : Issuance D S t a) (hit : S.consume t = some i) :
    r.code.takes i ∧ Last r.action.den i ∧
    ∃ rest, r.action.den = plus (delta i) rest ∧ (rest i).get 1 = .none :=
  (r.output.emits _).useSplit r.valid.budget hit
    (by simp [(Scope.consume_iff.mp hit).2,YutaUsage.Grant.live]; decide)

theorem runs {is : List Yuta.Admission.Item} {l g} (T : Yuta.Admission.Table D)
    (built : Yuta.Admission.Built D is) (whole : Whole is) (loaded : Loaded D is l g)
    (r : Issuance D (scope is) t a)
    (asks : ∀ i, Surface.Machine.Reads t i → l.getD i false = true) :
    Runs (fun n => evalAt n g r.code) (Holds D true · ((scope is).at_ t)) := by
  unfold code
  rw [namesOf,List.map_map]
  apply evalRuns (R := Surface.Machine.reference) T built whole loaded r.valid.typed r.valid.admit asks _ (r.output.emits _)
  intro j m e u
  rw [← namesOf] at e
  exact liveWeight.mpr (Q.nonzero (r.valid.budget j ⟨m,.univ 0⟩ (by simp [Scope.frame,e]) 1).2 u)

-- Uses only the root certificate; no call to the old checker or cost list.
theorem placed (r : Issuance D S t a) (ok : Ready D.sig)
    {F : Uses → Uses} (pay : Yuta.Admission.Pays D S F)
    (hi : Usage.Upper (Yuta.Typing.frame D.sig S.ctx) (F r.action.den)) :
    ∃ v, Yuta.Typing.Spends (Yuta.Typing.flat D.sig) S.ctx (S.at_ t) v ∧ Within v (F r.action.den) :=
  r.valid.admit.pays ok rfl ⟨_,r.valid.typed⟩ pay
    (fun j b e => (r.valid.budget j b e 0).2) hi
end Issuance

namespace Ledger
open Research.Ownership
-- The owner assignment is an input invariant. Never infer it from a grade.
def piece (L : Rights) (owner : Addr → Option Nat) (x : Action) : Rights :=
  fun p => match owner p with
    | none => none
    | some j => if (x.run j 0).get 1 == 0 then none else L p

def privatePart (L : Rights) (owner : Addr → Option Nat) : Rights :=
  fun p => if (owner p).isSome then L p else none

def common (L : Rights) (owner : Addr → Option Nat) : Rights :=
  fun p => if (owner p).isSome then none else L p

theorem split {x y : Action} (cap : Budget S.frame (x.add y).den)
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
        unfold Action.den at a b <;>
        simp [piece,privatePart,e,a,b,show (0 : Q) = .none from rfl]
  · intro p
    cases e : owner p <;> simp [privatePart,common,e]

theorem parallel (r : Issuance D S t a) {x y : Action}
    (pair : r.action.den = plus x.den y.den)
    (h : Heap) (owner : Addr → Option Nat)
    (valid : ∀ p j, owner p = some j → S.names[j]? = some lin) :
    Research.Ownership.Join (piece (active h) owner x) (piece (active h) owner y)
      (privatePart (active h) owner) ∧
    Research.Ownership.Join (piece (active h) owner y) (piece (active h) owner x)
      (privatePart (active h) owner) ∧
    Valid h (privatePart (active h) owner) (common (active h) owner) ∧
    (∀ j, S.names[j]? = some lin → (left S x j = some lin ↔ used y.den j)) ∧
    (∀ j m, S.names[j]? = some m → used x.den j → used y.den j → m = loan) := by
  have cap : Budget S.frame (x.add y).den := by rw [Action.denAdd,← pair]; exact r.valid.budget
  obtain ⟨j,c⟩ := split cap h owner valid
  exact ⟨j,j.comm,c,fun _ e => residual cap e,fun _ _ e => overlap cap e⟩

/-- No external split premise. Both sides come from this very issuance.
The mapping from addresses to linear names is still a heap invariant. -/
theorem issuedSplit (r : Issuance D S t a) (h : Heap) (owner : Addr → Option Nat)
    (valid : ∀ p j, owner p = some j → S.names[j]? = some lin) :
    let x := Action.draw (r.issued.consume.elim Yuta.Metatheory.zero delta)
    let y := Action.draw r.issued.remaining
    Research.Ownership.Join (piece (active h) owner x) (piece (active h) owner y)
      (privatePart (active h) owner) ∧
    Research.Ownership.Join (piece (active h) owner y) (piece (active h) owner x)
      (privatePart (active h) owner) ∧
    Valid h (privatePart (active h) owner) (common (active h) owner) ∧
    (∀ j, S.names[j]? = some lin → (left S x j = some lin ↔ used y.den j)) ∧
    (∀ j, S.names[j]? = some loan → left S x j = some loan) := by
  let x := Action.draw (r.issued.consume.elim Yuta.Metatheory.zero delta)
  let y := Action.draw r.issued.remaining
  have e : r.action.den = plus x.den y.den :=
    (congrArg Action.den r.decomposition.1).trans (Action.denAdd x y)
  obtain ⟨j,k,v,l,_⟩ := parallel r e h owner valid
  exact ⟨j,k,v,l,fun _ m => keepLoan x m⟩
end Ledger

#print axioms Ledger.issuedSplit
#print axioms Action.schedule
#print axioms Issuance.direct
#print axioms Issuance.runs
#print axioms Issuance.placed
#print axioms Ledger.parallel
end Yuta.Admission.Actions
