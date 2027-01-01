import Yuta.Surface_Direct
import Yuta.Ownership_Ownership

/-! Interpret the existing issued call. Only the proofs use the reference walk. -/
namespace Yuta.Admission.IssuedOnly
open Yuta.Term Yuta.Metatheory Yuta.Typing Surface.Machine
open Yuta.Decision.Total (Via)
open YutaUsage (Grant Q)
variable {D : Fams} {S : Scope} {t a : Expr} {i : Nat}
local notation "lin" => Grant.linear
local notation "loan" => Grant.reuse

/-- Via determines its semantic result even across different representations. -/
theorem coherence {α β γ : Type} {f : β → α} {g : γ → α} {p : α → Prop}
    (v : Via f p) (w : Via g p) : v.run.map f = w.run.map g := by
  apply Option.ext
  intro x
  rw [v.iff_run,w.iff_run]

/-- The executable check determines the whole bill, including the erased
channel. No additional checker is needed to observe it. -/
theorem checked_cost (ok : Ready D.sig) (n : Known D S) (t a : Expr) (u : Uses) :
    (Direct.checked ok n t a).map (·.cost.den) = some u ↔
      TypeOf D.sig S.ctx (S.at_ a) ∧ (∃ v, Admit D S false a v) ∧ TermOK D S t a u := by
  rw [Option.map_eq_some_iff]
  have spec := Direct.checked_iff ok n t a
  constructor
  · rintro ⟨q,hit,rfl⟩
    obtain ⟨ty,ann,_,j⟩ := spec.mp (by rw [hit]; rfl)
    exact ⟨ty,ann,j.typed,q.admit,q.budget⟩
  · rintro ⟨ty,ann,j⟩
    obtain ⟨q,hit⟩ := Option.isSome_iff_exists.mp (spec.mpr ⟨ty,ann,u,j⟩)
    exact ⟨q,hit,(walk ok n t).usage_unique ⟨_,q.typed⟩ q.admit j.admit⟩

theorem sameAcceptance (ok : Ready D.sig) (n : Known D S) (t a : Expr) :
    (Direct.checked ok n t a).isSome = @decide _ (termR ok n t a) := by
  letI := termR ok n t a
  exact Bool.eq_iff_iff.mpr ((Direct.checked_iff ok n t a).trans (decide_eq_true_iff).symm)

def code (r : Issued D S t) := r.output.code (S.names.map (·.live))

/-- The optional index identifies a logical name, not a physical free. -/
def emit (d : Surface.Kernel) (t a : Expr) :=
  (d.compileCall t a).map fun c => c.issued.instructions

theorem emitOK {d : Surface.Kernel} {t a : Expr} {c : Code} {p : Option Nat}
    (hit : emit d t a = some (c,p)) :
    d.accepts t a = true ∧ Emits d.fams.sig d.module.scope
      (d.module.scope.names.map (·.live)) (d.entry t) c ∧
    ∃ u, TermOK d.fams d.module.scope (d.entry t) (d.entry a) u ∧
      ∀ i, p = some i → c.takes i ∧ Last u i ∧
        ∃ v, u = plus (delta i) v ∧ (v i).get 1 = .none := by
  obtain ⟨⟨body,eq,q,_,_⟩,call,out⟩ := Option.map_eq_some_iff.mp hit
  subst body
  cases out
  have ok := (d.compileCall_iff t a).mp (by rw [call]; rfl)
  obtain ⟨_,j⟩ := d.acceptedTerm ok
  exact ⟨ok,q.output.emits _,_,⟨j.typed,q.admit,q.budget⟩,fun _ => q.consumption⟩

theorem placed {α : Type} (r : Issued D S t α) (ok : Ready D.sig)
    {F : Uses → Uses} (pay : Yuta.Admission.Pays D S F)
    (hi : Usage.Upper (Yuta.Typing.frame D.sig S.ctx) (F r.cost.den)) :
    ∃ v, Yuta.Typing.Spends (Yuta.Typing.flat D.sig) S.ctx (S.at_ t) v ∧ Within v (F r.cost.den) :=
  r.admit.pays ok rfl ⟨_,r.typed⟩ pay (fun j b e => (r.budget j b e 0).2) hi

theorem schedule {xs ys : List Uses} (p : xs.Perm ys) (rest : Uses) :
    xs.foldr plus rest = ys.foldr plus rest := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [List.foldr_cons,ih]
  | swap x y xs => simp only [List.foldr_cons,← plusAssoc]; rw [plusComm y x]
  | trans _ _ h k => exact h.trans k

-- Residual state of a prefix, before closing the entire frame.
-- A linear name can be drawn once, reuse remains available.
def left (S : Scope) (x : Uses) (i : Nat) : Option Grant :=
  match S.names[i]? with
  | some m => if m.runtime == .once && (x i).get 1 != 0 then none else some m
  | none => none

theorem keepLoan (x : Uses) (h : S.names[i]? = some loan) :
    left S x i = some loan := by simp [left,h,Grant.reuse]

theorem parts {x y : Uses} (cap : Budget S.frame (plus x y))
    (h : S.names[i]? = some lin) :
    ((x i).get 1 = .once ∧ (y i).get 1 = .none ∧ left S x i = none) ∨
    ((x i).get 1 = .none ∧ (y i).get 1 = .once ∧ left S x i = some lin) := by
  have p := cap i ⟨lin,.univ 0⟩ (by simp [Scope.frame,h])
  have step : (plus x y i).get 1 = .once := by rw [p.exact rfl]; rfl
  rcases routeOnce step with ⟨a,b⟩|⟨a,b⟩
  · left; refine ⟨a,b,?_⟩
    change (x i).get 1 = .once at a
    simp [left,h,a,Grant.linear]; rfl
  · right; refine ⟨a,b,?_⟩
    change (x i).get 1 = .none at a
    simp [left,h,a,Grant.linear]; decide

theorem residual {x y : Uses} (cap : Budget S.frame (plus x y))
    (h : S.names[i]? = some lin) :
    left S x i = some lin ↔ used y i := by
  rcases parts cap h with ⟨_,b,r⟩|⟨_,b,r⟩ <;> rw [r,used,b] <;> decide

theorem overlap {x y : Uses} {m : Grant} (cap : Budget S.frame (plus x y))
    (atM : S.names[i]? = some m) (l : used x i) (r : used y i) :
    m = loan := by
  have bound := (cap i ⟨m,.univ 0⟩ (by simp [Scope.frame,atM]) 1).2
  change YutaUsage.rank ((x i).get 1 + (y i).get 1) ≤ _ at bound
  unfold used at l r
  have sat : (x i).get 1 + (y i).get 1 = .many := by
    generalize (x i).get 1 = a at *
    generalize (y i).get 1 = b at *
    cases a <;> cases b <;> first | contradiction | rfl
  rw [sat,Grant.runtime_eq] at bound
  rcases m.cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> revert bound <;> decide

variable {α : Type}
-- None is the common owner. Only linear owners can delegate a ticket.
def takes (owner : α → Option Nat) (x : Uses) (k : α) :=
  ∃ j, owner k = some j ∧ used x j

theorem partition {x y : Uses} (cap : Budget S.frame (plus x y))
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

theorem runs {is : List Yuta.Admission.Item} {l g} (T : Yuta.Admission.Table D)
    (built : Yuta.Admission.Built D is) (whole : Whole is) (loaded : Loaded D is l g)
    (r : Issued D (scope is) t)
    (asks : ∀ i, Surface.Machine.Reads t i → l.getD i false = true) :
    Runs (fun n => evalAt n g (code r)) (Holds D true · ((scope is).at_ t)) := by
  unfold code
  rw [namesOf,List.map_map]
  apply evalRuns (R := Surface.Machine.reference) T built whole loaded r.typed r.admit asks _ (r.output.emits _)
  intro j m e u
  rw [← namesOf] at e
  exact liveWeight.mpr (Q.nonzero (r.budget j ⟨m,.univ 0⟩ (by simp [Scope.frame,e]) 1).2 u)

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
theorem issuedSplit (r : Issued D S t) (h : Heap) (owner : Addr → Option Nat)
    (valid : ∀ p j, owner p = some j → S.names[j]? = some lin) :
    let x := r.consume.elim Yuta.Metatheory.zero delta
    let y := r.remaining
    Research.Ownership.Join (piece (active h) owner x) (piece (active h) owner y)
      (privatePart (active h) owner) ∧
    Research.Ownership.Join (piece (active h) owner y) (piece (active h) owner x)
      (privatePart (active h) owner) ∧
    Valid h (privatePart (active h) owner) (common (active h) owner) ∧
    (∀ j, S.names[j]? = some lin → (left S x j = some lin ↔ used y j)) ∧
    (∀ j, S.names[j]? = some loan → left S x j = some loan) := by
  have cap : Budget S.frame r.cost.den := r.budget
  rw [r.partition] at cap
  obtain ⟨j,v⟩ := split cap h owner valid
  exact ⟨j,j.comm,v,fun _ e => residual cap e,fun _ e => keepLoan _ e⟩
/-- Project private rights by comparing just the owner and operand.
The none/none case must not transfer a shared ticket. -/
def select (op : Option Nat) (owner : Addr → Option Nat) (L : Rights) (p : Addr) :=
  match owner p with
  | none => (none,none)
  | some j => if op = some j then (L p,none) else (none,L p)

theorem select_eq (r : Issued D S t) (owner : Addr → Option Nat)
    (valid : ∀ p j, owner p = some j → S.names[j]? = some lin)
    (L : Rights) (p : Addr) :
    select r.instructions.2 owner L p =
      (piece L owner (r.consume.elim Yuta.Metatheory.zero delta) p,piece L owner r.remaining p) := by
  change select r.consume owner L p = _
  cases e : owner p with
  | none => simp [select,piece,e]
  | some j =>
    have h : r.cost.den j = 1 :=
      (r.budget j ⟨lin,.univ 0⟩ (by simp [Scope.frame,valid p j e])).exact rfl
    have z : (0 : Count).get 1 = 0 := rfl
    have one : (1 : Count).get 1 ≠ 0 := by decide
    have rem : r.remaining j = if r.consume = some j then 0 else r.cost.den j := rfl
    cases o : r.consume with
    | none => simp [select,piece,e,rem,o,Yuta.Metatheory.zero,h,z,one]
    | some i =>
      by_cases eq : i = j
      · subst i; simp [select,piece,e,rem,o,delta,z,one]
      · simp [select,piece,e,rem,o,delta,eq,h,z,one]
end Ledger
#print axioms Ledger.select_eq
#print axioms checked_cost
#print axioms sameAcceptance
#print axioms emitOK
#print axioms placed
#print axioms partition
#print axioms Ledger.issuedSplit
end Yuta.Admission.IssuedOnly
