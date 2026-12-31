import Yuta.Surface.Direct
import Yuta.Ownership.Ownership

/-! No new checker or intermediate representation. The sole runtime result
is the existing Issued. In particular the walk below is used in Prop only. -/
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

/-- Include the annotation and its erased judgement in the specification. -/
def check (ok : Ready D.sig) (n : Known D S) (t a : Expr) :
    Via (fun r : Issued D S t => r.cost.den)
      (fun u => TypeOf D.sig S.ctx (S.at_ a) ∧ (∃ v, Admit D S false a v) ∧ TermOK D S t a u) where
  run := Direct.checked ok n t a
  iff_run := by
    intro u
    have spec := Direct.checked_iff ok n t a
    cases h : Direct.checked ok n t a with
    | none =>
      rw [h] at spec
      exact iff_of_false nofun fun ⟨ty,ann,p⟩ => by
        have := spec.mpr ⟨ty,ann,u,p⟩
        contradiction
    | some r =>
      rw [h] at spec
      obtain ⟨ty,ann,v,p⟩ := spec.mp rfl
      have unique : ∀ z, TermOK D S t a z → r.cost.den = z := by
        intro z q
        exact (walk ok n t).usage_unique ⟨_,r.typed⟩ r.admit q.admit
      change some r.cost.den = some u ↔ _
      exact ⟨fun e => ⟨ty,ann,((unique v p).symm.trans (Option.some.inj e)) ▸ p⟩,
        fun q => congrArg some (unique _ q.2.2)⟩

theorem sameAcceptance (ok : Ready D.sig) (n : Known D S) (t a : Expr) :
    (check ok n t a).run.isSome = @decide _ (termR ok n t a) := by
  letI := termR ok n t a
  exact Bool.eq_iff_iff.mpr ((Direct.checked_iff ok n t a).trans (decide_eq_true_iff).symm)

/-- Reuse the surface name checks, with no extra isolation pass. -/
def compile (d : Surface.Kernel) (t a : Expr) :=
  if fixedAt 0 t && fixedAt 0 a then
    (check d.log.tabled.table.2.ready d.module.known (d.entry t) (d.entry a)).run
  else none

theorem accepted (d : Surface.Kernel) (t a : Expr) :
    (compile d t a).isSome = d.accepts t a := by
  apply Bool.eq_iff_iff.mpr
  rw [Surface.Kernel.accepts_iff]
  unfold compile
  split
  · rename_i e
    rw [and_iff_right e]
    exact Direct.checked_iff _ _ _ _
  · simp_all

def code (r : Issued D S t) := r.output.code (S.names.map (·.live))
def emit (d : Surface.Kernel) (t a : Expr) :=
  (compile d t a).map Issued.instructions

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
#print axioms check
#print axioms sameAcceptance
#print axioms accepted
#print axioms Ledger.issuedSplit
end Yuta.Admission.IssuedOnly
