import DerivationFold

/-! One syntactic descent. At every premise the two usage answers
are evaluated, so parents only select an answer. The root needs just
the live answer and the empty frame discharges the budget statically.
The conclusion instantiates the composed state transformer exactly once.
This still traverses the retained builder closures in emission order.
It does not re-walk Expr, construct an Issued object at runtime, or link
again at execution. -/
open Yuta.Decision.Total (Via)
namespace AutoRegion.CheckedEmission
open Yuta.Term Yuta.Admission Yuta.Admission.WalkWith Surface.Machine
variable {D : Fams} {S : Scope} {t : Expr}

/-- Tabulate both inherited demands at the rule that incurred the cost.
A failed alternative is data, not a reason to reject the other demand. -/
def settle (v : Visit D S t) : Visit D S t :=
  let erased := v.use false
  let live := v.use true
  let out := v.code.get
  { v with payload := .pure out, use := fun b => match b with
    | false => erased
    | true => live }

theorem settle_eq (v : Visit D S t) : settle v = v := by
  have u : (fun b => match b with
      | false => v.use false
      | true => v.use true : ∀ b, Via Sparse.den (Admit D S b t)) = v.use := by
    funext b; cases b <;> rfl
  have e : Thunk.pure v.code.get = v.payload := Thunk.ext rfl
  unfold settle
  dsimp only
  rw [e,u]

def cache (w : Checked true D S t) : Checked true D S t :=
  match w with
  | .no bad => .no bad
  | .yes a => .yes (settle (a.full rfl))

theorem cache_eq (w : Checked true D S t) : cache w = w := by
  cases w with
  | no => rfl
  | yes a => simp only [cache,settle_eq]; rfl

theorem nilCap (s : Sparse) : Yuta.Typing.Budget ({} : Scope).frame s.den := by
  intro i b h
  simp [Scope.frame] at h

open DerivationFold
@[inline] def emitting (ok : Yuta.Typing.Ready D.sig) : Certified ok (CPS D) (answers D) where
  alg := ⟨fun m t xs _ done => done ((kernel true ok).step m t (fun p x h => xs p x h _ cache))⟩
  valid := by
    intro R m t xs ys ih β done
    apply congrArg done
    apply congrArg (kernel true ok |>.step m t)
    funext P p x h
    exact (ih p x h _ cache).trans (cache_eq _)

/-- The caller chooses the result of the rule. A premise returns the
two settled bills and its emitter. The conclusion returns the program. -/
def derive (ok : Yuta.Typing.Ready D.sig) (n : Known D S) (t : Expr) {α : Type}
    (done : Checked true D S t → α) : α :=
  DerivationFold.fold (emitting ok).alg n t α done

theorem derive_eq (ok : Yuta.Typing.Ready D.sig) (n : Known D S) (t : Expr) {α : Type}
    (done : Checked true D S t → α) :
    derive ok n t done = done (project true ok n t) :=
  (emitting ok).sound n t α done

@[inline] def conclude {α : Type} (finish : Issued D {} t → α)
    (w : Checked true D {} t) : E α :=
  w.resolve true (Yuta.Typing.Budget ({} : Scope).frame) (fun s => .isTrue (nilCap s))
    "usage exceeds budget" finish

/-- Any continuation interpreter satisfying the same local contract can
feed the existing issuance and closure pipeline, including both errors. -/
def issueWith {ok : Yuta.Typing.Ready D.sig} (i : Certified ok (CPS D) (answers D))
    (t : Expr) {α : Type} (finish : Issued D {} t → α) : E α :=
  fold i.alg .empty t _ (conclude finish)

/-- Each executable representation consumes the very same live conclusion. -/
@[inline] def checkWith (ok : Yuta.Typing.Ready D.sig) (t : Expr) {α : Type}
    (finish : Issued D {} t → α) : E α :=
  derive ok .empty t (conclude finish)

theorem checkWith_eq (ok : Yuta.Typing.Ready D.sig) (t : Expr) {α : Type}
    (finish : Issued D {} t → α) :
    checkWith ok t finish = (Direct.issue ok .empty t).map finish := by
  unfold checkWith Direct.issue walkBoth
  rw [derive_eq]
  exact Checked.resolve_map _ _ _ _ _ _ _

theorem issue_eq {ok : Yuta.Typing.Ready D.sig} (i : Certified ok (CPS D) (answers D))
    (t : Expr) {α : Type} (finish : Issued D {} t → α) :
    issueWith i t finish = (Direct.issue ok .empty t).map finish := by
  rw [← checkWith_eq]
  unfold checkWith issueWith
  rw [i.sound .empty t _ _, derive_eq]

/-- The empty frame imposes no further budget condition. -/
theorem issueBill (ok : Yuta.Typing.Ready D.sig) (w : Walk D {} t) {u} :
    w.bill true = some u ↔ ∃ q, Direct.issue ok .empty t = .ok q ∧ q.cost.den = u := by
  rw [← Direct.issue_iff_bill ok .empty w]
  exact ⟨fun h => ⟨h,by intro i b e; simp [Scope.frame] at e⟩,And.left⟩

/-- At a fixed bill the source rules characterize the generated result
for every target. Sigma injectivity in Generates.unique fixes erasure. -/
theorem generated_iff (ok : Yuta.Typing.Ready D.sig) (w : Walk D {} t) {u}
    {z : Native.Target} (o : Native.Ops z.Out) (f : z.Out) :
    (w.bill true = some u ∧ Generates o D.sig ({} : Scope) [] t f) ↔
    ∃ q, Direct.issue ok .empty t = .ok q ∧ q.cost.den = u ∧
      f = q.output.build [] .same o := by
  constructor
  · rintro ⟨bill,gen⟩
    obtain ⟨⟨a,ty⟩,ad⟩ := w.bill_iff.mp bill
    obtain ⟨q,hit,_,cost,eq⟩ := (Direct.issue_generated_iff ok .empty
      (a := a) [] o f).mpr ⟨ty,ad,by intro i b h; simp [Scope.frame] at h,gen⟩
    exact ⟨q,hit,cost,eq.symm⟩
  · rintro ⟨q,hit,cost,rfl⟩
    exact ⟨(issueBill ok w).mpr ⟨q,hit,cost⟩,q.output.generated [] o⟩

/-- Any certified interpretation of the checker gives exactly the
permitted function together with the original linear bill. -/
theorem interpreter_iff {ok : Yuta.Typing.Ready D.sig} (i : Certified ok (CPS D) (answers D))
    (w : Walk D {} t) {u} {z : Native.Target} (o : Native.Ops z.Out) (f : z.Out) :
    issueWith i t (fun q => (q.cost.den,q.output.build [] .same o)) = .ok (u,f) ↔
      w.bill true = some u ∧ Generates o D.sig ({} : Scope) [] t f := by
  rw [issue_eq,generated_iff ok w o]
  cases Direct.issue ok .empty t with
  | error => simp [Except.map]
  | ok q => simp [Except.map,eq_comm]

end AutoRegion.CheckedEmission
