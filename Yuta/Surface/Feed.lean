import Yuta.Surface.Kernel
import Yuta.Surface.Direct

/-! UK-H42. **Checked once, applied many times.** A `Fed` is what the machine has
for an accepted closed term, with the type. It is made by loading a term that the
kernel accepts, or by applying one to another at the type that the function asks
for. Nothing is checked again and nothing is printed, and yet the value is the
one of the whole application (`Fed.shows`). The term is not kept: it is a
proposition, and there is none of it at run time. -/
namespace Surface
open Yuta.Term Yuta.Term.Expr Yuta.Observation Machine
open Yuta.Metatheory (Join Star)
open Yuta.Admission (Fams)
open _root_.Yuta.Typing (Types)

/-- Which closed term `v` stands for. -/
def Stands (D : Fams) (term : Expr → Prop) (ty : Expr) (v : Machine.Value) : Prop :=
  ∃ t, term = (· = t) ∧ Types D.sig [] t ty ∧ Holds D true v t

structure Fed (d : Kernel) where
  term : Expr → Prop
  ty : Expr
  value : Machine.Value
  stands : Stands d.fams term ty value

theorem families_eq (d : Kernel) : d.families = Machine.families d.fams.sig := rfl

/-- What ends at some depth ends the same at any depth that gives an answer. -/
theorem Machine.Runs.answer {r : Nat → E α} {P : α → Prop} (h : Runs r P) (same : ∀ n m, Agree (r n) (r m)) {n v} (e : r n = .ok v) : P v := by
  obtain ⟨w,p,k,l⟩ := h
  exact same n k v w e (l k (Nat.le_refl _)) ▸ p

/-- One application to what stands for an argument of the right type. -/
theorem Machine.applied (T : Yuta.Admission.Table D) {f x : Expr} {k b A B vf vx v n}
    (jf : Types D.sig [] f (.pi k b A B)) (jx : Types D.sig [] x A) (hf : Holds D true vf f) (hx : Holds D true vx x)
    (e : enter (evalAt n) vf vx = .ok v) :
    Types D.sig [] (.app f x) (Yuta.Term.subst [x] B) ∧ Holds D true v (.app f x) := by
  have j : Types D.sig [] (.app f x) (Yuta.Term.subst [x] B) := .app jf (.refl _) (.cons (by simpa using jx) .nil)
  refine ⟨j,?_⟩
  have sn := Yuta.Typing.rawSN T.ready .nil j
  exact (enterRuns T.ready.tidy (T := .app f x) (b := b) (fun t _ => (allAt T.ready.tidy (sn.below.transGen.inv ‹_›)).1)
    j (.inl rfl) hf hx.less ⟨_,_,_,_,jf,.refl _⟩).answer (enterAgree _ _) e

theorem loaded {d : Kernel} (whole : Yuta.Admission.Whole d.module.items) {t ty a v n}
    (ok : ∃ u, Yuta.Admission.TermOK d.fams d.module.scope (d.entry t) (d.entry ty) u)
    {call : Kernel.Call d t} (e : d.executeCall whole call = .ok v) (c : computeAt n (d.module.scope.at_ (d.entry ty)) = .ok a) :
    Stands d.fams (· = d.module.scope.at_ (d.entry t)) a v := by
  obtain ⟨u,ok⟩ := ok
  have j := ok.typed
  rw [show d.module.scope.ctx = [] by rw [d.module.eq,Yuta.Admission.wholeCtx whole]] at j
  exact ⟨_,rfl,j.conv (Yuta.Metatheory.Compute.correct c).1.join,(d.execute whole call).answer e⟩

theorem fed {D : Fams} {T : Yuta.Admission.Table D} {p q : Expr → Prop} {k m a b c vf vx v n} (f : Stands D p (.pi k m a b) vf) (x : Stands D q c vx)
    (ok : (a == c && lift 1 (subst [.univ 0] b) == b) = true) (e : enter (evalAt n) vf vx = .ok v) :
    Stands D (fun t => ∃ g y, p g ∧ q y ∧ t = .app g y) (subst [.univ 0] b) v := by
  obtain ⟨g,rfl,jf,hf⟩ := f
  obtain ⟨y,rfl,jx,hx⟩ := x
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨rfl,flat⟩ := ok
  have r := applied T jf jx hf hx e
  rw [← flat,_root_.Yuta.Typing.dropOne] at r
  exact ⟨.app g y,by funext t; simp,r⟩

namespace Fed
variable {d : Kernel}

/-- The kernel checks the term, here and nowhere else. -/
def load (d : Kernel) (whole : Yuta.Admission.Whole d.module.items) (t ty : Expr) : E (Fed d) :=
  let expected := d.entry ty
  match h : d.prepareCall t expected with
  | none => throw "the kernel refuses it"
  | some call =>
    have ok := (d.prepareCall_iff t expected).mp (by rw [h]; rfl)
    match e : d.executeCall whole call, c : compute (d.module.scope.at_ expected) with
    | .ok v, .ok a => return ⟨(· = d.module.scope.at_ (d.entry t)),a,v,loaded whole ok.2.2 e c⟩
    | .error m, _ | _, .error m => throw m

/-- `f x`. The types are compared, and nothing else is. -/
def apply (f x : Fed d) : E (Fed d) :=
  match h : f.ty with
  | .pi _ _ a b =>
    -- A result type that says something about `x` would need `x`.
    if ok : (a == x.ty && lift 1 (subst [.univ 0] b) == b) = true then
      match e : enter (evalAt limit) f.value x.value with
      | .ok v => return ⟨_,_,v,fed (T := d.log.tabled.table.2) (h ▸ f.stands) x.stands ok e⟩
      | .error m => throw m
    else throw "the argument has another type"
  | _ => throw "not a function"

def view (x : Fed d) : E View := Machine.view d.families x.value

/-- What is shown is what the kernel computes for the whole term. -/
theorem shows (x : Fed d) {t w a b n} (is : x.term t) (hw : computeAt n t = .ok w)
    (ha : x.view = .ok a) (hb : payload d.families limit w = .ok b) : a = b := by
  obtain ⟨_,e,_,h⟩ := x.stands
  rw [e] at is; cases is
  obtain ⟨p,s⟩ := Yuta.Metatheory.Compute.correct hw
  exact Except.ok.inj (ha.symm.trans ((Machine.shows limit h p s).mpr hb))

end Fed
end Surface

#print axioms Surface.Fed.apply
#print axioms Surface.Fed.load
#print axioms Surface.Fed.shows
