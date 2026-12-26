import Yuta.Surface.Kernel
import Yuta.Kernel.OneContext.Runs

/-! UK-H42. **Checked once, applied many times.** A `Fed` is what the machine has
for an accepted closed term, with the type. It is made by loading a term that the
kernel accepts, or by applying one to another at the type that the function asks
for. Nothing is checked again and nothing is printed, and yet the value is the
one of the whole application (`Fed.shows`). The term is not kept: it is a
proposition, and there is none of it at run time. -/
namespace Surface
open UK2 UK2.Expr UK25 Machine
open UK3 (Join Star)
open OneContext (Fams)
open _root_.Param (Types)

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

theorem Machine.enterAgree (f x : Machine.Value) (n m : Nat) : Agree (enter (evalAt n) f x) (enter (evalAt m) f x) := by
  intro v w a b
  cases f with
  | fn g c =>
    have up : ∀ n, Keeps (evalAt n (x::g) c) (evalAt (n+1) (x::g) c) := fun n => (evalNext n).1 _ _
    have p := keepsUpto up (Nat.le_max_left n m) v a
    have q := keepsUpto up (Nat.le_max_right n m) w b
    exact Except.ok.inj (p.symm.trans q)
  | _ => simp only [enter] at a b; exact Except.ok.inj (a.symm.trans b)

/-- One application to what stands for an argument of the right type. -/
theorem Machine.applied (T : OneContext.Table D) {f x : Expr} {k b A B vf vx v n}
    (jf : Types D.sig [] f (.pi k b A B)) (jx : Types D.sig [] x A) (hf : Holds D true vf f) (hx : Holds D true vx x)
    (e : enter (evalAt n) vf vx = .ok v) :
    Types D.sig [] (.app f x) (UK2.subst [x] B) ∧ Holds D true v (.app f x) := by
  have j : Types D.sig [] (.app f x) (UK2.subst [x] B) := .app jf (.refl _) (.cons (by simpa using jx) .nil)
  refine ⟨j,?_⟩
  have sn := Param.rawSN T.ready .nil j
  exact (enterRuns T.ready.tidy (T := .app f x) (b := b) (fun t _ => (allAt T.ready.tidy (sn.below.transGen.inv ‹_›)).1)
    j (.inl rfl) hf hx.less ⟨_,_,_,_,jf,.refl _⟩).answer (enterAgree _ _) e

theorem loaded {d : Kernel} (whole : OneContext.Whole d.module.items) {t ty a v n}
    (ok : ∃ u, OneContext.TermOK d.fams d.module.scope (d.entry t) (d.entry ty) u)
    (e : d.load t = .ok v) (c : computeAt n (d.module.scope.at_ (d.entry ty)) = .ok a) :
    Stands d.fams (· = d.module.scope.at_ (d.entry t)) a v := by
  rw [d.module.eq] at ok c ⊢
  obtain ⟨u,ok⟩ := ok
  have j := ok.typed
  rw [OneContext.wholeCtx whole] at j
  refine ⟨_,rfl,j.cast (UK3.Compute.correct c).1.join,?_⟩
  exact (loadRuns d.log.tabled.table.2 d.module.built whole ok).answer (fun n m => Agree.load n m _ _) e

theorem fed {D : Fams} {T : OneContext.Table D} {p q : Expr → Prop} {k m a b c vf vx v n} (f : Stands D p (.pi k m a b) vf) (x : Stands D q c vx)
    (ok : (a == c && lift 1 (subst [.univ 0] b) == b) = true) (e : enter (evalAt n) vf vx = .ok v) :
    Stands D (fun t => ∃ g y, p g ∧ q y ∧ t = .app g y) (subst [.univ 0] b) v := by
  obtain ⟨g,rfl,jf,hf⟩ := f
  obtain ⟨y,rfl,jx,hx⟩ := x
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨rfl,flat⟩ := ok
  have r := applied T jf jx hf hx e
  rw [← flat,_root_.Param.dropOne] at r
  exact ⟨.app g y,by funext t; simp,r⟩

namespace Fed
variable {d : Kernel}

/-- The kernel checks the term, here and nowhere else. -/
def load (d : Kernel) (t ty : Expr) : E (Fed d) :=
  if whole : d.module.items.all (·.body.isSome) = true then
    match OneContext.termR d.log.tabled.table.2.ready d.module.known (d.entry t) (d.entry ty) with
    | .isFalse _ => throw "the kernel refuses it"
    | .isTrue ok =>
      match e : d.load t, c : compute (d.module.scope.at_ (d.entry ty)) with
      | .ok v, .ok a => return ⟨(· = d.module.scope.at_ (d.entry t)),a,v,loaded (List.all_eq_true.mp whole) ok.2.2 e c⟩
      | .error m, _ | _, .error m => throw m
  else throw "a hole is open"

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
  obtain ⟨p,s⟩ := UK3.Compute.correct hw
  exact Except.ok.inj (ha.symm.trans ((Machine.shows limit h p s).mpr hb))

end Fed
end Surface

#print axioms Surface.Fed.apply
#print axioms Surface.Fed.load
#print axioms Surface.Fed.shows
