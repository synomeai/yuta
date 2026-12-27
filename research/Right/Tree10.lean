import research.Right.Pair9
import research.Right.Input9
import research.Right.Retry9

namespace Right.Tree10
open Surface Surface.Reread Surface.Reread.Judgement UK2 UK3 OneContext.Moves
open Kept3 (s θ before void outerType)
open Waiting3.Example (z N A nm ps)
open Flip5 (env yes)

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

def fork (C x l r : Expr) := Expr.elim "N" [[],[]] (.lam .many reuse N C) [l,r] x
def fn (X t : Expr) := Expr.lam .many reuse X t
def arr (X Y : Expr) := Expr.pi .many reuse X Y

def beta := fn N (fork outerType (.var 0) Beta9.actual Beta9.actual)
def pair := fn N (fork Pair9.B (.var 0) (.pack Pair9.B Beta9.actual (.var 0))
    (.pack Pair9.B Beta9.actual (.var 0)))
def flip := fn N (fork N (.var 0) yes z)
def inner (x : Expr) := fn N (fork N (.var 0) x z)
def make := fn N (inner (.var 1))
def empty := fn void (.elim "E" [] (fn void N) [] (.var 0))

macro "computeEv" : tactic =>
  `(tactic| (apply Even.of; apply UK3.Star.join; apply UK3.Compute.star (n := 100); cbv))

theorem betaOpened :
    called 63 Beta9.slot z env Beta9.after = .ok (Beta9.actual,Beta9.after.more void) ∧
    Ev (.app beta z) Beta9.actual := ⟨Beta9.own, by computeEv⟩

theorem pairOpened :
    called 63 Pair9.slot z env Pair9.after = .ok (.pack Pair9.B Beta9.actual z,Pair9.after.more void) ∧
    Ev (.app pair z) (.pack Pair9.B Beta9.actual z) := ⟨by cbv,by computeEv⟩

theorem retryOpened :
    called 63 Retry6.slot z Request5.v Retry6.kept = .ok (yes,Retry6.kept) ∧
    called 63 Retry6.slot yes Request5.v Retry6.kept = .ok (z,Retry6.kept) ∧
    Ev (.app flip z) yes ∧ Ev (.app flip yes) z :=
  ⟨by cbv,by cbv,by computeEv,by computeEv⟩

def nested := Empty7.fn "y" (Empty7.inner "x")
def first := (before.more N).register env {} ps nested Empty7.target
def makeSlot : Reread.Waiting := ⟨waitName 0,env,(before.more N).toFrame,{},ps,nested,Empty7.target⟩
def capture (x : Expr) := {env with vars := [("x",x,N)]}
def second (x : Expr) := (first.more N).register (capture x) {} Empty7.ps (Empty7.inner "x") A
def subSlot (x : Expr) : Reread.Waiting :=
  ⟨waitName 1,capture x,(first.more N).toFrame,{},Empty7.ps,Empty7.inner "x",A⟩

theorem made : lambda 48 {} ps nested Empty7.target env before =
    .ok ((.global (waitName 0),Empty7.target),first) := by cbv

theorem captured (x : Expr) (hx : x = z ∨ x = yes) :
    called 48 makeSlot x env first = .ok (.global (waitName 1),second x) ∧
    called 48 (subSlot x) z env (second x) = .ok (x,second x) ∧
    Ev (.app make x) (inner x) ∧ Ev (.app (inner x) z) x := by
  rcases hx with rfl|rfl <;> exact ⟨by cbv,by cbv,by computeEv,by computeEv⟩

theorem emptyTyped : El s.fams empty outerType :=
  .lam Beta9.ty fun u sh j => (Argument4.noArg u sh j).elim

theorem input :
    called 63 Input9.slot z Kept3.view Argument4.afterFn = .error (.never Argument4.afterFn.waiting) ∧
    (∀ x, Shut x → El s.fams x void → ∀ t, Ev (.app empty x) t) :=
  ⟨by cbv,fun x sh j => (Argument4.noArg x sh j).elim⟩

theorem emptyNeutral :
    Ev (.app empty (.global "q")) (.elim "E" [] (fn void N) [] (.global "q")) := by computeEv

/-- Z is outside the domain. The empty eliminator does not produce the
constant Z used by the spurious interpretation in Input9. -/
theorem emptyAtZ : ¬ Ev (.app empty z) z := by
  have p : Ev (.app empty z) (.elim "E" [] (fn void N) [] z) := by computeEv
  intro q
  have bad := p.symm.trans q
  simp only [Ev,z,OneContext.Many.erase,List.map_nil] at bad
  obtain ⟨_,l,r⟩ := bad
  obtain ⟨_,rfl,_⟩ := r.intro
  have stay := l.keeps (I := fun t => ∃ m bs u, t = .elim "E" [] m bs u)
    (by
      rintro _ _ ⟨_,_,_,rfl⟩ step
      cases step with
      | elim => exact ⟨_,_,_,rfl⟩
      | iota _ _ _ _ route _ => cases route)
    (by rintro _ _ ⟨_,_,_,rfl⟩ step; cases step; exact ⟨_,_,_,rfl⟩) ⟨_,_,_,rfl⟩
  obtain ⟨_,_,_,e⟩ := stay
  cases e

#print axioms emptyNeutral
#print axioms emptyAtZ
#print axioms betaOpened
#print axioms pairOpened
#print axioms retryOpened
#print axioms captured
#print axioms input

/- The innermost binder handles x(y) when x is neutral. Substitution of
   the identity lets the request for y cross that binder. -/
namespace Shift
def px : Param := .mk {} none "x" none
def py : Param := .mk {} none "y" none
def pw : Param := .mk {} none "w" none
def body := Empty7.branch (.call {} (nm "x") [nm "y"]) (nm "Z") (nm "S")
def ty := arr A (arr N A)
def x := Expr.global (freshName 1)
def y := Expr.global (freshName 2)
def cx := before.more A
def cy := cx.more N
def cw := cy.more N
def vx (u : Expr) := {env with vars := [("x",u,A)]}
def vxy (u : Expr) := {(vx u) with vars := ("y",y,N)::(vx u).vars}
def vxyw (u : Expr) := {(vxy u) with vars := ("w",.global (freshName 3),N)::(vxy u).vars}
def slot : Reread.Waiting := ⟨waitName 0,env,cx.toFrame,{},[px,py,pw],body,ty⟩
def after := cx.register env {} [px,py,pw] body ty
def ident := fn N (.var 0)
def generic := fn A (fn N (fn N (fork N (.app (.var 2) (.var 1)) z yes)))
def special := fn N (fork A (.var 0) (fn N z) (fn N yes))

theorem typed : El s.fams ident A :=
  .lam Flip5.arrow fun u _ j => by simpa [N,UK2.subst,mapVars,UK3.lift_zero] using j

theorem registered : lambda 36 {} [px,py,pw] body ty env before =
    .ok ((.global (waitName 0),ty),after) := by cbv
theorem middle : lambda 35 {} [py,pw] body (arr N A) (vx x) cx =
    .ok ((.global (waitName 0),arr N A),cy.register (vx x) {} [py,pw] body (arr N A)) := by cbv
theorem last : lambda 34 {} [pw] body A (vxy x) cy =
    .ok ((.global (waitName 0),A),cw.register (vxy x) {} [pw] body A) := by cbv
theorem neutral : lambda 33 {} [] body N (vxyw x) cw = .error (.open_ (.app x y) N []) := by cbv
theorem leaf (u) (hu : u = z ∨ u = yes) :
    let c := {cw with facts := [(.app x y,u)]}
    lambda 33 {} [] body N (vxyw x) c = .ok ((u,N),c) := by
  rcases hu with rfl|rfl <;> cbv

theorem opened : called 36 slot ident env after =
    .ok (.global (waitName 1),(after.more N).register (vx ident) {} [py,pw] body (arr N A)) := by cbv
theorem escapes : lambda 34 {} [pw] body A (vxy ident) (after.more N) =
    .error (.open_ y N [slot]) := by cbv
theorem known (u) (hu : u = z ∨ u = yes) :
    let c := {after.more N with facts := [(y,u)]}
    lambda 34 {} [pw] body A (vxy ident) c = .ok ((fn N u,A),c.more N) := by
  rcases hu with rfl|rfl <;> cbv

def probe := Expr.global "q"
theorem keepLam {k b a t u} (h : Drift (.lam k b a t) u) : ∃ A B,u=.lam k b A B := by
  refine h.keeps (I := fun u => ∃ A B,u=.lam k b A B) ?_ ?_ ⟨_,_,rfl⟩
  · rintro _ _ ⟨_,_,rfl⟩ p; cases p; exact ⟨_,_,rfl⟩
  · rintro _ _ ⟨_,_,rfl⟩ p; cases p; exact ⟨_,_,rfl⟩
theorem stuck {m bs u} (h : Drift (.elim "N" [[],[]] m bs (.global "q")) u) :
    ∃ M B,u=.elim "N" [[],[]] M B (.global "q") := by
  refine h.keeps (I := fun u => ∃ M B,u=.elim "N" [[],[]] M B (.global "q")) ?_ ?_ ⟨_,_,rfl⟩
  · rintro _ _ ⟨_,_,rfl⟩ p; cases p with | elim _ _ q => cases q; exact ⟨_,_,rfl⟩
  · rintro _ _ ⟨_,_,rfl⟩ p; cases p with | elim _ _ q => cases q; exact ⟨_,_,rfl⟩

theorem different : ¬ Ev (.app generic ident) special := by
  intro h
  have l : Ev (.app (.app generic ident) probe) (fn N (fork N probe z yes)) := by computeEv
  have r : Ev (.app special probe) (fork A probe (fn N z) (fn N yes)) := by computeEv
  have bad := l.symm.trans ((h.app (.refl probe)).trans r)
  simp only [Ev,fn,fork,probe,OneContext.Many.erase] at bad
  obtain ⟨_,a,b⟩ := bad
  obtain ⟨_,_,rfl⟩ := keepLam a
  obtain ⟨_,_,e⟩ := stuck b
  cases e

theorem pointwise (u : Expr) (sh : Shut u) (j : El s.fams u N) :
    Ev (.app (.app generic ident) u) (.app special u) := by
  obtain ⟨i,row,ys,tag,_,ev,vs,_⟩ := j.data Kept3.declared rfl (f := Kept3.n) rfl rfl sh (by simp)
  refine ((Ev.refl _).app ev).trans (Ev.trans ?_ ((Ev.refl _).app ev.symm))
  match i with
  | 0 =>
    cases tag
    cases ys with
    | nil => exact Ev.trans (b := fn N z) (by computeEv) (Ev.symm (by computeEv))
    | cons => cases vs
  | 1 =>
    cases tag
    cases ys with
    | nil => exact Ev.trans (b := fn N yes) (by computeEv) (Ev.symm (by computeEv))
    | cons => cases vs
  | _+2 => cases tag

theorem agrees : Meets s (arr N A) (.app generic ident) special :=
  .each (.refl _) fun u sh j => .same (pointwise u sh j)

theorem transfer {M all K w} (r : At s M all K w special (arr N A)) :
    At s M all K w (.app generic ident) (arr N A) := At.meets agrees r

theorem indices (k : String) (xs ys : List Expr) :
    ¬ Ev (.fam k (.app generic ident :: xs)) (.fam k (special :: ys)) := by
  intro eq
  cases eq.ofFam.2 with | cons e _ => exact different e

#print axioms typed
#print axioms neutral
#print axioms leaf
#print axioms middle
#print axioms last
#print axioms known
#print axioms registered
#print axioms opened
#print axioms escapes
#print axioms different
#print axioms agrees
#print axioms transfer
#print axioms indices
end Shift
namespace Order
open Request5 (test v frame tag)
def one := Empty7.branch (nm "b") (nm "Z") (nm "S")
def two := Empty7.branch (nm "b") (nm "Z") (nm "Z")
def useFn (b : Syn) := Syn.call {} (nm "h") [.lam {} Flip5.params b]
def seq (l r : Syn) := Syn.bind {} none (.wild {}) none (useFn l)
    (.bind {} none (.wild {}) none (useFn r) (nm "Z"))
def src := Syn.bind {} none (.wild {}) none test
    (Empty7.branch (nm "tag") (seq one two) (seq two one))
def trace (u : Expr) := (Reread.check deep src N v (Retry6.atValue u)).toOption.map fun (r,d) =>
    (r,d.waiting.map fun (f : Reread.Waiting) => (f.name,f.body))
theorem request : check deep src N v frame = .error (.open_ tag N [Retry6.slot]) := by cbv
theorem left : trace z = some (z,[(waitName 2,two),(waitName 1,one),(waitName 0,Flip5.flipBody)]) := by cbv
theorem right : trace yes = some (z,[(waitName 2,one),(waitName 1,two),(waitName 0,Flip5.flipBody)]) := by cbv
theorem complete : everywhere 256 (sameBody {} "order" src N z) v frame = .ok ((),frame) := by cbv

#print axioms left
#print axioms right
#print axioms complete
end Order
end Right.Tree10
