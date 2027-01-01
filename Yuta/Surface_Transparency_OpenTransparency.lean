import Yuta.Kernel_FamilyReduction
import Yuta.Kernel_Moves
import Yuta.Kernel_Interchange

namespace PureYuta
open Yuta.Term Yuta.Metatheory Yuta.Admission.Many
def hidden : Hidden Bool := fun _ => none
theorem good : hidden.Good := ⟨nofun,nofun⟩
def Related (s : Yuta.Typing.Sig) (A t : Tup Bool) :=
  ∃ P, Means s.fams hidden.reading hidden.reading A P ∧ P t

variable {s : Yuta.Typing.Sig}
theorem fundamentalBody (decl : Yuta.Typing.Declared s) (closed : s.holes = [])
    {g body a θ} (formed : Yuta.Typing.Formed s g) (typed : Yuta.Typing.Types s g body a)
    (args : Valid s.fams hidden.reading hidden.reading θ g) : Related s (image θ a) (image θ body) := by
  have ad := adequate good.hides decl closed (T := s.fams) fun _ _ e => e
  exact fundamental good.given good.given (fun _ _ h => h) (Regular.of decl.ready)
    closed (θ := {}) (fun _ _ => runGlobal ..) ad _ _ (Nat.le_refl _) (SigMap.actId _)
    typed formed _ args

def sides (θ : Yuta.Admission.Many.Env Bool) (x y : Expr) : Tup Bool :=
  fun i => run (θ i) (if i then y else x)

-- Open semantic equivalence only mentions the input environment and the type.
def OpenEq (s : Yuta.Typing.Sig) (g : Ctx) (a x y : Expr) :=
  ∀ θ, Valid s.fams hidden.reading hidden.reading θ g → Related s (image θ a) (sides θ x y)

end PureYuta

namespace Yuta.Admission.Many.OpenTransparency
open Yuta.Term Yuta.Metatheory
open Yuta.Typing (Sig Types Declared Formed)

theorem plugRun (s : Yuta.Metatheory.Sub) (c x : Expr) :
    run s (Yuta.Term.subst [x] c) = run (Yuta.Metatheory.Sub.put s (run s x)) c := by
  rw [← runPlug,show Yuta.Metatheory.plug [x] = Yuta.Metatheory.Sub.put Expr.var x by funext i; cases i <;> rfl,runRun]
  have eq : run s ∘ Yuta.Metatheory.Sub.put Expr.var x = Yuta.Metatheory.Sub.put s (run s x) := by
    funext i
    cases i with
    | zero => rfl
    | succ i => exact runVar s i
  rw [eq]

variable {d : Sig} {g : Ctx} {x y a c b : Expr} {m : YutaUsage.Grant}
variable (h : Declared d) (shut : d.holes = [])
include h shut

theorem selfRelated (w : Formed d g) (j : Types d g x a) :
    PureYuta.OpenEq d g a x x := by
  intro s v
  unfold PureYuta.sides
  simp only [ite_self]
  exact PureYuta.fundamentalBody h shut w j v

/-- The hole has de Bruijn index zero. The result type may depend on it. -/
theorem compatible (rel : PureYuta.OpenEq d g a x y)
    (w : Formed d (⟨m,a⟩ :: g)) (j : Types d (⟨m,a⟩ :: g) c b)
    (s : Many.Env Bool) (v : Many.Valid d.fams PureYuta.hidden.reading PureYuta.hidden.reading s g) :
    ∃ P, Many.Means d.fams PureYuta.hidden.reading PureYuta.hidden.reading
      (fun i => run (s i) (Yuta.Term.subst [if i then y else x] b)) P ∧
      P (fun i => run (s i) (Yuta.Term.subst [if i then y else x] c)) := by
  obtain ⟨Q,q,r⟩ := rel s v
  simp only [plugRun]
  exact PureYuta.fundamentalBody h shut w j (v.bind q r)

/-- Observable data agree, even if two sides close the free variables
    differently. The enclosing term and its result type can use the hole. -/
theorem observations (rel : PureYuta.OpenEq d g a x y)
    (w : Formed d (⟨m,a⟩ :: g)) (j : Types d (⟨m,a⟩ :: g) c b)
    (first : firstTy d.fams (firstOrder d.fams) (fun _ => false) b = true)
    (s : Many.Env Bool) (v : Many.Valid d.fams PureYuta.hidden.reading PureYuta.hidden.reading s g) :
    ∃ z, Shows d.fams z (erase (run (s false) (Yuta.Term.subst [x] c))) ∧
         Shows d.fams z (erase (run (s true) (Yuta.Term.subst [y] c))) := by
  obtain ⟨P,p,r⟩ := compatible h shut rel w j s v
  simp only [plugRun] at p r ⊢
  let env := Many.bind s (fun i => run (s i) (if i then y else x))
  have ans : Many.Answer d.fams PureYuta.hidden.reading (image env b) :=
    tyAnswer (fun _ _ e => e) (firstFam PureYuta.good.hides h shut fun _ _ e => e) (by simp) first
  obtain ⟨z,hz⟩ := ans P p (image env c) r
  exact ⟨z,hz false,hz true⟩

/-- Conversion after erasing annotations suffices. The two sides may
still close their free variables with different substitutions. -/
theorem relatedOfErased (w : Formed d g) (jx : Types d g x a)
    (eq : Join (erase x) (erase y)) : PureYuta.OpenEq d g a x y := by
  intro s v
  obtain ⟨P,p,r⟩ := selfRelated h shut w jx s v
  refine ⟨P,p,p.closed PureYuta.good.given ?_ r⟩
  intro i
  cases i
  · exact Conv.refl _
  · change Join (erase (run (s true) x)) (erase (run (s true) y))
    rw [eraseRun,eraseRun]
    exact eq.runBoth _

end Yuta.Admission.Many.OpenTransparency
open Yuta.Admission.Many.OpenTransparency
#print axioms observations
#print axioms relatedOfErased

namespace Yuta.Admission.Many.OpenTransparency
open Yuta.Term Yuta.Metatheory
open Yuta.Typing (Sig Types Declared Formed Spends flat frame Budget Maps)
variable {d : Sig} {g : Ctx} {x y a c b : Expr} {m : YutaUsage.Grant}

theorem spends (h : Declared d) {u q : Uses}
    (j : Types d g x a)
    (pay : m.consumes = true → Spends (flat d) g x u)
    (cap : Usage.Upper (frame d g) (times m.weight u))
    (cost : Spends (flat d) (⟨m,a⟩ :: g) c q)
    (hi : Usage.Upper (frame d (⟨m,a⟩ :: g)) q) :
    Spends (flat d) g (Yuta.Term.subst [x] c) (Usage.replaceTop u q) := by
  have sub := Yuta.Typing.plugOne (b := ⟨m,a⟩) j pay cap
  rw [← runPlug]
  exact Yuta.Typing.spendSub h.tidy (Yuta.Typing.flatClosed d) cost sub hi

/-- No precondition about the observations of either filled context. -/
theorem openReplacement (h : Declared d) (shut : d.holes = [])
    (jx : Types d g x a) (jy : Types d g y a)
    (rel : PureYuta.OpenEq d g a x y)
    (w : Formed d (⟨m,a⟩ :: g)) (j : Types d (⟨m,a⟩ :: g) c b)
    (first : firstTy d.fams (firstOrder d.fams) (fun _ => false) b = true)
    (s : Many.Env Bool) (v : Many.Valid d.fams PureYuta.hidden.reading PureYuta.hidden.reading s g)
    (cl : ∀ i, Maps d (s i) g []) :
    ∃ z, Shows d.fams z (run (s false) (Yuta.Term.subst [x] c)) ∧
         Shows d.fams z (run (s true) (Yuta.Term.subst [y] c)) := by
  obtain ⟨z,l,r⟩ := observations h shut rel w j first s v
  exact ⟨z,Moves.Shows.back h shut l (Yuta.Typing.substitution h.tidy (Yuta.Typing.applyOne h.tidy j jx) (cl false)) (.refl _),
    Moves.Shows.back h shut r (Yuta.Typing.substitution h.tidy (Yuta.Typing.applyOne h.tidy j jy) (cl true)) (.refl _)⟩

theorem conversion (h : Declared d) (shut : d.holes = []) (w : Formed d g)
    (jx : Types d g x a) (eq : Join x y) : PureYuta.OpenEq d g a x y :=
  relatedOfErased h shut w jx (eraseJoin eq)
end Yuta.Admission.Many.OpenTransparency
#print axioms openReplacement
#print axioms spends
#print axioms conversion

namespace Yuta.Admission.Many.OpenTransparency
open Yuta.Term Yuta.Metatheory
open Yuta.Typing (Sig Types Declared Formed Maps)
variable {d : Sig} {g : Ctx} {x y a c b : Expr} {m : YutaUsage.Grant}

/-- Self-relatedness of the environment is derived, not requested. -/
theorem diagonal (h : Declared d) (shut : d.holes = [])
    {σ : Yuta.Metatheory.Sub} (cl : Maps d σ g []) :
    Many.Valid d.fams PureYuta.hidden.reading PureYuta.hidden.reading (fun _ => σ) g := by
  intro i z mem
  have r := PureYuta.fundamentalBody h shut .nil (cl i z mem) (θ := fun _ => Expr.var)
    (by intro k e he; simp at he)
  have ii (t : Expr) : image (ι := Bool) (fun _ => Expr.var) t = fun _ => t := by funext k; exact congrFun Yuta.Metatheory.idRun t
  simp only [PureYuta.Related,ii] at r
  exact r

theorem allClosings (h : Declared d) (shut : d.holes = [])
    (jx : Types d g x a) (jy : Types d g y a)
    (rel : PureYuta.OpenEq d g a x y)
    (w : Formed d (⟨m,a⟩ :: g)) (j : Types d (⟨m,a⟩ :: g) c b)
    (first : firstTy d.fams (firstOrder d.fams) (fun _ => false) b = true)
    {σ : Yuta.Metatheory.Sub} (cl : Maps d σ g []) :
    ∃ z, Shows d.fams z (run σ (Yuta.Term.subst [x] c)) ∧ Shows d.fams z (run σ (Yuta.Term.subst [y] c)) :=
  openReplacement h shut jx jy rel w j first (fun _ => σ) (diagonal h shut cl) (fun _ => cl)
end Yuta.Admission.Many.OpenTransparency
#print axioms allClosings

namespace Yuta.Admission.Many.OpenTransparency
open Yuta.Term Yuta.Metatheory
open Yuta.Typing (Sig Types Declared Formed Maps Spends flat frame Budget)
variable {d : Sig} {g : Ctx} {x y a c b : Expr} {m : YutaUsage.Grant}

/-- A resource-compatible replacement. The two expressions have the same
    usage bound. The budget is computed from the hole and the context, not
    by checking either composite. No comparison of outputs is assumed. -/
theorem resourceReplacement (h : Declared d) (shut : d.holes = [])
    (jx : Types d g x a) (jy : Types d g y a) (rel : PureYuta.OpenEq d g a x y)
    (w : Formed d (⟨m,a⟩ :: g)) (j : Types d (⟨m,a⟩ :: g) c b)
    {u q : Uses}
    (px : m.consumes = true → Spends (flat d) g x u)
    (py : m.consumes = true → Spends (flat d) g y u)
    (cap : Usage.Upper (frame d g) (times m.weight u))
    (cost : Spends (flat d) (⟨m,a⟩ :: g) c q)
    (hi : Usage.Upper (frame d (⟨m,a⟩ :: g)) q)
    (budget : Budget (frame d g) (Usage.replaceTop u q))
    (first : firstTy d.fams (firstOrder d.fams) (fun _ => false) b = true) :
    Types d g (Yuta.Term.subst [x] c) (Yuta.Term.subst [x] b) ∧ Types d g (Yuta.Term.subst [y] c) (Yuta.Term.subst [y] b) ∧
    (∃ r, Spends (flat d) g (Yuta.Term.subst [x] c) r ∧ Spends (flat d) g (Yuta.Term.subst [y] c) r ∧ Budget (frame d g) r) ∧
    ∀ σ, Maps d σ g [] → ∃ z, Shows d.fams z (run σ (Yuta.Term.subst [x] c)) ∧
      Shows d.fams z (run σ (Yuta.Term.subst [y] c)) :=
  ⟨Yuta.Typing.applyOne h.tidy j jx,Yuta.Typing.applyOne h.tidy j jy,
    ⟨_,spends h jx px cap cost hi,spends h jy py cap cost hi,budget⟩,
    fun _ cl => allClosings h shut jx jy rel w j first cl⟩
end Yuta.Admission.Many.OpenTransparency
#print axioms resourceReplacement
