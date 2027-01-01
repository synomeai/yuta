import Yuta.Kernel_ResidualBudget

namespace Yuta.Decision.Total.Probe
open Yuta.Typing (TypesWith Listed Normal)
open Yuta.Typing.Ordered (asSig)
open Yuta.Term Yuta.Metatheory YutaUsage

def a := Expr.univ 1
def k := Expr.univ 0
def x := Expr.var 0
def er := Grant.erased
def goal := Expr.sigma er lin a a
def ctx (m : Grant) : Ctx := [⟨m,a⟩]
def unused := Expr.pack goal k k
def once := Expr.pack goal k x
def hidden := Expr.pack goal x k

variable {m : Grant} {as ts : List Expr}

private theorem formed (m : Grant) : Formed {} (ctx m) := .cons .nil (.univ (l := 1))

private theorem frame (m : Grant) : FrameOK {} (ctx m) := by
  refine ⟨trivial,?_,Yuta.Metatheory.zero,?_⟩
  · unfold Yuta.Typing.MayShare; split
    · exact ⟨_,⟨.nil,⟨_,.univ (l := 1)⟩,.refl,fun p =>
        Compute.starSettled p (by simp [a,Compute.settled])⟩,trivial⟩
    · trivial
  · change Allow _ _ _ (.univ 1) _; rw [Allow]; rfl

private theorem value (m : Grant) : Joint {} (ctx m) (ctx m) true x a (delta 0) := by
  have z := Joint.var (d := {}) (g := ctx m) (h := ctx m) (l := true) (i := 0)
    (b := ⟨m,a⟩) rfl rfl
  simpa [x,a,Yuta.Term.lift,mapVars] using z

private theorem pack {t s u v}
    (p : Joint {} (ctx m) (ctx m) true t a u) (q : Joint {} (ctx m) (ctx m) true s a v) :
    Factor {} (ctx m) goal (.pack goal t s)
      (plus (times er.weight u) (plus (times lin.weight v) Yuta.Metatheory.zero)) := by
  have j : Joint {} (ctx m) (ctx m) false goal (.univ 2) Yuta.Metatheory.zero :=
    .sigma (by simp [Yuta.Typing.MayShare,er,Grant.erased]) (by simp [Yuta.Typing.MayShare,lin,Grant.linear])
      (.univ (n := 1)) (.univ (n := 1))
  have ty : TypeOf {} (ctx m) goal := ⟨_,j.project.1⟩
  have norm : Normal (TypesWith Listed (asSig {})) (ctx m) goal goal :=
    ⟨formed m,ty,.refl,fun r => Compute.starSettled r (by simp [goal,a,Compute.settled])⟩
  apply factor_joint.mpr
  refine ⟨formed m,ty,frame m,⟨_,j.project.2⟩,?_⟩
  exact Joint.pack (x := t) (y := s) (u := u) (v := v) j (.refl _) norm
    (by rw [runEmpty]; exact p) (by simp only [a,Yuta.Term.subst,mapVars]; exact q)

def remainingAt (p : Prepared {} (ctx m) as ts) := remaining m (p.used 0)

private theorem observe (p : Prepared {} (ctx m) as ts) {t u}
    (f : Factor {} (ctx m) goal t u) {z : D} (h : u 0 = z) :
    finishBatch p [goal] [t] = true ↔ FitsRest (remainingAt p) z := by
  subst z
  have q : Factors {} (ctx m) [goal] [t] u := by simpa using Factors.cons f .nil
  rw [finish_eq,append_iff p.built p.proof q (by simp),remainingAt,remaining_iff]
  constructor
  · exact fun b => b ⟨0,by exact Nat.zero_lt_succ 0⟩
  · intro b i
    have hi : i.val < 1 := i.isLt
    have : i = ⟨0,by exact Nat.zero_lt_succ 0⟩ := Fin.ext (show i.val = 0 by omega)
    subst i; exact b

def results (p : Prepared {} (ctx m) as ts) :=
  (finishBatch p [goal] [unused], finishBatch p [goal] [once], finishBatch p [goal] [.pack goal x x], finishBatch p [goal] [hidden])

theorem realizes (p : Prepared {} (ctx m) as ts) : results p = probes (remainingAt p) := by
  have c : Joint {} (ctx m) (ctx m) true k a Yuta.Metatheory.zero := .univ
  have same {u v : D} (h : u.get 0 = v.get 0 ∧ u.get 1 = v.get 1) : u = v :=
    Grade.ext (Fin.forall_fin_two.mpr h)
  unfold results probes
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  all_goals apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
  · exact observe p (pack c c) (same ⟨rfl,rfl⟩)
  · exact observe p (pack c (value m)) (same ⟨rfl,rfl⟩)
  · exact observe p (pack (value m) (value m)) (same ⟨rfl,rfl⟩)
  · exact observe p (pack (value m) c) (same ⟨rfl,rfl⟩)

theorem exactTests {n : Grant} {bs rs : List Expr}
    (p : Prepared {} (ctx m) as ts) (q : Prepared {} (ctx n) bs rs) :
    results p = results q ↔ ∀ y, Fits m (p.used 0 + y) ↔ Fits n (q.used 0 + y) := by
  rw [realizes,realizes,probes_exact]
  simp only [remainingAt,funext_iff,eq_iff_iff,remaining_iff]

#print axioms exactTests

def start (m : Grant) : Prepared {} (ctx m) [] [] := ⟨builtEmpty,Yuta.Metatheory.zero,.nil⟩
theorem restricted :
    let l := results (start .index)
    let r := results (start (.ghostReuse))
    l.1 = r.1 ∧ l.2.1 = r.2.1 ∧ l.2.2 ≠ r.2.2 := by
  dsimp only
  rw [realizes,realizes]
  decide
#print axioms restricted
end Yuta.Decision.Total.Probe
