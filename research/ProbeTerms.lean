import research.ResourceSeparation
import research.AdmissionPreservation

namespace Yuta.Decision.Total.Probe
open Yuta.Term Yuta.Metatheory YutaUsage

def a := Expr.univ 1
def k := Expr.univ 0
def x := Expr.var 0
def er := Mode.pass .erased
def goal := Expr.sigma er lin a a
def ctx (m : Mode) : Ctx := [⟨m,a⟩]
def unused := Expr.pack goal k k
def once := Expr.pack goal k x
def hidden := Expr.pack goal x k

variable {m : Mode} {as ts : List Expr}

private theorem formed (m : Mode) : Formed {} (ctx m) := .cons .nil (.univ (l := 1))

private theorem frame (m : Mode) : FrameOK {} (ctx m) := by
  refine ⟨trivial,?_,Yuta.Metatheory.zero,?_⟩
  · unfold MayShare; split
    · exact ⟨_,⟨.nil,⟨_,.univ (l := 1)⟩,.refl,fun p =>
        Compute.starSettled p (by simp [a,Compute.settled])⟩,trivial⟩
    · trivial
  · change Allow _ _ _ (.univ 1) _; rw [Allow]; rfl

private theorem value (m : Mode) : Unified {} (ctx m) x a (delta 0) := by
  have z := Joint.var (d := {}) (g := ctx m) (h := ctx m) (l := true) (i := 0)
    (b := ⟨m,a⟩) rfl rfl
  simpa [x,a,Yuta.Term.lift,mapVars] using z

private theorem pack {t s u v}
    (p : Unified {} (ctx m) t a u) (q : Unified {} (ctx m) s a v) :
    Factor {} (ctx m) goal (.pack goal t s)
      (plus (times er.weight u) (plus (times lin.weight v) Yuta.Metatheory.zero)) := by
  have j : Joint {} (ctx m) (ctx m) false goal (.univ 2) Yuta.Metatheory.zero :=
    .sigma (by simp [MayShare,er]) (by simp [MayShare,lin])
      (.univ (n := 1)) (.univ (n := 1))
  have ty : TypeOf {} (ctx m) goal := ⟨_,j.project.1⟩
  have norm : Normal {} (ctx m) goal goal :=
    ⟨formed m,ty,.refl,fun r => Compute.starSettled r (by simp [goal,a,Compute.settled])⟩
  apply factor_unified.mpr
  refine ⟨formed m,ty,frame m,⟨_,j.project.2⟩,?_⟩
  exact Joint.pack (x := t) (y := s) (u := u) (v := v) j (.refl _) norm
    (by rw [runEmpty]; exact p) (by simp only [a,Yuta.Term.subst,mapVars]; exact q)

def remainingAt (p : Prepared {} (ctx m) as ts) := remaining m (p.used 0)

private theorem observe (p : Prepared {} (ctx m) as ts) {t u}
    (f : Factor {} (ctx m) goal t u) :
    finishBatch p [goal] [t] = true ↔ FitsRest (remainingAt p) (u 0) := by
  have q : Factors {} (ctx m) [goal] [t] u := by simpa using Factors.cons f .nil
  rw [finish_eq,append_iff p.built p.proof q (by simp),remainingAt,remaining_iff]
  constructor
  · exact fun b => b ⟨0,by exact Nat.zero_lt_succ 0⟩
  · intro b i
    have hi : i.val < 1 := i.isLt
    have : i = ⟨0,by exact Nat.zero_lt_succ 0⟩ := Fin.ext (show i.val = 0 by omega)
    subst i; exact b
private theorem amount {u v : D} (a : u.get 0 = v.get 0) (b : u.get 1 = v.get 1) : u = v := by
  apply Grade.ext
  intro i
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
  · exact a
  · exact b

private theorem observeAs (p : Prepared {} (ctx m) as ts) {t u}
    (f : Factor {} (ctx m) goal t u) {z : D} (h : u 0 = z) :
    finishBatch p [goal] [t] = true ↔ FitsRest (remainingAt p) z := by
  rw [← h]; exact observe p f


def results (p : Prepared {} (ctx m) as ts) :=
  (finishBatch p [goal] [unused], finishBatch p [goal] [once], finishBatch p [goal] [hidden])

theorem realizes (p : Prepared {} (ctx m) as ts) : results p = probes (remainingAt p) := by
  have c : Unified {} (ctx m) k a Yuta.Metatheory.zero := .univ
  unfold results probes
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  all_goals apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
  · exact observeAs p (pack c c) (amount rfl rfl)
  · exact observeAs p (pack c (value m)) (amount rfl rfl)
  · exact observeAs p (pack (value m) c) (amount rfl rfl)

theorem exactTests {n : Mode} {bs rs : List Expr}
    (p : Prepared {} (ctx m) as ts) (q : Prepared {} (ctx n) bs rs) :
    results p = results q ↔ ∀ y, Fits m (p.used 0 + y) ↔ Fits n (q.used 0 + y) := by
  rw [realizes,realizes,← contract_exact]
  exact ⟨distinguish _ _ (remainingPlain _ _) (remainingPlain _ _),congrArg probes⟩

#print axioms exactTests
end Yuta.Decision.Total.Probe

namespace Yuta.Decision.Total.Probe
open Yuta.Term Yuta.Metatheory YutaUsage
def start (m : Mode) : Prepared {} (ctx m) [] [] := ⟨builtEmpty,Yuta.Metatheory.zero,.nil⟩
theorem restricted :
    let l := results (start .index)
    let r := results (start (.pass .ghostReuse))
    l.1 = r.1 ∧ l.2.1 = r.2.1 ∧ l.2.2 ≠ r.2.2 := by
  dsimp only
  rw [realizes,realizes]
  decide
#print axioms restricted
end Yuta.Decision.Total.Probe
