import Yuta.Kernel.Reduction
import Yuta.Kernel.Iota
namespace Yuta.Metatheory
open Yuta.Term Expr
def atDepth (s : Sub) : Action := fun d i => lift d (s i)
def run (s : Sub) := mapVars (atDepth s) 0
def raises (s : Sub) : Nat → Sub
  | 0 => s
  | n+1 => up (raises s n)
def plug (xs : List Expr) : Sub := fun i => (xs[i]?).getD (.var (i-xs.length))

@[simp] theorem runVar (s : Sub) (i) : run s (.var i) = s i := by
  simp [run,mapVars,atDepth,lift_zero]

theorem runShift (k : Nat) : run (fun i => var (i+k)) = lift k := by
  have h : atDepth (fun i => var (i+k)) = shift k := by
    funext d i
    simp [atDepth,shift,lift,mapVars]
  unfold run
  rw [h]
  rfl

theorem runPlug (xs) : run (plug xs) = Yuta.Term.subst xs := by
  have h : atDepth (plug xs) = replace xs := by
    funext d i
    unfold atDepth plug replace
    cases xs[i]? <;> simp [lift,mapVars]
  unfold run
  rw [h]
  rfl

theorem under (s : Sub) (k : Nat) (t : Expr) :
    mapVars (atDepth s) k (lift k t) = lift k (run s t) := by
  let h : Action := fun d i => atDepth s (d+k) i
  have a : ∀ d i, mapVars (atDepth s) (d+k) (shift k d i) = h d i := by
    intro d i
    simp [shift,mapVars,show ¬i+k+d < d+k by omega,show i+k+d-(d+k) = i by omega,h]
  have b : ∀ d i, mapVars (shift k) (d+0) (atDepth s d i) = h d i := by
    intro d i
    have eq : ∀ j l, mapVars (shift k) (j+d) (shift d j l) = shift (d+k) j l := by
      intro j l
      simp [shift,mapVars,show ¬l+d+j < j+d by omega,show l+d+j-(j+d) = l by omega]
      <;> omega
    have F := fusion (shift d) (shift k) (shift (d+k)) d eq (s i) 0
    rw [Nat.zero_add] at F
    exact F
  have F := fusion (shift k) (atDepth s) h k a t 0
  rw [Nat.zero_add] at F
  exact F.trans (fusion (atDepth s) (shift k) h 0 b t 0).symm

theorem runRun (s r : Sub) (t : Expr) : run s (run r t) = run (run s ∘ r) t :=
  fusion (atDepth r) (atDepth s) (atDepth (run s ∘ r)) 0 (fun d i => under s d (r i)) t 0

theorem runUnder (s : Sub) (k : Nat) : run (raises s k) = mapVars (atDepth s) k := by
  have e : ∀ d i, mapVars (atDepth s) (d+k) (shift 0 d i) = atDepth (raises s k) d i := by
    intro d i
    induction k generalizing d i with
    | zero => simp [raises,shift,mapVars,show ¬ i+d < d by omega]
    | succ k ih =>
      cases i with
      | zero => simp [raises,up,shift,mapVars,atDepth,lift]
      | succ i =>
        have a := ih (d+1) i
        rw [show d+1+k = d+(k+1) by omega] at a
        unfold shift at a ⊢
        rw [show i.succ+0+d = i+0+(d+1) by omega,a]
        simp [raises,up,atDepth,lift_add,Nat.add_comm]
  funext t
  have h := fusion (shift 0) (atDepth s) (atDepth (raises s k)) k e t 0
  rw [Nat.zero_add,show mapVars (shift 0) 0 t = t from lift_zero t] at h
  exact h.symm

theorem runLift (s : Sub) (k : Nat) (t : Expr) :
    run (raises s k) (lift k t) = lift k (run s t) := by rw [runUnder,under]

theorem runSub (s : Sub) (xs : List Expr) (t : Expr) :
    run s (Yuta.Term.subst xs t) = Yuta.Term.subst (xs.map (run s)) (run (raises s xs.length) t) := by
  rw [← runPlug,← runPlug,runRun,runRun]
  congr 1
  funext i
  have e : raises s xs.length i = mapVars (atDepth s) xs.length (.var i) := by
    rw [← runUnder,runVar]
  simp only [Function.comp_apply,e,mapVars]
  by_cases h : i < xs.length
  · simp [h,runVar,plug]
  · have c := cancel (xs.map (run s)) 0 (s (i-xs.length))
    rw [List.length_map,Nat.add_zero,lift_zero] at c
    rw [ite_eq_right h,runPlug]
    unfold plug
    rw [List.getElem?_eq_none (Nat.le_of_not_gt h)]
    simp only [Option.getD_none,runVar]
    exact c.symm

/-- Identity substitution is the zero shift. -/
theorem idRun : run Expr.var = id :=
  (runShift 0).trans (funext lift_zero)

@[simp] theorem runEmpty : Yuta.Term.subst [] = id := by
  rw [← runPlug,show plug [] = Expr.var by funext i; simp [plug],idRun]

private theorem oneBinder (s : Sub) :
    mapVars (atDepth s) 1 = mapVars (atDepth (up s)) 0 := (runUnder s 1).symm

private theorem twoBinders (s : Sub) :
    mapVars (atDepth s) 2 = mapVars (atDepth (up (up s))) 0 := (runUnder s 2).symm

@[simp] theorem runUniv (s : Sub) (l : Nat) :
    run s (.univ l) = .univ l := by
  simp only [run,mapVars]

@[simp] theorem runGlobal (s : Sub) (key : String) :
    run s (.global key) = .global key := by
  simp only [run,mapVars]

@[simp] theorem runPi (s : Sub) (k : YutaUsage.Calls) (b : YutaUsage.Mode) (a : Expr) (t1 : Expr) :
    run s (.pi k b a t1) = .pi k b (run s a) (run (up s) t1) := by
  simp only [run,mapVars,Nat.zero_add,oneBinder]

@[simp] theorem runSigma (s : Sub) (b : YutaUsage.Mode) (c : YutaUsage.Mode) (a : Expr) (t1 : Expr) :
    run s (.sigma b c a t1) = .sigma b c (run s a) (run (up s) t1) := by
  simp only [run,mapVars,Nat.zero_add,oneBinder]

@[simp] theorem runLam (s : Sub) (k : YutaUsage.Calls) (b : YutaUsage.Mode) (a : Expr) (t1 : Expr) :
    run s (.lam k b a t1) = .lam k b (run s a) (run (up s) t1) := by
  simp only [run,mapVars,Nat.zero_add,oneBinder]

@[simp] theorem runApp (s : Sub) (f : Expr) (x : Expr) :
    run s (.app f x) = .app (run s f) (run s x) := by
  simp only [run,mapVars]

@[simp] theorem runPack (s : Sub) (a : Expr) (x : Expr) (y : Expr) :
    run s (.pack a x y) = .pack (run s a) (run s x) (run s y) := by
  simp only [run,mapVars]

@[simp] theorem runSplit (s : Sub) (x : Expr) (m1 : Expr) (t2 : Expr) :
    run s (.split x m1 t2) = .split (run s x) (run (up s) m1) (run (up (up s)) t2) := by
  simp only [run,mapVars,Nat.zero_add,oneBinder,twoBinders]

@[simp] theorem runIntro (s : Sub) (key : String) (j : Nat) (xs : List Expr) :
    run s (.intro key j xs) = .intro key j (xs.map (run s)) := by
  simp only [run,mapVars]

@[simp] theorem runFam (s : Sub) (key : String) (xs : List Expr) :
    run s (.fam key xs) = .fam key (xs.map (run s)) := by
  simp only [run,mapVars]

@[simp] theorem runElim (s : Sub) (key : String) (p : Routes) (m : Expr) (bs : List Expr) (x : Expr) :
    run s (.elim key p m bs x) = .elim key p (run s m) (bs.map (run s)) (run s x) := by
  simp only [run,mapVars]

def openPair (s : Expr) : Sub
  | 0 => .pack (lift 2 s) (.var 1) (.var 0)
  | i+1 => .var (i+2)

theorem exposePair_run (s : Expr) : exposePair s = run (openPair s) := by
  unfold exposePair run
  congr 1
  funext d i
  cases i with
  | zero =>
    simp [atDepth,openPair,mapVars,lift]
    exact (lift_add 2 d s).symm
  | succ i => simp [atDepth,openPair,mapVars,lift]

theorem openPair_lift (P a : Expr) : run (openPair P) (lift 1 a) = lift 2 a := by
  rw [← runShift,runRun,← runShift]
  congr 1; funext i; simp [openPair]

theorem openPair_second (B : Expr) :
    Yuta.Term.subst [.var 1] (run (up (fun i => .var (i+2))) B) = lift 1 B := by
  rw [← runPlug,runRun,← runShift]
  congr 1
  funext i
  cases i with
  | zero => simp [plug,up]
  | succ i => simp [up,lift,mapVars,plug,run,atDepth]

theorem runExpose (s : Sub) (a m : Expr) :
    run (up (up s)) (exposePair a m) = exposePair (run s a) (run (up s) m) := by
  rw [exposePair_run,exposePair_run,runRun,runRun]
  congr 1
  funext i
  cases i with
  | zero =>
    have h : run (up (up s)) (lift 2 a) = lift 2 (run s a) := runLift s 2 a
    simp only [Function.comp_apply,openPair,up,runVar]
    rw [runPack,h,runVar,runVar]
    simp [up,lift,mapVars]
  | succ i =>
    simp only [Function.comp_apply,up,openPair_lift]
    change run (up (up s)) (.var (i+2)) = _
    rw [runVar,up,up,lift_add]

theorem runApps (s : Sub) (m : Expr) (xs : List Expr) :
    run s (apps m xs) = apps (run s m) (xs.map (run s)) := mapApps _ _ _ _

def onBinder (s : Sub) (b : Binder) : Binder := ⟨b.mode,run s b.ty⟩
def tel (s : Sub) : Ctx → Ctx
  | [] => []
  | b::bs => onBinder s b :: tel (up s) bs

end Yuta.Metatheory
