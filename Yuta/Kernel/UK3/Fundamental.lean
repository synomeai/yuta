import Yuta.Kernel.UK3.Elimination

-- Every typing rule respects the interpretation, for the whole syntax except
-- global names, which are expanded beforehand.
namespace UK3
open UK2 Expr

-- Each variable is replaced by a member of the interpretation of its type.
def Valid (M : Model) (s : Sub) (g : Ctx) := ∀ (i : Nat) (b : Binder), g[i]? = some b →
  ∃ P, Means M (run s (lift (i+1) b.ty)) P ∧ P (s i)

def snoc (s : Sub) (x : Expr) : Sub
  | 0 => x
  | i+1 => s i

theorem snocLift (s : Sub) (x t : Expr) : run (snoc s x) (lift 1 t) = run s t := by
  rw [← runShift,runRun]; congr 1; funext i; simp [snoc]

theorem snocUp (s : Sub) (x t : Expr) :
    UK2.subst [x] (run (up s) t) = run (snoc s x) t := by
  rw [← runPlug,runRun]; congr 1; funext i
  cases i with
  | zero => simp [up,plug,snoc]
  | succ i =>
    simp only [Function.comp_apply,up,snoc]
    rw [runPlug]
    have h := cancel [x] 0 (s i)
    rw [lift_zero] at h
    exact h

theorem snocTwo (s : Sub) (x y t : Expr) :
    UK2.subst [y,x] (run (up (up s)) t) = run (snoc (snoc s x) y) t := by
  rw [← runPlug,runRun]; congr 1; funext i
  match i with
  | 0 => simp [up,plug,snoc]
  | 1 => simp [up,plug,snoc,lift,mapVars]
  | i+2 =>
    simp only [Function.comp_apply,up,snoc]
    rw [runPlug,lift_add]
    have h := cancel [y,x] 0 (s i)
    rw [lift_zero] at h
    exact h

theorem Valid.snoc {M s g a b x P} (v : Valid M s g) (h : Means M (run s a) P) (m : P x) :
    Valid M (UK3.snoc s x) (⟨b,a⟩::g) := by
  intro i c e
  cases i with
  | zero => cases e; exact ⟨P,by rw [Nat.zero_add,snocLift]; exact h,m⟩
  | succ i =>
    obtain ⟨Q,q,n⟩ := v i c e
    refine ⟨Q,?_,n⟩
    rw [show lift (i+1+1) c.ty = lift 1 (lift (i+1) c.ty) from (lift_add _ _ _).symm,snocLift]
    exact q

theorem SN.binder {a : Expr} (f : Expr → Expr → Expr) {e : Expr} (sa : SN a) (se : SN e)
    (inv : ∀ {a e u}, Red (f a e) u → (∃ a', u = f a' e ∧ Red a a') ∨ (∃ e', u = f a e' ∧ Red e e')) :
    SN (f a e) := by
  induction sa generalizing e with
  | intro a ha ia =>
    induction se with
    | intro e he ie =>
      refine .intro _ fun u r => ?_
      rcases inv r with ⟨_,rfl,k⟩ | ⟨_,rfl,k⟩
      · exact ia _ k (.intro _ he)
      · exact ie _ k

theorem SN.triple {s x y : Expr} (hs : SN s) (hx : SN x) (hy : SN y) : SN (.pack s x y) := by
  induction hs generalizing x y with
  | intro s hs is =>
    induction hx generalizing y with
    | intro x hx ix =>
      induction hy with
      | intro y hy iy =>
        refine .intro _ fun u r => ?_
        cases r with
        | packS r => exact is _ r (.intro _ hx) (.intro _ hy)
        | packL r => exact ix _ r (.intro _ hy)
        | packR r => exact iy _ r

theorem SN.constructor {xs : List Expr} (h : ∀ x ∈ xs, SN x) (key : String) (j : Nat) :
    SN (.intro key j xs) := by
  have q := SN.family h ""
  clear h
  generalize e : Expr.fam "" xs = w at q
  induction q generalizing xs with
  | intro w _ ih =>
    subst e
    refine .intro _ fun u r => ?_
    cases r with
    | intro r => exact ih _ (.fam (key := "") r) rfl

theorem Reds.packParts {s x y s' x' y'} (h : Reds (.pack s x y) (.pack s' x' y')) :
    Reds s s' ∧ Reds x x' ∧ Reds y y' := by
  generalize e : Expr.pack s x y = t at h
  generalize e' : Expr.pack s' x' y' = u at h
  induction h generalizing s x y with
  | refl => subst e; cases e'; exact ⟨.refl,.refl,.refl⟩
  | cons r _ ih =>
    subst e
    cases r with
    | packS r => obtain ⟨a,b,c⟩ := ih rfl e'; exact ⟨.cons r a,b,c⟩
    | packL r => obtain ⟨a,b,c⟩ := ih rfl e'; exact ⟨a,.cons r b,c⟩
    | packR r => obtain ⟨a,b,c⟩ := ih rfl e'; exact ⟨a,b,.cons r c⟩

theorem Candidate.split {Q : Pred} (c : Candidate Q) {x m e} (sx : SN x) (sm : SN m) (se : SN e)
    (h : ∀ s u v, Reds x (.pack s u v) → Q (UK2.subst [v,u] e)) : Q (.split x m e) := by
  induction sx generalizing m e with
  | intro x hx ix =>
    induction sm generalizing e with
    | intro m hm im =>
      induction se with
      | intro e he ie =>
        refine c.expand rfl fun u r => ?_
        cases r with
        | pair => exact h _ _ _ .refl
        | splitX r => exact ix _ r (.intro _ hm) (.intro _ he) fun s u v w => h s u v (.cons r w)
        | splitM r => exact im _ r (.intro _ he) h
        | splitT r => exact ie _ r fun s u v w => c.many (h s u v w) (r.par.inst (.same _)).reds

section
variable {M : Model} (good : M.Good)
include good

omit good in
theorem reflectPlug {xs : List Expr} {t : Expr} (h : SN (UK2.subst xs t)) : SN t :=
  h.reflect _ fun r => by rw [← runPlug]; exact r.run _

omit good in
theorem Args.strong {I : Expr → Pred → Prop} (c : ∀ A P, I A P → Candidate P) {seen bs xs}
    (h : Args I seen bs xs) : ∀ x ∈ xs, SN x := by
  induction h with
  | nil => simp
  | cons a b _ ih => exact List.forall_mem_cons.mpr ⟨(c _ _ a).strong b,ih⟩

-- Binding a variable in a type of level l.
theorem Level.open {l a P} (h : Level M l a) (p : Means M a P) :
    SN a ∧ Candidate P ∧ ∀ m, l ≤ m → Interp M (Level M) (· < m) M.known a P := by
  obtain ⟨s,Q,q,z⟩ := h.means
  cases p.unique good q
  exact ⟨s,q.candidate good,z⟩

end
end UK3
