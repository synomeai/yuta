import Yuta.Ownership_ExecutionCommon

namespace Projection
open Yuta.Term Yuta.Metatheory Yuta.Admission Yuta.Memory Yuta.Memory.Model

/-- One cut between kernel reduction and running the erased term.
The bill belongs to the residual term, not necessarily to its source. -/
def AtCut (D : Fams) (e : Expr) (p : Program) :=
  (∃ bill tree, Yuta.Typing.Spends (Yuta.Typing.flat D.sig) [] e bill ∧
    Paid (Yuta.Typing.flat D.sig) [] e tree bill ∧ Mask bill tree.lower.uses ∧
    tree.lower.program = p) ∧ Guarantees D.sig e p

-- Generalize the entry point of Memory.acceptedEval and Memory.certify
-- to any closed checked term. There is one Paid derivation throughout.
theorem project {D : Fams} {e : Expr} {bill : Uses} (tab : Tabled D)
    (ck : Checked D e) (sp : Yuta.Typing.Spends (Yuta.Typing.flat D.sig) [] e bill) :
    AllResults D.sig e (AtCut D e) := by
  obtain ⟨r,paid⟩ := erasePaid (by simp [Yuta.Typing.flat,tab.table.2.closed]) sp
  have gen : Compiles D.sig e r.lower.program := ⟨_,paid.tree.lower,rfl⟩
  refine ⟨⟨_,gen⟩,fun p other => ?_⟩
  rw [compiled_unique tab.table.2.ready.tidy other gen]
  refine ⟨⟨bill,r,sp,paid,by rw [Tree.use]; exact paid.tracks,rfl⟩,?_⟩
  obtain ⟨_,typed⟩ := ck.has
  have sn := tab.table.2.ready.strong .nil typed
  let b : Book := ⟨[],Expr.var,Expr.var⟩
  have task : Task D e := (fullEval tab sn).1
  obtain ⟨c,v,w,_,sound,red,pt,future⟩ :=
    task (σ := Expr.var) (b := b) (r := []) (by simp [idRun]) paid
      (by intro i x h; simp at h)
      ⟨rfl,fun i hit => by rw [paid.scoped i (Nat.zero_le _)] at hit; contradiction⟩
      (by simp [SoundBook,b]) ck
  have ev := future _ _ (.refl _)
  obtain ⟨hist,tr,links⟩ := evalTrace ev
  have plan := tr.scheduled
  obtain ⟨n,h,stop,ledger⟩ := tr.terminates
  refine ⟨Model.safe plan,fun _ _ _ f => noLeaks plan f,?_,plan,c.terms,c.ty,
    ⟨r,c.objs,v,paid.tree,rfl,ev,sound.typed,fun i => (links i).1⟩,?_⟩
  · obtain ⟨k,nf,f⟩ := Compute.ends sn
    obtain ⟨toNF,normal⟩ := Compute.correct (f k (Nat.le_refl _))
    have link := (links n).1
    rw [stop] at link
    exact ⟨n,h,v,w,nf,stop,⟨_,_,⟨_,sound.typed,link⟩,pt.1,fun _ x => ledger.target x⟩,
      red,Surface.Machine.meets red toNF normal,k,f⟩
  · exact fun j => ⟨⟨_,sound.typed,(links j).1⟩,(links j).2,fun _ _ hit =>
      uniqueReference plan j (fun i _ => (links i).2) hit⟩

theorem cut {D : Fams} {is t a u e} (tab : Tabled D) (built : Built D is)
    (whole : Whole is) (ok : TermOK D (scope is) t a u)
    (steps : Star ((scope is).at_ t) e) : AllResults D.sig e (AtCut D e) := by
  obtain ⟨typed,sh,_,spent,_⟩ := built.safe tab.table.2 ok steps
  rw [wholeCtx whole] at typed sh spent
  exact project tab ⟨⟨_,typed⟩,sh⟩ spent

-- The reference display must work for every successful load, not just
-- the particular value chosen in the termination theorem.
def Displays {D : Fams} (T : Table D) (mod : Yuta.Admission.Module D) (t : Expr) (h : Heap) (x : Value) :=
  ∀ m l v b, Surface.Machine.loadAt T.ready m mod t = .ok v →
    Surface.Machine.viewAt (Surface.Machine.families D.sig) l v = .ok b →
    Reads h x (Common.dataOf b)

def Coherent {D : Fams} (T : Table D) (mod : Yuta.Admission.Module D) (t : Expr) :=
  let source := (scope mod.items).at_ t
  ∃ nf, Star source nf ∧ Compute.settled nf = true ∧
    ∀ e, Star source e → AllResults D.sig e (fun p =>
      AtCut D e p ∧ (∃ k, ∀ m ≥ k, computeAt m e = .ok nf) ∧
      ∃ n h x w, Yuta.Memory.run n (init p) = .done h x ∧
        Represents D.sig p h x w ∧ Star w nf ∧ Displays T mod t h x)

-- Pick the normal form BEFORE the cut, the compiler result and all fuel bounds.
theorem uniform {D : Fams} {t a u} (tab : Tabled D) (mod : Yuta.Admission.Module D)
    (whole : Whole mod.items) (ok : TermOK D (scope mod.items) t a u) :
    Coherent tab.table.2 mod t := by
  unfold Coherent
  dsimp only
  obtain ⟨v,nf,⟨k,load⟩,path,norm,_,views⟩ := Surface.Machine.runs tab.table.2 mod whole ok
  refine ⟨nf,path,norm,fun e steps => (cut tab mod.built whole ok steps).map ?_⟩
  intro p proof
  obtain ⟨n,h,x,w,z,done,rep,red,last,j,comp⟩ := proof.2.2.2.1
  have eq := Compute.starSettled (Surface.Machine.meets (steps.trans (red.trans last)) path norm)
    (Compute.correct (comp j (Nat.le_refl _))).2
  subst z
  refine ⟨proof,⟨j,comp⟩,n,h,x,w,done,rep,last,?_⟩
  intro m l y b loaded shown
  have same := Surface.Machine.Agree.load tab.table.2 mod t m k y v loaded (load k (Nat.le_refl _))
  subst y
  apply rep.read
  obtain ⟨terms,ty,typed,says,live⟩ := rep
  exact Common.projects (D := D) typed (fun i m => live i (.tail _ m)) l says
    (fun i e => live i (by simp [e])) last ((views l b).mp shown)

theorem fromChecker (d : Surface.Kernel) {t ty} (ok : d.accepts t ty = true)
    (whole : Whole d.module.items) :
    Coherent d.log.tabled.table.2 d.module (d.entry t) := by
  obtain ⟨_,yes⟩ := d.acceptedTerm ok
  rw [d.module.eq] at yes
  exact uniform d.log.tabled d.module whole yes

namespace Limits
-- The two different normal forms even have the same type and bill.
def piTy (k : YutaUsage.Calls) := Expr.pi k linear (.univ 0) (.univ 0)

theorem forgotten (D : Fams) (k : YutaUsage.Calls) :
    Yuta.Typing.Types D.sig [] (piTy k) (.univ 1) ∧
    Shown D [] (piTy k) ∧ Yuta.Typing.Spends (Yuta.Typing.flat D.sig) [] (piTy k) zero ∧
    TreeOf D.sig (piTy k) .imm ∧ computeAt 8 (piTy k) = .ok (piTy k) := by
  exact ⟨.pi .univ .univ,.pi (by intro h; contradiction) .univ .univ,.pi,.pi,rfl⟩

-- No function of the erased tree, result type and use vector can
-- reconstruct kernel normalization, even on this closed fragment.
theorem noRecovery (D : Fams) :
    ¬ ∃ f : Tree → Expr → Uses → Expr, ∀ t a u r nf,
      Yuta.Typing.Types D.sig [] t a → Shown D [] t →
      Yuta.Typing.Spends (Yuta.Typing.flat D.sig) [] t u → TreeOf D.sig t r →
      computeAt 8 t = .ok nf → f r a u = nf := by
  rintro ⟨f,h⟩
  have eq (k) : f .imm (.univ 1) zero = piTy k := by
    obtain ⟨j,s,u,r,c⟩ := forgotten D k
    exact h _ _ _ _ _ j s u r c
  cases (eq .once).symm.trans (eq .many)

def idFn := Expr.lam .once linear (.univ 1) (.var 0)
def call := Expr.app idFn (.univ 0)
def idTree := Tree.fn .once linear (.univ 1) (.var 0) (.var 0)
def before := (Tree.call idTree (.cons .imm .nil)).lower.program
def after := Tree.imm.lower.program

theorem fnType (s : Yuta.Typing.Sig) :
    Yuta.Typing.Types s [] idFn (.pi .once linear (.univ 1) (.univ 1)) := by
  apply Yuta.Typing.Derivation.lam .univ
  simpa [lift,mapVars] using (Yuta.Typing.Derivation.var (d := s) (g := [⟨linear,.univ 1⟩])
    (i := 0) (b := ⟨linear,.univ 1⟩) rfl)

theorem exampleChecked (D : Fams) :
    Checked D call ∧ Yuta.Typing.Spends (Yuta.Typing.flat D.sig) [] call zero ∧
    Compiles D.sig call before ∧ Star call (.univ 0) ∧
    Compiles D.sig (.univ 0) after := by
  have j := fnType D.sig
  have jd : Yuta.Typing.Types D.sig [] ((Yuta.Typing.flat D.sig).view.act idFn)
      (.pi .once linear (.univ 1) (.univ 1)) := by simpa [idFn,SigMap.act] using j
  refine ⟨⟨⟨_,.app j (.refl _) (.cons (by simp [Yuta.Term.subst,mapVars]; exact .univ) .nil)⟩,
    .app j (.refl _) (.lam (by intro h; contradiction) .univ .var) .univ
      (by intro h; contradiction)⟩,?_,?_,?_,⟨_,.univ,rfl⟩⟩
  · have cost : plus (tail (delta 0)) (plus (times linear.weight zero) zero) = zero := by
      funext i
      simp [plus,tail,delta,times,zero]
      rfl
    rw [← cost]
    exact .app jd (.refl _) (.lam (.var (i := 0) rfl)
      (by decide) (by intro h; contradiction))
      (.cons (fun _ => .univ) .nil)
  · exact ⟨_,.app jd (.refl _) (.lam .var) (.keep rfl .univ .nil),rfl⟩
  · have step := Par.beta (k := .once) (b := linear) (a := .univ 1)
      (.same (.var 0)) (.same (.univ 0))
    simp [Yuta.Term.subst,lift,mapVars] at step
    exact .cons step .refl

theorem differentHeap :
    Yuta.Memory.run 8 (init before) = .done [none] .unit ∧
    Yuta.Memory.run 8 (init after) = .done [] .unit := by
  exact ⟨rfl,rfl⟩

-- Even a normal form and both usage coordinates lose intermediate allocations.
theorem noHeapPrediction (D : Fams) :
    ¬ ∃ f : Expr → Uses → Nat, ∀ t u p nf, Checked D t →
      Yuta.Typing.Spends (Yuta.Typing.flat D.sig) [] t u → Compiles D.sig t p →
      computeAt 8 t = .ok nf →
      f nf u = (heapOf (Yuta.Memory.run 2 (init p))).length := by
  rintro ⟨f,h⟩
  obtain ⟨ck,spent,gen,_,other⟩ := exampleChecked D
  have one : f (.univ 0) zero = 1 := h call zero before (.univ 0) ck spent gen rfl
  have none : f (.univ 0) zero = 0 :=
    h (.univ 0) zero after (.univ 0) ⟨⟨_,.univ⟩,.univ⟩ .univ other rfl
  cases one.symm.trans none
end Limits
end Projection
#print axioms Projection.fromChecker
#print axioms Projection.project
#print axioms Projection.Limits.noRecovery
#print axioms Projection.Limits.noHeapPrediction
#print axioms Projection.Limits.differentHeap
