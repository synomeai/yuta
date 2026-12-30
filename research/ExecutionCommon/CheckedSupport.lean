import PlacedBill
import PaidMinimal
import Fused

/-! Local sharpness, then its interpretation at an existing Fused.check
result. Trees appear only in specifications and erased proofs. -/
namespace Arena.CheckedSupport
open UK2 UK3 OneContext Yuta.Memory Yuta.Memory.Model Fused
open YutaUsage (Mode Q)
variable {d : Param.Column} {g : Ctx} {t : Expr} {z : Tree} {u v : Uses}

/-- A zero test, not a new stored mask. -/
def Exact (u : Uses) (l : Nat → Bool) : Prop :=
  ∀ i, (u i).get 1 = 0 ↔ l i = false

theorem add {l m} (x : Exact u l) (y : Exact v m) :
    Exact (plus u v) (fun i => l i || m i) := by
  have eq : ∀ a b : Q, a + b = 0 ↔ a = 0 ∧ b = 0 := by
    intro a b; cases a <;> cases b <;> decide
  intro i
  change (u i).get 1 + (v i).get 1 = 0 ↔ _
  simp [eq,x i,y i]

theorem weighted {l} (m : Mode) (x : Exact u l) :
    Exact (times m.weight u) (fun i => m.live && l i) := by
  have eq : ∀ a : Mode, ∀ b : Q, a.weight.get 1 * b = 0 ↔ a.live = false ∨ b = 0 := by
    intro a b
    cases a with
    | pass k => cases k <;> cases b <;> decide
    | _ => cases b <;> decide
  intro i
  change m.weight.get 1 * (u i).get 1 = 0 ↔ _
  simp [eq,x i]; cases m.live <;> simp

def Arms (ps : Bills) (l : Nat → Bool) :=
  ∀ i, (∀ p ∈ ps, (p.2 i).get 1 = 0) ↔ l i = false

/-- Rechoose only the branch totals, composing all other bills by
their original rules. In particular no test on Tree.reads selects a grade. -/
theorem rebuild (p : Yuta.Memory.Paid d g t z u) :
    ∃ v, Yuta.Memory.Paid d g t z v ∧ Within v u ∧ Exact v z.reads := by
  induction p using Yuta.Memory.Paid.rec
    (motive_2 := fun g ms xs es u _ =>
      ∃ v, PaidArgs d g ms xs es v ∧ Within v u ∧ Exact v es.reads)
    (motive_3 := fun g n k cs es ps _ =>
      ∃ qs, PaidArms d g n k cs es qs ∧ Usage.Lighter qs ps ∧ Arms qs es.reads) with
  | @var g i b h =>
    refine ⟨_,.var h,Usage.self _,?_⟩
    intro j
    by_cases e : i = j
    · subst j; simp [delta,Tree.reads]
    · simp [delta,Tree.reads,e,Ne.symm e]; rfl
  | imm a => exact ⟨_,.imm a,Usage.self _,fun _ => ⟨fun _ => rfl,fun _ => rfl⟩⟩
  | lam _ fit cap ih =>
    obtain ⟨_,q,h,e⟩ := ih
    exact ⟨_,.lam q (Usage.fits h 0 fit) (fun k => Usage.cap (Usage.down h) (cap k)),
      Usage.down h,fun i => e (i+1)⟩
  | app ty j _ _ l r =>
    obtain ⟨_,a,h,e⟩ := l
    obtain ⟨_,b,k,f⟩ := r
    exact ⟨_,.app ty j a b,Usage.add h k,add e f⟩
  | pack j _ ih =>
    obtain ⟨_,a,h,e⟩ := ih
    exact ⟨_,.pack j a,h,e⟩
  | intro j k _ ih =>
    obtain ⟨_,a,h,e⟩ := ih
    exact ⟨_,.intro j k a,h,e⟩
  | split ty j _ _ x y l r =>
    obtain ⟨_,a,h,e⟩ := l
    obtain ⟨v,b,k,f⟩ := r
    exact ⟨_,.split ty j a b (Usage.fits k 1 x) (Usage.fits k 0 y),
      Usage.add h (Usage.down (Usage.down k)),fun i => (add e
        (v := tail (tail v)) (m := fun j => _ ) (fun j => f (j+2))) i⟩
  | elim x y w _ _ bill l r =>
    obtain ⟨_,a,h,e⟩ := l
    obtain ⟨qs,b,k,f⟩ := r
    refine ⟨_,.elim x y w a b (spentBill qs),Usage.add h (BillMinimal.refineArms k bill),?_⟩
    exact add e (v := spent qs) (fun i => (BillMinimal.support qs i).trans (f i))
  | nil => exact ⟨_,.nil,Usage.self _,fun _ => ⟨fun _ => rfl,fun _ => rfl⟩⟩
  | @skip _ _ _ _ _ m _ w off _ ih =>
    obtain ⟨_,a,h,e⟩ := ih
    have n : Exact (times m.weight w) (fun _ => false) := by
      intro i
      have z : m.weight.get 1 = 0 := by
        cases m with
        | pass k => cases k <;> first | rfl | contradiction
        | _ => rfl
      change m.weight.get 1 * (w i).get 1 = 0 ↔ _
      rw [z,YutaUsage.Rig.zm]; simp
    exact ⟨_,.skip off a,Usage.add (Usage.self _) h,add n e⟩
  | @keep _ _ _ _ _ _ _ _ m on _ _ l r =>
    obtain ⟨_,a,h,e⟩ := l
    obtain ⟨_,b,k,f⟩ := r
    have eq := weighted m e
    simp only [on,Bool.true_and] at eq
    exact ⟨_,.keep on a b,Usage.add (Usage.scale _ h) k,add eq f⟩
  | empty => exact ⟨_,.empty,.nil,by simp [Arms,Methods.reads]⟩
  | cons x _ _ l r =>
    obtain ⟨_,a,h,e⟩ := l
    obtain ⟨_,b,k,f⟩ := r
    refine ⟨_,.cons x a b,.cons h k,?_⟩
    intro i
    simp only [List.forall_mem_cons,Methods.reads,Bool.or_eq_false_iff,e i,f i]

variable {D : Fams} {S : Scope} {a : Expr} {F : Uses → Uses}

/-- Keep the existing fragment once, before machine.finish. No second
generation, new mask, or tree traversal. The sparse bill is in source
coordinates. The fragment is already in the placed context. -/
def output (r : SourceResult (runtime Algebra.machine) D S t a) : Sparse × Frag :=
  (r.usage,(r.term : Code Algebra.machine D.sig S.ctx (S.at_ t)).gen id)

theorem same (r : SourceResult (runtime Algebra.machine) D S t a) :
    (output r).1 = r.usage ∧ Algebra.machine.finish (output r).2 = r.emit :=
  ⟨rfl,rfl⟩

/-- No claim that v is the original source usage. Its support is directly
observable in the generated fragment. -/
theorem checked (tab : Tabled D) (pay : OneContext.Pays D S F)
    (r : SourceResult (runtime Algebra.machine) D S t a)
    (dst : Usage.Upper (Param.frame D.sig S.ctx) (F r.usage.den)) :
    ∃ z v, Yuta.Memory.Paid (Param.flat D.sig) S.ctx (S.at_ t) z v ∧
      Within v (F r.usage.den) ∧ (output r).2 = z.lower ∧
      Exact v (output r).2.uses ∧
      ∀ {b σ ρ f}, Stock D.sig b S.ctx σ ρ v (output r).2.uses →
        (∀ i, shareAt D.sig b.ty i → f i = []) →
        Conserve.due f (F r.usage.den) ρ = Conserve.due f v ρ ∧
        Conserve.residual (F r.usage.den) ρ = Conserve.residual v ρ := by
  have src : Usage.Upper S.frame r.usage.den :=
    fun i x e => (r.checked.budget i x e 0).2
  obtain ⟨u,z,_,p,h,_⟩ := PaidRights.placed tab ⟨_,r.typed⟩ r.checked.admit pay src dst
  obtain ⟨v,q,k,e⟩ := rebuild p
  have bound := Usage.trans k h
  have eq : (output r).2 = z.lower :=
    ((r.term : Code Algebra.machine D.sig S.ctx (S.at_ t)).atId q.tree).symm.trans
      (Algebra.lower z)
  refine ⟨z,v,q,bound,eq,?_,?_⟩
  · rw [eq,Tree.use]; exact e
  intro b σ ρ f st empty
  rw [eq,Tree.use] at st
  obtain ⟨x,y,_⟩ := PaidRights.exactDebit q bound dst st empty
  exact ⟨x,y⟩

#print axioms rebuild
#print axioms checked
variable {tab : Tabled D} {n : Known D S}
  {env : WalkWith.Bindings (Code Algebra.machine) D.sig S}
  {r : SourceResult (runtime Algebra.machine) D S t a}

/-- The only checked bill is the original one, even when the compiler
has a strictly smaller support in the same position. -/
theorem fixed (hit : Fused.check (src := runtime Algebra.machine) tab n env t a =
    .yes r) {v : Uses} (h : Admit D S true t v) : v = r.usage.den := by
  obtain ⟨g,_,_,_,run⟩ := Fused.check_original hit
  have e := ((g.use true).iff_run v).mpr h
  rw [run] at e
  exact (Option.some.inj e).symm

/-- Only compare indices when source names and slots are aligned. -/
theorem noReplacement
    (hit : Fused.check (src := runtime Algebra.machine) tab n env t a = .yes r)
    {i : Nat} (many : (r.usage.den i).get 1 = .many)
    (off : (output r).2.uses i = false) :
    ¬ ∃ v, Admit D S true t v ∧ Exact v (output r).2.uses := by
  rintro ⟨v,h,e⟩
  have bad := (e i).mpr off
  rw [fixed hit h,many] at bad
  cases bad

/-- One checker invocation. Uses already belongs to the fragment, which
can subsequently be passed to Algebra.machine.finish. -/
def check (table : Tabled D) (known : Known D S)
    (bindings : WalkWith.Bindings (Code Algebra.machine) D.sig S)
    (x ty : Expr) : Option (Sparse × Frag) :=
  match Fused.check (src := runtime Algebra.machine) table known bindings x ty with
  | .no _ => none
  | .yes result => some (output result)

theorem checkOK {o : Sparse × Frag} (hit : check tab n env t a = some o)
    {F : Uses → Uses} (pay : OneContext.Pays D S F)
    (dst : Usage.Upper (Param.frame D.sig S.ctx) (F o.1.den)) :
    Admit D S true t o.1.den ∧
    ∃ z v, Yuta.Memory.Paid (Param.flat D.sig) S.ctx (S.at_ t) z v ∧
      Within v (F o.1.den) ∧ o.2 = z.lower ∧ Exact v o.2.uses := by
  unfold check at hit
  split at hit
  · cases hit
  · rename_i r _
    cases hit
    obtain ⟨z,v,p,b,e,q,_⟩ := checked tab pay r dst
    exact ⟨r.checked.admit,z,v,p,b,e,q⟩

#print axioms noReplacement
#print axioms checkOK
end Arena.CheckedSupport
