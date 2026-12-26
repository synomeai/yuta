import Yuta.Kernel.M1.Validity
import Yuta.Kernel.M1.Conversion
import Yuta.Kernel.UK3.Principal

namespace M1.Total
open UK2 UK3

variable {d : Env} {g : Ctx} {t a : Expr}

/-- Minimal evidence for the type algorithm, independent of any audit procedure. -/
structure Basis (d : Env) : Prop where
  scopeOK : d.scoped = true
  names : UniqueNames d.globals
  strong : ∀ {g t a}, Formed d g → Judges d g t a → SN t

theorem Basis.legacy (ok : d.audit true = .ok ()) : Basis d :=
  ⟨Env.auditScoped ok,auditNames ok,fun w j =>
    SN.reflect (expand (definitions d)) (Red.expand (Delta.audit ok)) (typedSN ok w j)⟩

theorem rawSN (ok : Basis d) (w : Formed d g) (j : Judges d g t a) : SN t :=
  ok.strong w j

/-- Independent of how the candidate's first type was obtained. -/
theorem exactTarget (ok : Basis d) (j : Judges d g t a)
    {b} (x : SN a) (y : SN b) :
    same a b x y = true ↔ Judges d g t b :=
  ⟨fun e => j.conv ((exactConversion x y).mp e),fun e => (exactJoin x y).mpr (uniqueByNames ok.names j e)⟩

def Has (d : Env) (g : Ctx) (t : Expr) := ∃ a, Judges d g t a

-- Inversion keeps the premises relevant for negative answers.
def Needs (d : Env) (g : Ctx) : Expr → Prop
  | .split x m t => ∃ ty b c A B, Judges d g x ty ∧ Join ty (.sigma b c A B) ∧
      TypeOf d (.index ty::g) m ∧ Judges d (⟨c,B⟩::⟨b,A⟩::g) t (exposePair ty m)
  | .pack s _ _ => TypeOf d g s
  | .var i => ∃ b, g[i]? = some b
  | .pi _ b a e | .sigma b _ a e =>
    TypeOf d g a ∧ TypeOf d (⟨b,a⟩::g) e
  | .lam _ b a e => TypeOf d g a ∧ Has d (⟨b,a⟩::g) e
  | .app f x => ∃ k b a e, Judges d g f (.pi k b a e) ∧ Judges d g x a
  | _ => True

theorem needs (j : Judges d g t a) : Needs d g t := by
  induction j using Judges.rec (motive_2 := fun _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ => True) with
  | split j v m b _ _ _ => exact ⟨_,_,_,_,_,j,v.meaning,⟨_,m⟩,b⟩
  | pack z _ _ _ _ => exact ⟨_,z⟩
  | conv _ _ ih => exact ih
  | var h => exact ⟨_,h⟩
  | pi l r _ _ | sigma l r _ _ | lam l r _ _ => exact ⟨⟨_,l⟩,⟨_,r⟩⟩
  | app j v i _ _ =>
    cases i with
    | cons x _ => exact ⟨_,_,_,_,j.conv (.joined v.meaning),by simpa using x⟩
  | _ => trivial

theorem typeSN (ok : Basis d) (w : Formed d g) (u : TypeOf d g a) : SN a := by
  obtain ⟨_,j⟩ := u
  exact rawSN ok w j

theorem lookupType (ok : Basis d) (w : Formed d g)
    {i b} (e : g[i]? = some b) : TypeOf d g (lift (i+1) b.ty) := by
  have sig := signature (ok.scopeOK)
  induction w generalizing i with
  | nil => simp at e
  | @cons g l c _ j ih =>
    cases i with
    | zero =>
      simp at e
      subst b
      exact ⟨l,by simpa [lift,mapVars] using weaken sig j c⟩
    | succ i =>
      obtain ⟨r,m⟩ := ih (i := i) (by simpa using e)
      have z := weaken sig m c
      rw [lift_add] at z
      exact ⟨r,by simpa [lift,mapVars] using z⟩

inductive Answer (d : Env) (g : Ctx) (t : Expr) where
  | yes (a : Expr) (typed : Judges d g t a) (formed : TypeOf d g a)
  | no (refute : ¬ Has d g t)

inductive SortAnswer (d : Env) (g : Ctx) (t : Expr) where
  | yes (l : Nat) (typed : Judges d g t (.univ l))
  | no (refute : ¬ TypeOf d g t)

def asSort (ok : Basis d) (w : Formed d g) (ans : Answer d g t) :
    SortAnswer d g t := by
  cases ans with
  | no h => exact .no fun ⟨_,j⟩ => h ⟨_,j⟩
  | yes a j u =>
    let s := typeSN ok w u
    have r := reaches s
    have fail : (∀ l, nf a s ≠ .univ l) → ¬ TypeOf d g t := by
      rintro ne ⟨l,v⟩
      obtain ⟨_,p,q⟩ := r.1.join.symm.trans (uniqueByNames ok.names j v)
      exact ne l ((Compute.starSettled p r.2).trans (Compute.starSettled q (by simp [Compute.settled])).symm)
    cases e : nf a s with
    | univ l => exact .yes l (j.conv (.joined (e ▸ r.1.join)))
    | _ => exact .no (fail (by intro l; simp [e]))

theorem piParts {k b A B} (u : TypeOf d g (.pi k b A B)) :
    TypeOf d g A ∧ TypeOf d (⟨b,A⟩::g) B := by
  obtain ⟨_,j⟩ := u
  exact needs j

theorem stepType (ok : Basis d) (u : TypeOf d g a) {b} (r : Star a b) :
    TypeOf d g b := by
  obtain ⟨l,j⟩ := u
  exact ⟨l,multiType (ok.scopeOK) j r⟩

def applyChecked (ok : Basis d) (w : Formed d g)
    {f x} (fn : Answer d g f) (arg : Answer d g x) : Answer d g (.app f x) := by
  have inv : Has d g (.app f x) → ∃ k b a e, Judges d g f (.pi k b a e) ∧ Judges d g x a :=
    fun ⟨_,j⟩ => needs j
  cases fn with
  | no h => exact .no fun p => by obtain ⟨_,_,_,_,j,_⟩ := inv p; exact h ⟨_,j⟩
  | yes ty j u =>
    let s := typeSN ok w u
    have r := reaches s
    have must : Has d g (.app f x) → ∃ k b a e, nf ty s = .pi k b a e := by
      intro p
      obtain ⟨k,b,A,B,l,_⟩ := inv p
      obtain ⟨_,z,v⟩ := r.1.join.symm.trans (uniqueByNames ok.names j l)
      obtain ⟨C,D,e,_,_⟩ := v.pi
      exact ⟨k,b,C,D,(Compute.starSettled z r.2).trans e⟩
    cases e : nf ty s with
    | pi k b A B =>
      have toPi : Star ty (.pi k b A B) := e ▸ r.1
      have parts := piParts (stepType ok u toPi)
      cases arg with
      | no h => exact .no fun p => by obtain ⟨_,_,_,_,_,v⟩ := inv p; exact h ⟨_,v⟩
      | yes X v q =>
        by_cases eq : same X A (typeSN ok w q) (typeSN ok w parts.1) = true
        · have good := (exactTarget ok v _ _).mp eq
          refine .yes (UK2.subst [x] B) (.app j (.joined toPi.join)
            (.cons (by simpa using good) .nil)) ?_
          obtain ⟨l,z⟩ := parts.2
          have res := applyOne (signature (ok.scopeOK)) z good
          exact ⟨l,by simpa [UK2.subst,mapVars] using res⟩
        · apply Answer.no
          intro p
          obtain ⟨_,_,_,_,l,z⟩ := inv p
          have domains := (toPi.join.symm.trans (uniqueByNames ok.names j l)).pi.2.2.1
          exact eq ((exactTarget ok v _ _).mpr (z.conv (.joined domains.symm)))
    | _ => exact .no fun p => by obtain ⟨_,_,_,_,h⟩ := must p; rw [e] at h; contradiction

end M1.Total

namespace M1.Total
open UK2 UK3
variable {d : Env} {g : Ctx}

-- Inversion of a dependent pair supplies the already substituted second type.
theorem packNeeds {s x y} (h : Has d g (.pack s x y)) :
    TypeOf d g s ∧ ∃ m n A B, Join s (.sigma m n A B) ∧
      Judges d g x A ∧ Judges d g y (UK2.subst [x] B) := by
  obtain ⟨T,j⟩ := h
  obtain ⟨m,n,A,B,r,args,_⟩ := j.shape
  refine ⟨?_,m,n,A,B,r,?_⟩
  · exact needs j
  · cases args with
    | cons l tail =>
      cases tail with
      | cons z _ => exact ⟨by simpa using l,z⟩

def packChecked (ok : Basis d) (w : Formed d g)
    {s x y} (sr : SortAnswer d g s) (l : Answer d g x) (r : Answer d g y) :
    Answer d g (.pack s x y) := by
  cases sr with
  | no bad => exact .no fun p => bad (packNeeds p).1
  | yes _ js =>
    let sn := rawSN ok w js
    have path := reaches sn
    have must : Has d g (.pack s x y) → ∃ m n A B, nf s sn = .sigma m n A B := by
      intro p
      obtain ⟨m,n,_,_,j,_,_⟩ := (packNeeds p).2
      obtain ⟨_,a,b⟩ := path.1.join.symm.trans j
      obtain ⟨C,D,e,_,_⟩ := b.sigma
      exact ⟨m,n,C,D,(Compute.starSettled a path.2).trans e⟩
    cases e : nf s sn with
    | sigma m n A B =>
      have red : Star s (.sigma m n A B) := e ▸ path.1
      have parts : TypeOf d g A ∧ TypeOf d (⟨m,A⟩::g) B :=
        needs (multiType (ok.scopeOK) js red)
      have inv : Has d g (.pack s x y) → Judges d g x A ∧ Judges d g y (UK2.subst [x] B) := by
        intro p
        obtain ⟨_,_,_,_,j,u,v⟩ := (packNeeds p).2
        obtain ⟨_,_,da,db⟩ := (j.symm.trans red.join).sigma
        exact ⟨u.conv (.joined da),v.conv (.joined (db.plugBoth [x]))⟩
      cases l with
      | no bad => exact .no fun p => bad ⟨_,(inv p).1⟩
      | yes X j u =>
        by_cases hit : same X A (typeSN ok w u) (typeSN ok w parts.1) = true
        · have ax := (exactTarget ok j _ _).mp hit
          have wb : TypeOf d g (UK2.subst [x] B) := by
            obtain ⟨i,p⟩ := parts.2
            exact ⟨i,by simpa [UK2.subst,mapVars] using applyOne (signature (ok.scopeOK)) p ax⟩
          cases r with
          | no bad => exact .no fun p => bad ⟨_,(inv p).2⟩
          | yes Y k v =>
            by_cases h : same Y _ (typeSN ok w v) (typeSN ok w wb) = true
            · have ay := (exactTarget ok k _ _).mp h
              exact .yes s (.pack js (.joined red.join)
                (.cons (by simpa using ax) (.cons ay .nil))) ⟨_,js⟩
            · exact .no fun p => h ((exactTarget ok k _ _).mpr (inv p).2)
        · exact .no fun p => hit ((exactTarget ok j _ _).mpr (inv p).1)
    | _ => exact .no fun p => by obtain ⟨_,_,_,_,h⟩ := must p; rw [e] at h; contradiction

end M1.Total
