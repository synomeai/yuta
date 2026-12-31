import Yuta.Kernel.TelescopeSchema
import research.EnvironmentNormalization
import research.ValidEnvironment

namespace Yuta.Decision.Total
open Yuta.Term Yuta.Metatheory

variable {d : Env} {g : Ctx} {t a : Expr}

/-- Minimal evidence for the type algorithm, independent of any audit procedure. -/
structure Basis (d : Env) : Prop where
  scopeOK : d.scoped = true
  names : UniqueNames d.globals
  strong : ∀ {g t a}, Formed d g → Judges d g t a → SN t

theorem Basis.legacy (ok : d.audit true = .ok ()) : Basis d :=
  ⟨Env.auditScoped ok,auditNames ok,fun w j =>
    (typedStrong ok w j).1⟩

theorem rawSN (ok : Basis d) (w : Formed d g) (j : Judges d g t a) : SN t :=
  ok.strong w j

/-- Independent of how the candidate's first type was obtained. -/
theorem exactTarget (ok : Basis d) (j : Judges d g t a)
    {b} (x : SN a) (y : SN b) :
    same a b x y = true ↔ Judges d g t b :=
  ⟨fun e => j.conv ((exactJoin x y).mp e),fun e => (exactJoin x y).mpr (uniqueByNames ok.names j e)⟩

def Has (d : Env) (g : Ctx) (t : Expr) := ∃ a, Judges d g t a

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

abbrev SortAnswer (d : Env) (g : Ctx) (t : Expr) :=
  LevelAnswer fun l => Judges d g t (.univ l)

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
    | univ l => exact .yes l (j.conv (e ▸ r.1.join))
    | _ => exact .no (fail (by intro l; simp [e]))

theorem piParts {k b A B} (u : TypeOf d g (.pi k b A B)) :
    TypeOf d g A ∧ TypeOf d (⟨b,A⟩::g) B := by
  obtain ⟨_,j⟩ := u
  obtain ⟨_,_,l,r,_⟩ := j.shape
  exact ⟨⟨_,l⟩,⟨_,r⟩⟩

theorem stepType (ok : Basis d) (u : TypeOf d g a) {b} (r : Star a b) :
    TypeOf d g b := by
  obtain ⟨l,j⟩ := u
  exact ⟨l,multiType (ok.scopeOK) j r⟩

def applyChecked (ok : Basis d) (w : Formed d g)
    {f x} (fn : Answer d g f) (arg : Answer d g x) : Answer d g (.app f x) := by
  have inv : Has d g (.app f x) → ∃ k b a e, Judges d g f (.pi k b a e) ∧ Judges d g x a :=
    fun ⟨_,j⟩ => by obtain ⟨_,_,_,_,f,x,_⟩ := j.ofApp; exact ⟨_,_,_,_,f,x⟩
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
          refine .yes (Yuta.Term.subst [x] B) (.app j toPi.join
            (.cons (by simpa using good) .nil)) ?_
          obtain ⟨l,z⟩ := parts.2
          have res := applyOne (signature (ok.scopeOK)) z good
          exact ⟨l,by simpa [Yuta.Term.subst,mapVars] using res⟩
        · apply Answer.no
          intro p
          obtain ⟨_,_,_,_,l,z⟩ := inv p
          have domains := (toPi.join.symm.trans (uniqueByNames ok.names j l)).pi.2.2.1
          exact eq ((exactTarget ok v _ _).mpr (z.conv domains.symm))
    | _ => exact .no fun p => by obtain ⟨_,_,_,_,h⟩ := must p; rw [e] at h; contradiction

-- Inversion of a dependent pair supplies the already substituted second type.
theorem packNeeds {s x y} (h : Has d g (.pack s x y)) :
    TypeOf d g s ∧ ∃ m n A B, Join s (.sigma m n A B) ∧
      Judges d g x A ∧ Judges d g y (Yuta.Term.subst [x] B) := by
  obtain ⟨T,j⟩ := h
  obtain ⟨ty,m,n,A,B,r,args,_⟩ := j.shape
  refine ⟨ty,m,n,A,B,r,?_⟩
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
      have parts : TypeOf d g A ∧ TypeOf d (⟨m,A⟩::g) B := by
        obtain ⟨_,_,l,r,_⟩ := (multiType (ok.scopeOK) js red).shape
        exact ⟨⟨_,l⟩,⟨_,r⟩⟩
      have inv : Has d g (.pack s x y) → Judges d g x A ∧ Judges d g y (Yuta.Term.subst [x] B) := by
        intro p
        obtain ⟨_,_,_,_,j,u,v⟩ := (packNeeds p).2
        obtain ⟨_,_,da,db⟩ := (j.symm.trans red.join).sigma
        exact ⟨u.conv da,v.conv (db.plugBoth [x])⟩
      cases l with
      | no bad => exact .no fun p => bad ⟨_,(inv p).1⟩
      | yes X j u =>
        by_cases hit : same X A (typeSN ok w u) (typeSN ok w parts.1) = true
        · have ax := (exactTarget ok j _ _).mp hit
          have wb : TypeOf d g (Yuta.Term.subst [x] B) := by
            obtain ⟨i,p⟩ := parts.2
            exact ⟨i,by simpa [Yuta.Term.subst,mapVars] using applyOne (signature (ok.scopeOK)) p ax⟩
          cases r with
          | no bad => exact .no fun p => bad ⟨_,(inv p).2⟩
          | yes Y k v =>
            by_cases h : same Y _ (typeSN ok w v) (typeSN ok w wb) = true
            · have ay := (exactTarget ok k _ _).mp h
              exact .yes s (.pack js red.join
                (.cons (by simpa using ax) (.cons ay .nil))) ⟨_,js⟩
            · exact .no fun p => h ((exactTarget ok k _ _).mpr (inv p).2)
        · exact .no fun p => hit ((exactTarget ok j _ _).mpr (inv p).1)
    | _ => exact .no fun p => by obtain ⟨_,_,_,_,h⟩ := must p; rw [e] at h; contradiction

/-! ## Splitting dependent pairs -/

variable {A B S T m t u : Expr} {b c : YutaUsage.Mode}

theorem changeTwo (sig : Signature d) {C D} (p : Join A C) (q : Join B D)
    (h : Judges d (⟨c,B⟩::⟨b,A⟩::g) t u) :
    Judges d (⟨c,D⟩::⟨b,C⟩::g) t u := by
  have w : Maps d Expr.var (⟨c,B⟩::⟨b,A⟩::g) (⟨c,D⟩::⟨b,C⟩::g) := by
    intro i z e
    rw [idRun,id_eq]
    match i with
    | 0 =>
      simp at e; subst z
      exact .conv (.var (b := ⟨c,D⟩) rfl) (q.symm.map (lift 1) (fun h => h.shifted 1))
    | 1 =>
      simp at e; subst z
      exact .conv (.var (b := ⟨b,C⟩) rfl) (p.symm.map (lift 2) (fun h => h.shifted 2))
    | i+2 => exact .var e
  simpa only [idRun,id_eq] using substitution sig h w

theorem exposedType (sig : Signature d)
    (ty : TypeOf d g (.sigma b c A B)) (mt : TypeOf d (.index (.sigma b c A B)::g) m) :
    TypeOf d (⟨c,B⟩::⟨b,A⟩::g) (exposePair (.sigma b c A B) m) := by
  let P := Expr.sigma b c A B
  obtain ⟨l,j⟩ := ty
  obtain ⟨r,z⟩ := mt
  have pk : Judges d (⟨c,B⟩::⟨b,A⟩::g) (.pack (lift 2 P) (.var 1) (.var 0)) (lift 2 P) := by
    have ty' := weaken sig (weaken sig j ⟨b,A⟩) ⟨c,B⟩
    rw [lift_add] at ty'
    have view : Join (lift 2 P) (.sigma b c (lift 2 A) (run (up (fun i => .var (i+2))) B)) := by
      unfold P
      rw [← runShift,runSigma]
      exact .refl _
    refine Judges.pack (l := l) (by simpa [P,lift,mapVars] using ty') view (.cons ?_ (.cons ?_ .nil))
    · rw [runEmpty,id_eq]; exact .var (b := ⟨b,A⟩) rfl
    · rw [openPair_second]; exact .var (b := ⟨c,B⟩) rfl
  have maps : Maps d (openPair P) (.index P::g) (⟨c,B⟩::⟨b,A⟩::g) := by
    exact ContextMap.expose Judges.var pk
  refine ⟨r,?_⟩
  rw [exposePair_run]
  simpa only [runUniv] using substitution sig z maps

theorem pairScope {b c A B} (w : Formed d g) (ty : TypeOf d g (.sigma b c A B)) :
    Formed d (⟨c,B⟩::⟨b,A⟩::g) := by
  obtain ⟨_,p⟩ := ty
  obtain ⟨_,_,l,z,_⟩ := p.shape
  exact .cons (.cons w l) z

/-- The type of a term that a `split` can open, computed once. -/
inductive PairAnswer (d : Env) (g : Ctx) (x : Expr) where
  | yes (b c : YutaUsage.Mode) (A B : Expr) (typed : Judges d g x (.sigma b c A B))
      (formed : TypeOf d g (.sigma b c A B)) (stable : StableForm (.sigma b c A B))
  | no (refute : ¬ ∃ b c A B, Judges d g x (.sigma b c A B))

def opens (ok : Basis d) (w : Formed d g) {x : Expr} (arg : Answer d g x) : PairAnswer d g x := by
  cases arg with
  | no bad => exact .no fun ⟨_,_,_,_,j⟩ => bad ⟨_,j⟩
  | yes X j u =>
    let sn := typeSN ok w u
    have r := reaches sn
    cases e : nf X sn with
    | sigma b c A B =>
      have red : Star X (.sigma b c A B) := e ▸ r.1
      exact .yes b c A B (j.conv red.join) (stepType ok u red) (e ▸ stableOfSettled r.2)
    | _ =>
      refine .no fun ⟨b,c,A,B,k⟩ => ?_
      obtain ⟨_,l,z⟩ := r.1.join.symm.trans (uniqueByNames ok.names j k)
      obtain ⟨U,V,q,_,_⟩ := z.sigma
      have := (Compute.starSettled l r.2).trans q
      rw [e] at this; contradiction

variable {x : Expr}

theorem splitPair (h : Has d g (.split x m t)) : ∃ b c A B, Judges d g x (.sigma b c A B) := by
  obtain ⟨_,j⟩ := h
  obtain ⟨_,b,c,A,B,k,p,_⟩ := j.shape
  exact ⟨b,c,A,B,k.conv p⟩

/-- What a `split` asks of its motive and body, at the computed pair type. -/
theorem splitNeeds (ok : Basis d) (j : Judges d g x (.sigma b c A B))
    (h : Has d g (.split x m t)) :
    TypeOf d (.index (.sigma b c A B)::g) m ∧
      Judges d (⟨c,B⟩::⟨b,A⟩::g) t (exposePair (.sigma b c A B) m) := by
  have sig := signature (ok.scopeOK)
  obtain ⟨_,q⟩ := h
  obtain ⟨_,_,_,_,_,k,p,⟨l,z⟩,v,_⟩ := q.shape
  have a := uniqueByNames ok.names k j
  obtain ⟨rfl,rfl,left,right⟩ := (p.symm.trans a).sigma
  exact ⟨⟨l,changeDomain sig a z⟩,(changeTwo sig left right v).conv (Yuta.Typing.exposeEq a m)⟩

def splitAnswer (ok : Basis d) (w : Formed d g) (j : Judges d g x (.sigma b c A B))
    (ty : TypeOf d g (.sigma b c A B)) (motive : SortAnswer d (.index (.sigma b c A B)::g) m)
    (body : Answer d (⟨c,B⟩::⟨b,A⟩::g) t) : Answer d g (.split x m t) := by
  have sig := signature (ok.scopeOK)
  cases motive with
  | no bad => exact .no fun p => bad (splitNeeds ok j p).1
  | yes l z =>
    cases body with
    | no bad => exact .no fun p => bad ⟨_,(splitNeeds ok j p).2⟩
    | yes T v h =>
      have wt : Formed d (⟨c,B⟩::⟨b,A⟩::g) := pairScope w ty
      have wf := exposedType sig ty (m := m) ⟨_,z⟩
      by_cases hit : same T _ (typeSN ok wt h) (typeSN ok wt wf) = true
      · have good := (exactTarget ok v _ _).mp hit
        refine .yes _ (.split j (.refl _) z good) ⟨l,?_⟩
        simpa [Yuta.Term.subst,mapVars] using applyOne sig z j
      · exact .no fun p => hit ((exactTarget ok v _ _).mpr (splitNeeds ok j p).2)
end Yuta.Decision.Total
