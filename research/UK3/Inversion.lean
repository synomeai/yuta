import research.UK3.Meaning
import research.UK3.IotaUsage
namespace UK3
open UK2
variable {d : Env} {g : Ctx} {a b t u : Expr}

theorem Join.plugBoth (p : Join a b) (xs) : Join (UK2.subst xs a) (UK2.subst xs b) := by
  rw [← runPlug]; exact p.runBoth _

theorem Pars.reverse {xs ys} (p : Pars xs ys) : Pars xs.reverse ys.reverse := by
  have snoc : ∀ {xs ys x y}, Pars xs ys → Par x y → Pars (xs ++ [x]) (ys ++ [y]) := by
    intro xs ys x y l h
    induction xs generalizing ys with
    | nil => cases l; exact .cons h .nil
    | cons _ _ ih => cases l with | cons a b => exact .cons a (ih b)
  induction xs generalizing ys with
  | nil => cases p; exact .nil
  | cons _ _ ih =>
    cases p with
    | cons a b => rw [List.reverse_cons,List.reverse_cons]; exact snoc (ih b) a

theorem Par.exposed (h : Par t u) (s) : Par (exposePair s t) (exposePair s u) := by
  let openAt : Expr → Sub := fun b i => if i = 0 then .pack (lift 2 b) (.var 1) (.var 0)
    else .var (i+1)
  have rep : ∀ b, exposePair b = run (openAt b) := by
    intro b
    unfold exposePair run
    congr 1
    funext d i
    unfold atDepth openAt
    split
    · simp only [lift,mapVars]
      simp only [Nat.not_lt_zero,ite_false,Nat.sub_zero,Nat.zero_add]
      congr 1
      exact (lift_add 2 d b).symm
    · simp [lift,mapVars]
  rw [rep]; exact h.sub (fun _ => .same _)

theorem idRun : run Expr.var = id := by
  have h := runShift 0
  funext x
  exact (congrFun h x).trans (lift_zero x)

theorem changeDomain (sig : Signature d) {m} (p : Join a b)
    (j : Judges d (⟨m,a⟩::g) t u) : Judges d (⟨m,b⟩::g) t u := by
  have w : Maps d Expr.var (⟨m,a⟩::g) (⟨m,b⟩::g) := by
    intro i z e
    rw [idRun,id_eq]
    cases i with
    | zero =>
      simp at e; subst z
      exact .conv (.var (b := ⟨m,b⟩) rfl) (.joined (p.symm.map (lift 1) (fun h => h.shifted 1)))
    | succ i => exact .var e
  simpa only [idRun,id_eq] using substitution sig j w

theorem skipLift (xs : List Expr) (i : Nat) (a : Expr) :
    run (plug xs) (lift (i+xs.length) a) = lift i a := by
  rw [← lift_add,runPlug]
  exact (cancel xs 0 (lift i a)).trans (lift_zero _)

theorem applyOne (sig : Signature d) {m x} (j : Judges d (⟨m,a⟩::g) t u)
    (h : Judges d g x a) : Judges d g (UK2.subst [x] t) (UK2.subst [x] u) := by
  rw [← runPlug]
  apply substitution sig j
  intro i z e
  cases i with
  | zero =>
    simp at e; subst z
    erw [skipLift [x] 0,lift_zero]
    exact h
  | succ i => erw [skipLift [x] (i+1)]; exact .var (i := i) e

theorem applyTwo (sig : Signature d) {m n x y} (j : Judges d (⟨n,b⟩::⟨m,a⟩::g) t u)
    (h : Judges d g x a) (k : Judges d g y (UK2.subst [x] b)) :
    Judges d g (UK2.subst [y,x] t) (UK2.subst [y,x] u) := by
  rw [← runPlug]
  apply substitution sig j
  intro i z e
  cases i with
  | zero =>
    simp at e; subst z
    have eq : run (plug [y,x]) (lift 1 b) = UK2.subst [x] b := by
      rw [← runShift,runRun,← runPlug]
      congr 1; funext i; cases i <;> simp [plug]
    rw [eq]; exact k
  | succ i =>
    cases i with
    | zero =>
      simp at e; subst z
      erw [skipLift [y,x] 0,lift_zero]; exact h
    | succ i => erw [skipLift [y,x] (i+1)]; exact .var (i := i) e

def Shape (d : Env) (g : Ctx) (T : Expr) : Expr → Prop
  | .lam k m A e => ∃ B, Judges d (⟨m,A⟩::g) e B ∧ Join (.pi k m A B) T
  | .pack S x y => ∃ m n A B, Join S (.sigma m n A B) ∧
      Inst d g [] [⟨m,A⟩,⟨n,B⟩] [x,y] ∧ Join S T
  | .intro key j xs => ∃ f row, family d key = .ok f ∧ f.rows[j]? = some row ∧
      Inst d g [] (row.fields.map (Field.binding key)) xs ∧
      Join (.fam key (row.result.map (UK2.subst xs.reverse))) T
  | _ => True

theorem Judges.shape (j : Judges d g t a) : Shape d g a t := by
  induction j using Judges.rec (motive_2 := fun _ _ _ _ _ => True)
      (motive_3 := fun _ _ _ _ _ => True) with
  | lam _ h _ _ => exact ⟨_,h,.refl _⟩
  | pack _ h l _ _ => exact ⟨_,_,_,_,h.meaning,l,.refl _⟩
  | intro f r h _ => exact ⟨_,_,f,r,h,.refl _⟩
  | @conv _ t _ _ _ eq ih =>
    cases t <;> simp only [Shape] at ih ⊢ <;> try trivial
    case lam => obtain ⟨_,h,p⟩ := ih; exact ⟨_,h,p.trans eq.meaning⟩
    case pack => obtain ⟨_,_,_,_,h,l,p⟩ := ih; exact ⟨_,_,_,_,h,l,p.trans eq.meaning⟩
    case intro => obtain ⟨_,_,f,r,h,p⟩ := ih; exact ⟨_,_,f,r,h,p.trans eq.meaning⟩
  | _ => trivial

theorem Star.pi {k m A B} (p : Star (.pi k m A B) t) :
    ∃ C D, t = .pi k m C D ∧ Star A C ∧ Star B D := by
  generalize e : Expr.pi k m A B = z at p
  induction p generalizing A B with
  | refl => exact ⟨_,_,e.symm,.refl,.refl⟩
  | cons h _ ih =>
    cases e
    cases h with
    | pi l r =>
      obtain ⟨_,_,eq,u,v⟩ := ih rfl
      exact ⟨_,_,eq,.cons l u,.cons r v⟩
theorem Join.pi {k m A B k' m' C D} (p : Join (.pi k m A B) (.pi k' m' C D)) :
    k = k' ∧ m = m' ∧ Join A C ∧ Join B D := by
  obtain ⟨_,s,t⟩ := p
  obtain ⟨_,_,e,l,r⟩ := s.pi
  obtain ⟨_,_,f,u,v⟩ := t.pi
  cases e.symm.trans f
  exact ⟨rfl,rfl,⟨_,l,u⟩,⟨_,r,v⟩⟩

theorem Star.sigma {k m A B} (p : Star (.sigma k m A B) t) :
    ∃ C D, t = .sigma k m C D ∧ Star A C ∧ Star B D := by
  generalize e : Expr.sigma k m A B = z at p
  induction p generalizing A B with
  | refl => exact ⟨_,_,e.symm,.refl,.refl⟩
  | cons h _ ih =>
    cases e
    cases h with
    | sigma l r =>
      obtain ⟨_,_,eq,u,v⟩ := ih rfl
      exact ⟨_,_,eq,.cons l u,.cons r v⟩
theorem Join.sigma {k m A B k' m' C D} (p : Join (.sigma k m A B) (.sigma k' m' C D)) :
    k = k' ∧ m = m' ∧ Join A C ∧ Join B D := by
  obtain ⟨_,s,t⟩ := p
  obtain ⟨_,_,e,l,r⟩ := s.sigma
  obtain ⟨_,_,f,u,v⟩ := t.sigma
  cases e.symm.trans f
  exact ⟨rfl,rfl,⟨_,l,u⟩,⟨_,r,v⟩⟩

theorem Star.fam {key xs} (p : Star (.fam key xs) t) (m) :
    ∃ ys, t = .fam key ys ∧ Star (apps m xs) (apps m ys) := by
  generalize e : Expr.fam key xs = z at p
  induction p generalizing xs with
  | refl => exact ⟨_,e.symm,.refl⟩
  | cons h _ ih =>
    cases e
    cases h with
    | fam r =>
      obtain ⟨_,eq,u⟩ := ih rfl
      exact ⟨_,eq,.cons ((Par.same _).spine r) u⟩

theorem Join.fam {key xs ys} (p : Join (.fam key xs) (.fam key ys)) (m) :
    Join (apps m xs) (apps m ys) := by
  obtain ⟨_,s,t⟩ := p
  obtain ⟨_,e,l⟩ := s.fam m
  obtain ⟨_,f,u⟩ := t.fam m
  cases e.symm.trans f
  exact ⟨_,l,u⟩
end UK3
