import Yuta.Kernel.Judgment
namespace Yuta.Metatheory
open Yuta.Term
theorem headPar {t u} (h : step t = some u) : Par t u := by
  cases t <;> try contradiction
  case app f x =>
    cases f <;> try contradiction
    cases h; exact .beta (.same _) (.same _)
  case split x m t =>
    cases x <;> try contradiction
    cases h; exact .pair (.same _) (.same _) (.same _)
  case elim key p m bs x =>
    cases x <;> try contradiction
    case intro k j xs =>
      by_cases e : key = k
      · subst k
        cases a : bs[j]? with
        | none => simp [step,guard,a] at h
        | some b =>
          cases r : p[j]? with
          | none => simp [step,guard,a,r] at h
          | some bits =>
            by_cases len : bits.length = xs.length
            · rw [dispatch a r len] at h
              cases h; exact .iota (.same _) (.same _) (.same _) a r len
            · simp [step,guard,a,r,len] at h; contradiction
      · simp [step,guard,e] at h; contradiction

def Chain (xs ys : List Expr) := ∀ F : List Expr → Expr,
    (∀ {u v}, Pars u v → Par (F u) (F v)) → Star (F xs) (F ys)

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

variable {d : Env} {g : Ctx} {a b t u : Expr}

theorem Join.plugBoth (p : Join a b) (xs) : Join (Yuta.Term.subst xs a) (Yuta.Term.subst xs b) := by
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
  rw [exposePair_run]; exact h.sub (fun _ => .same _)

theorem skipLift (xs : List Expr) (i : Nat) (a : Expr) :
    run (plug xs) (lift (i+xs.length) a) = lift i a := by
  rw [← lift_add,runPlug]
  exact (cancel xs 0 (lift i a)).trans (lift_zero _)

/-- The last syntax rule, with any trailing conversions combined into one join. -/
def Shape (d : Env) (g : Ctx) (T : Expr) : Expr → Prop
  | .var i => ∃ b, g[i]? = some b ∧ Join (lift (i+1) b.ty) T
  | .global key => ∃ e ∈ d.globals.zipIdx, e.1.name = key ∧ Join e.1.binding.ty T
  | .univ l => Join (.univ (l+1)) T
  | .pi _ b a e | .sigma b _ a e =>
    ∃ l r, Judges d g a (.univ l) ∧ Judges d (⟨b,a⟩::g) e (.univ r) ∧ Join (.univ (max l r)) T
  | .split x m t => ∃ ty b c A B, Judges d g x ty ∧ Join ty (.sigma b c A B) ∧
      Yuta.Typing.HasSort (Judges d (.index ty::g)) m ∧ Judges d (⟨c,B⟩::⟨b,A⟩::g) t (exposePair ty m) ∧
      Join (Yuta.Term.subst [x] m) T
  | .fam k xs => ∃ f, family d k = .ok f ∧ Inst d g [] (f.indices.map Binder.index) xs ∧ Join (.univ 0) T
  | .elim k p m bs x => ∃ f ix l, family d k = .ok f ∧ p.length = f.rows.length ∧
      bs.length = f.rows.length ∧ Judges d g m (motiveTy k f l) ∧ Judges d g x (.fam k ix) ∧
      Methods d g k m (f.rows.zipIdx.zip (p.zip bs)) ∧ Join (apps m (ix ++ [x])) T
  | .app f x => ∃ k b A B, Judges d g f (.pi k b A B) ∧ Judges d g x A ∧ Join (Yuta.Term.subst [x] B) T
  | .lam k m A e => Yuta.Typing.HasSort (Judges d g) A ∧ ∃ B, Judges d (⟨m,A⟩::g) e B ∧ Join (.pi k m A B) T
  | .pack S x y => Yuta.Typing.HasSort (Judges d g) S ∧ ∃ m n A B, Join S (.sigma m n A B) ∧
      Inst d g [] [⟨m,A⟩,⟨n,B⟩] [x,y] ∧ Join S T
  | .intro key j xs => ∃ f row, family d key = .ok f ∧ f.rows[j]? = some row ∧
      Inst d g [] (row.fields.map (Field.binding key)) xs ∧
      Join (.fam key (row.result.map (Yuta.Term.subst xs.reverse))) T

theorem Judges.shape (j : Judges d g t a) : Shape d g a t := by
  induction j using Judges.rec (motive_2 := fun _ _ _ _ _ => True)
      (motive_3 := fun _ _ _ _ _ => True) with
  | var h => exact ⟨_,h,.refl _⟩
  | univ => exact .refl _
  | global h e => exact ⟨_,h,e,.refl _⟩
  | pi l r _ _ | sigma l r _ _ => exact ⟨_,_,l,r,.refl _⟩
  | split j v m b _ _ _ => exact ⟨_,_,_,_,_,j,v,⟨_,m⟩,b,.refl _⟩
  | fam f a _ => exact ⟨_,f,a,.refl _⟩
  | elim f p l m x v z _ _ _ => exact ⟨_,_,_,f,p,l,m,x.conv v,z,.refl _⟩
  | app fn v args _ _ =>
    cases args with
    | cons x _ => exact ⟨_,_,_,_,fn.conv v,by simpa using x,.refl _⟩
  | lam u h _ _ => exact ⟨⟨_,u⟩,_,h,.refl _⟩
  | pack u h l _ _ => exact ⟨⟨_,u⟩,_,_,_,_,h,l,.refl _⟩
  | intro f r h _ => exact ⟨_,_,f,r,h,.refl _⟩
  | @conv _ t _ _ _ eq ih =>
    cases t <;> simp only [Shape] at ih ⊢
    all_goals grind only [Join.trans]
  | _ => trivial

theorem Judges.iff_shape : Judges d g t a ↔ Shape d g a t := by
  refine ⟨Judges.shape, ?_⟩
  cases t <;> simp only [Shape]
  case var => rintro ⟨_,h,p⟩; exact .conv (.var h) p
  case global => rintro ⟨⟨e,i⟩,h,k,p⟩; exact .conv (.global h k) p
  case univ => exact fun p => .conv .univ p
  case pi => rintro ⟨_,_,l,r,p⟩; exact .conv (.pi l r) p
  case sigma => rintro ⟨_,_,l,r,p⟩; exact .conv (.sigma l r) p
  case split => rintro ⟨_,_,_,_,_,x,v,⟨_,m⟩,b,p⟩; exact .conv (.split x v m b) p
  case fam => rintro ⟨_,f,x,p⟩; exact .conv (.fam f x) p
  case elim => rintro ⟨_,_,_,f,l,r,m,x,w,p⟩; exact .conv (.elim f l r m x (.refl _) w) p
  case app => rintro ⟨_,_,_,_,f,x,p⟩; exact .conv (.app f (.refl _) (.cons (by simpa using x) .nil)) p
  case lam => rintro ⟨⟨_,u⟩,_,h,p⟩; exact .conv (.lam u h) p
  case pack => rintro ⟨⟨_,u⟩,_,_,_,_,h,l,p⟩; exact .conv (.pack u h l) p
  case intro => rintro ⟨_,_,f,r,h,p⟩; exact .conv (.intro f r h) p

/-- Even conflicting global declarations allow inversion at an application. -/
theorem Judges.ofApp {d g f x a} (j : Judges d g (.app f x) a) :
    ∃ k b A B, Judges d g f (.pi k b A B) ∧ Judges d g x A ∧ Join (Yuta.Term.subst [x] B) a :=
  j.shape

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
end Yuta.Metatheory
