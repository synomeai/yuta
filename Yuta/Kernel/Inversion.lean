import Yuta.Kernel.Scope
import Yuta.Kernel.Judgment

open Yuta.Typing (TypesWith Listed)
open Yuta.Typing.Ordered (asSig)

namespace Yuta.Typing
open Yuta.Term Yuta.Metatheory

/-- Strip exactly the trailing conversions for either name resolution.
Only the last rule is restricted; its premises may still use conversion. -/
theorem types_iff_origin {R : Resolution} {d g t a} :
    TypesWith R d g t a ↔ ∃ b, Derivation R (.tyAt false d g t b) ∧ Join b a := by
  constructor
  · intro h
    induction h using Types.induct (motive_2 := fun _ _ _ _ _ => True)
      (motive_3 := fun _ _ _ _ _ _ _ _ => True) with
    | conv _ v ih => obtain ⟨_,l,r⟩ := ih; exact ⟨_,l,r.trans v⟩
    | _ => first | trivial | exact ⟨_,by constructor <;> assumption,.refl _⟩
  · rintro ⟨_,o,j⟩
    apply Derivation.conv _ j
    cases o <;> constructor! <;> assumption

theorem Origin.types {d g t a} (o : Origin d g t a) : Types d g t a :=
  types_iff_origin.mpr ⟨_,o,.refl _⟩

theorem Types.origin {d g t a} (h : Types d g t a) : ∃ b, Origin d g t b ∧ Join b a :=
  types_iff_origin.mp h

/-- Invert an application, retaining conversion of the result type. -/
theorem TypesWith.ofApp {ρ : Resolution} {d g f x a} (j : TypesWith ρ d g (.app f x) a) :
    ∃ k b A B, TypesWith ρ d g f (.pi k b A B) ∧ TypesWith ρ d g x A ∧ Join (Yuta.Term.subst [x] B) a := by
  obtain ⟨_,o,out⟩ := types_iff_origin.mp j
  cases o with
  | app fn v args =>
    cases args with | cons arg _ => exact ⟨_,_,_,_,fn.conv v,by simpa using arg,out⟩

theorem Types.args {d : Sig} {g k f xs a} (found : d.find k = some f) (j : Types d g (.fam k xs) a) :
    Insts d g [] (f.shape.indices.map Binder.index) xs := by
  obtain ⟨_,o,_⟩ := j.origin
  cases o with | fam h i => cases found.symm.trans h; exact i

section
variable {d : Sig} {g : Ctx} {t : Expr}

def Has (d : Sig) (g : Ctx) (t : Expr) (R : Resolution := Selected) := ∃ a, TypesWith R d g t a

theorem Has.origin {R : Resolution} (h : Has d g t R) : ∃ a, Derivation R (.tyAt false d g t a) := by
  obtain ⟨_,j⟩ := h
  obtain ⟨_,o,_⟩ := types_iff_origin.mp j
  exact ⟨_,o⟩

/-- Forget the choice of representative. Inversion is just elimination of
the final syntax constructor, even when the original proof ends in conv. -/
theorem has_iff_origin : Has d g t ↔ ∃ a, Origin d g t a := by
  constructor
  · exact Has.origin
  · rintro ⟨_,o⟩
    exact ⟨_,o.types⟩

/-- Expose just the sorted domains needed to extend a context. -/
theorem Has.pi {k b A B} (h : Has d g (.pi k b A B)) :
    TypeOf d g A ∧ TypeOf d (⟨b,A⟩::g) B := by
  obtain ⟨_,o⟩ := h.origin
  cases o with | pi l r => exact ⟨⟨_,l⟩,⟨_,r⟩⟩

theorem Has.sigma {b c A B} (h : Has d g (.sigma b c A B)) :
    TypeOf d g A ∧ TypeOf d (⟨b,A⟩::g) B := by
  obtain ⟨_,o⟩ := h.origin
  cases o with | sigma l r => exact ⟨⟨_,l⟩,⟨_,r⟩⟩

theorem Has.lam {k b A e} (h : Has d g (.lam k b A e)) :
    TypeOf d g A ∧ Has d (⟨b,A⟩::g) e := by
  obtain ⟨_,o⟩ := h.origin
  cases o with | lam l r => exact ⟨⟨_,l⟩,⟨_,r⟩⟩

/-- Resolve the head view and unpack the single argument telescope. -/
theorem Has.app {f x} (h : Has d g (.app f x)) :
    ∃ k b a e, Types d g f (.pi k b a e) ∧ Types d g x a := by
  obtain ⟨_,j⟩ := h
  obtain ⟨k,b,a,e,fn,arg,_⟩ := j.ofApp
  exact ⟨k,b,a,e,fn,arg⟩

/-- The second component is checked after substituting the first. -/
theorem Has.pack {R : Resolution} {s x y} (h : Has d g (.pack s x y) R) :
    HasSort (TypesWith R d g) s ∧ ∃ m n A B, Join s (.sigma m n A B) ∧
      TypesWith R d g x A ∧ TypesWith R d g y (Yuta.Term.subst [x] B) := by
  obtain ⟨_,o⟩ := h.origin
  cases o with
  | pack z v args =>
    cases args with
    | cons l rest =>
      cases rest with
      | cons r _ => exact ⟨⟨_,z⟩,_,_,_,_,v,by simpa using l,r⟩

end

theorem dropOne (x t : Expr) : Yuta.Term.subst [x] (lift 1 t) = t := by
  have := dropPrefix [x] [] t
  simpa using this

end Yuta.Typing

namespace Yuta.Metatheory
open Yuta.Term

namespace Compute
theorem Stars.refl (xs) : Stars xs xs := Paired.refl (fun _ => .refl) xs

theorem Stars.prepend {xs ys zs} (h : Pars xs ys) (s : Stars ys zs) : Stars xs zs := by
  induction xs generalizing ys zs with
  | nil => cases h; exact s
  | cons _ _ ih =>
    cases h with
    | cons a b => cases s with | cons p q => exact .cons (.cons a p) (ih b q)

end Compute

/-- A head preserved by parallel steps is preserved along the whole path,
with a reduction path for each argument in its original position. -/
private theorem argumentPaths (F : List Expr → Expr)
    (step : ∀ {xs t}, Par (F xs) t → ∃ ys, t = F ys ∧ Pars xs ys)
    {xs t} (p : Star (F xs) t) : ∃ ys, t = F ys ∧ Compute.Stars xs ys := by
  generalize e : F xs = z at p
  induction p generalizing xs with
  | refl => exact ⟨_,e.symm,.refl _⟩
  | cons h _ ih =>
    subst e
    obtain ⟨_,rfl,r⟩ := step h
    obtain ⟨_,eq,u⟩ := ih rfl
    exact ⟨_,eq,u.prepend r⟩

theorem Star.famIndices {key xs t} (p : Star (.fam key xs) t) :
    ∃ ys, t = .fam key ys ∧ Compute.Stars xs ys :=
  argumentPaths (.fam key) (by intro _ _ h; cases h with | fam r => exact ⟨_,rfl,r⟩) p

theorem Star.introFields {key j xs t} (p : Star (.intro key j xs) t) :
    ∃ ys, t = .intro key j ys ∧ Compute.Stars xs ys :=
  argumentPaths (.intro key j) (by intro _ _ h; cases h with | intro r => exact ⟨_,rfl,r⟩) p

theorem Star.packParts {s x y t} (p : Star (.pack s x y) t) :
    ∃ s' x' y', t = .pack s' x' y' ∧ Star s s' ∧ Star x x' ∧ Star y y' := by
  generalize e : Expr.pack s x y = z at p
  induction p generalizing s x y with
  | refl => exact ⟨_,_,_,e.symm,.refl,.refl,.refl⟩
  | cons h _ ih =>
    cases e
    cases h with
    | pack a b c =>
      obtain ⟨_,_,_,eq,p,q,r⟩ := ih rfl
      exact ⟨_,_,_,eq,.cons a p,.cons b q,.cons c r⟩

end Yuta.Metatheory

namespace Yuta.Typing
open Yuta.Term Yuta.Metatheory Expr

/-! ## Lists that join -/

/-- Two argument lists with a common reduct. -/
abbrev Meet := Paired Join

-- Keep the specialized relation on results used by transitivity and substitution.
theorem Meet.append {xs ys us vs} (h : Meet xs ys) (k : Meet us vs) : Meet (xs ++ us) (ys ++ vs) :=
  Paired.append h k
theorem Meet.reverse {xs ys} (h : Meet xs ys) : Meet xs.reverse ys.reverse := Paired.reverse h
theorem Meet.take {xs ys} (h : Meet xs ys) (n) : Meet (xs.take n) (ys.take n) := Paired.take h n

theorem Meet.refl (xs) : Meet xs xs := Paired.refl Join.refl xs
theorem Meet.symm {xs ys} (h : Meet xs ys) : Meet ys xs := Paired.symm Join.symm h
theorem Meet.trans {xs ys zs} (h : Meet xs ys) (k : Meet ys zs) : Meet xs zs :=
  Paired.trans Join.trans h k

theorem Pars.meet {xs ys} (h : Pars xs ys) : Meet xs ys :=
  h.mono Par.join

theorem starFam {xs t key} (h : Star (.fam key xs) t) : ∃ ys, t = .fam key ys ∧ Meet xs ys := by
  obtain ⟨ys,e,p⟩ := h.famIndices
  exact ⟨ys,e,p.mono StepsOf.join⟩

theorem Meet.of {k l xs ys} (h : Join (.fam k xs) (.fam l ys)) : k = l ∧ Meet xs ys := by
  obtain ⟨_,a,b⟩ := h
  obtain ⟨zs,rfl,p⟩ := starFam a
  obtain ⟨ws,e,q⟩ := starFam b
  cases e
  exact ⟨rfl,p.trans q.symm⟩

theorem Meet.apps {xs ys} (h : Meet xs ys) (t : Expr) : Join (apps t xs) (apps t ys) :=
  Join.ofArgs h (Yuta.Term.apps t) fun p => (Par.same t).spine p

end Yuta.Typing

namespace Yuta.Metatheory
open Yuta.Term
variable {d : Env} {g : Ctx} {a b t u : Expr}

theorem Join.plugBoth (p : Join a b) (xs) : Join (Yuta.Term.subst xs a) (Yuta.Term.subst xs b) := by
  rw [← runPlug]; exact p.runBoth _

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
    ∃ l r, TypesWith Listed (asSig d) g a (.univ l) ∧ TypesWith Listed (asSig d) (⟨b,a⟩::g) e (.univ r) ∧ Join (.univ (max l r)) T
  | .split x m t => ∃ ty b c A B, TypesWith Listed (asSig d) g x ty ∧ Join ty (.sigma b c A B) ∧
      Yuta.Typing.HasSort (TypesWith Listed (asSig d) (.index ty::g)) m ∧ TypesWith Listed (asSig d) (⟨c,B⟩::⟨b,A⟩::g) t (exposePair ty m) ∧
      Join (Yuta.Term.subst [x] m) T
  | .fam k xs => ∃ f, family d k = .ok f ∧ Inst d g [] (f.indices.map Binder.index) xs ∧ Join (.univ 0) T
  | .elim k p m bs x => ∃ f ix l, family d k = .ok f ∧ p.length = f.rows.length ∧
      bs.length = f.rows.length ∧ TypesWith Listed (asSig d) g m (motiveTy k f l) ∧ TypesWith Listed (asSig d) g x (.fam k ix) ∧
      Methods d g k m (f.rows.zipIdx.zip (p.zip bs)) ∧ Join (apps m (ix ++ [x])) T
  | .app f x => ∃ k b A B, TypesWith Listed (asSig d) g f (.pi k b A B) ∧ TypesWith Listed (asSig d) g x A ∧ Join (Yuta.Term.subst [x] B) T
  | .lam k m A e => Yuta.Typing.HasSort (TypesWith Listed (asSig d) g) A ∧ ∃ B, TypesWith Listed (asSig d) (⟨m,A⟩::g) e B ∧ Join (.pi k m A B) T
  | .pack S x y => Yuta.Typing.HasSort (TypesWith Listed (asSig d) g) S ∧ ∃ m n A B, Join S (.sigma m n A B) ∧
      Inst d g [] [⟨m,A⟩,⟨n,B⟩] [x,y] ∧ Join S T
  | .intro key j xs => ∃ f row, family d key = .ok f ∧ f.rows[j]? = some row ∧
      Inst d g [] (row.fields.map (Field.binding key)) xs ∧
      Join (.fam key (row.result.map (Yuta.Term.subst xs.reverse))) T

theorem _root_.Yuta.Typing.TypesWith.shape (j : TypesWith Listed (asSig d) g t a) : Shape d g a t := by
  obtain ⟨_,o,eq⟩ := Yuta.Typing.types_iff_origin.mp j
  cases o with
  | var h => exact ⟨_,h,eq⟩
  | univ => exact eq
  | global h =>
    obtain ⟨_,_,m,e,rfl⟩ := Yuta.Typing.Ordered.sourceEntry h
    exact ⟨_,m,e,eq⟩
  | pi l r | sigma l r => exact ⟨_,_,l,r,eq⟩
  | split x v m b => exact ⟨_,_,_,_,_,x,v,⟨_,m⟩,b,eq⟩
  | fam h a => obtain ⟨_,f,rfl⟩ := Yuta.Typing.Ordered.sourceFamily h; exact ⟨_,f,a,eq⟩
  | elim h p l x v _ _ m z =>
    obtain ⟨_,f,rfl⟩ := Yuta.Typing.Ordered.sourceFamily h
    rw [Yuta.Typing.Ordered.motiveZero] at m
    exact ⟨_,_,_,f,p,l,m,x.conv v,z,eq⟩
  | app fn v args =>
    cases args with
    | cons x _ => exact ⟨_,_,_,_,fn.conv v,by simpa using x,eq⟩
  | lam u h => exact ⟨⟨_,u⟩,_,h,eq⟩
  | pack u h l => exact ⟨⟨_,u⟩,_,_,_,_,h,l,eq⟩
  | intro e r h => obtain ⟨_,f,rfl⟩ := Yuta.Typing.Ordered.sourceFamily e; exact ⟨_,_,f,r,h,eq⟩

theorem _root_.Yuta.Typing.TypesWith.iff_shape : TypesWith Listed (asSig d) g t a ↔ Shape d g a t := by
  refine ⟨TypesWith.shape, ?_⟩
  cases t <;> simp only [Shape]
  case var => rintro ⟨_,h,p⟩; exact .conv (.var h) p
  case global => rintro ⟨⟨e,i⟩,h,k,p⟩; exact .conv (.global (Yuta.Typing.Ordered.listedEntry h k)) p
  case univ => exact fun p => .conv .univ p
  case pi => rintro ⟨_,_,l,r,p⟩; exact .conv (.pi l r) p
  case sigma => rintro ⟨_,_,l,r,p⟩; exact .conv (.sigma l r) p
  case split => rintro ⟨_,_,_,_,_,x,v,⟨_,m⟩,b,p⟩; exact .conv (.split x v m b) p
  case fam => rintro ⟨_,f,x,p⟩; exact .conv (.fam (Yuta.Typing.Ordered.found f) x) p
  case elim => rintro ⟨_,_,_,f,l,r,m,x,w,p⟩; exact .conv (.elimZero (Yuta.Typing.Ordered.found f) l r m x (.refl _) w) p
  case app => rintro ⟨_,_,_,_,f,x,p⟩; exact .conv (.app f (.refl _) (.cons (by simpa using x) .nil)) p
  case lam => rintro ⟨⟨_,u⟩,_,h,p⟩; exact .conv (.lam u h) p
  case pack => rintro ⟨⟨_,u⟩,_,_,_,_,h,l,p⟩; exact .conv (.pack u h l) p
  case intro => rintro ⟨_,_,f,r,h,p⟩; exact .conv (.intro (Yuta.Typing.Ordered.found f) r h) p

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

namespace Yuta.Admission
theorem Copyable.pi_iff {d free k b a t} :
    Copyable d free (.pi k b a t) ↔ k = .many := by
  constructor
  · rintro ⟨_,h,c⟩
    obtain ⟨_,_,rfl,_,_⟩ := h.pi
    exact copies_pi.mp c
  · exact fun h => ⟨_,.refl,copies_pi.mpr h⟩
end Yuta.Admission
