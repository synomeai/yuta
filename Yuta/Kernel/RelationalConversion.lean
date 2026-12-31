import Yuta.Kernel.Erase
import Yuta.Kernel.Copies
import Yuta.Kernel.Renaming

/-! What the relations of `Relation` ask of an equality between terms.
Equality by computation has it (`byComputing`), and so has the wider one of
`Moves`, which the second reading of a source uses. -/
namespace Yuta.Admission.Many
open Yuta.Term Yuta.Metatheory Expr
open Yuta.Typing (Meet)

/-- Two lists that are `E` in every place. -/
inductive Each (E : Expr → Expr → Prop) : List Expr → List Expr → Prop where
  | nil : Each E [] []
  | cons : E x y → Each E xs ys → Each E (x::xs) (y::ys)

section
variable {E : Expr → Expr → Prop} {xs ys us vs : List Expr}
theorem Each.append (h : Each E xs ys) (k : Each E us vs) : Each E (xs ++ us) (ys ++ vs) := by
  induction h with
  | nil => exact k
  | cons a _ ih => exact .cons a ih
theorem Each.reverse (h : Each E xs ys) : Each E xs.reverse ys.reverse := by
  induction h with
  | nil => exact .nil
  | cons a _ ih => rw [List.reverse_cons,List.reverse_cons]; exact ih.append (.cons a .nil)
theorem Each.take (h : Each E xs ys) (n) : Each E (xs.take n) (ys.take n) := by
  induction h generalizing n with
  | nil => simp only [List.take_nil]; exact .nil
  | cons a _ ih => cases n with | zero => exact .nil | succ n => exact .cons a (ih n)
theorem Each.drop (h : Each E xs ys) (n) : Each E (xs.drop n) (ys.drop n) := by
  induction h generalizing n with
  | nil => simp only [List.drop_nil]; exact .nil
  | cons a h ih => cases n with | zero => exact .cons a h | succ n => exact ih n
theorem Each.size (h : Each E xs ys) : xs.length = ys.length := by induction h <;> simp_all
theorem Each.get (h : Each E xs ys) : ∀ {i : Nat} {x y : Expr}, xs[i]? = some x → ys[i]? = some y → E x y := by
  induction h with
  | nil => intro i _ _ e; simp at e
  | cons p _ ih =>
    intro i x y e f
    cases i with
    | zero => cases e; cases f; exact p
    | succ i => exact ih e f
theorem Each.mono {F : Expr → Expr → Prop} (h : Each E xs ys) (w : ∀ {x y}, E x y → F x y) : Each F xs ys := by
  induction h with | nil => exact .nil | cons a _ ih => exact .cons (w a) ih
theorem Each.refl (r : ∀ x, E x x) : ∀ xs, Each E xs xs
  | [] => .nil
  | _::xs => .cons (r _) (Each.refl r xs)
theorem Each.symm (r : ∀ {x y}, E x y → E y x) (h : Each E xs ys) : Each E ys xs := by
  induction h with | nil => exact .nil | cons a _ ih => exact .cons (r a) ih
theorem Each.trans {zs} (r : ∀ {x y z}, E x y → E y z → E x z) (h : Each E xs ys) (k : Each E ys zs) : Each E xs zs := by
  induction h generalizing zs with
  | nil => exact k
  | cons a _ ih => cases k with | cons b k => exact .cons (r a b) (ih k)
/-- A list is changed in one place after the other. -/
theorem Each.along (r : ∀ x, E x x) (t : ∀ {x y z}, E x y → E y z → E x z) (h : Each E xs ys) (F : List Expr → Expr)
    (w : ∀ us {x y} vs, E x y → E (F (us ++ x::vs)) (F (us ++ y::vs))) : E (F xs) (F ys) := by
  suffices ∀ l, E (F (l ++ xs)) (F (l ++ ys)) by simpa using this []
  induction h with
  | nil => exact fun _ => r _
  | @cons x y xs ys a _ ih => exact fun l => t (w l xs a) (by simpa using ih (l ++ [y]))
end

theorem eachMap {E : Expr → Expr → Prop} {f : Expr → Expr} {xs ys} (h : Each (fun a b => E (f a) (f b)) xs ys) : Each E (xs.map f) (ys.map f) := by
  induction h with | nil => exact .nil | cons a _ ih => exact .cons a ih
theorem mapEach {E : Expr → Expr → Prop} {f : Expr → Expr} : ∀ {xs ys}, Each E (xs.map f) (ys.map f) → Each (fun a b => E (f a) (f b)) xs ys
  | [],[],_ => .nil
  | [],_::_,h => by cases h
  | _::_,[],h => by cases h
  | _::_,_::_,h => by cases h with | cons a b => exact .cons a (mapEach b)
theorem eachMeet {xs ys} (h : Meet xs ys) : Each Join xs ys := by
  induction h with | nil => exact .nil | cons a _ ih => exact .cons a ih
theorem meetEach {xs ys} (h : Each Join xs ys) : Meet xs ys := by
  induction h with | nil => exact .nil | cons a _ ih => exact .cons a ih

/-- An equality that computation keeps, and that keeps the shape of types and of constructors. -/
class Conv where
  eq : Expr → Expr → Prop
  symm : eq a b → eq b a
  trans : eq a b → eq b c → eq a c
  of : Join a b → eq a b
  erase : eq a b → eq (Many.erase a) (Many.erase b)
  inst (t) : Each eq xs ys → eq (Yuta.Term.subst xs t) (Yuta.Term.subst ys t)
  app : eq f g → eq x y → eq (.app f x) (.app g y)
  fam : Each eq xs ys → eq (.fam k xs) (.fam k ys)
  intro : Each eq xs ys → eq (.intro k j xs) (.intro k j ys)
  elim : eq x y → eq (.elim k p m bs x) (.elim k p m bs y)
  split : eq x y → eq (.split x m t) (.split y m t)
  ofPi : eq (.pi k b a t) (.pi k' b' a' t') → eq a a' ∧ ∀ {x y}, eq x y → eq (Yuta.Term.subst [x] t) (Yuta.Term.subst [y] t')
  ofSigma : eq (.sigma k b a t) (.sigma k' b' a' t') → eq a a' ∧ ∀ {x y}, eq x y → eq (Yuta.Term.subst [x] t) (Yuta.Term.subst [y] t')
  ofFam : eq (.fam k xs) (.fam l ys) → k = l ∧ Each eq xs ys
  ofIntro : eq (.intro k i xs) (.intro l j ys) → k = l ∧ i = j ∧ Each eq xs ys
  ofUniv : eq (.univ m) (.univ n) → m = n
  head : eq a b → Canonical.head a = some h → Canonical.head b = some h' → h = h'

/-- Variables are different from each other and from types, and terms that are
equal are so whatever the variables stand for. This is needed where a hidden type
is a variable that is left in its place. -/
class Conv.Free [Conv] : Prop where
  run (s : Sub) : Conv.eq a b → Conv.eq (Yuta.Metatheory.run s a) (Yuta.Metatheory.run s b)
  ofVar : Conv.eq (apps (.var n) xs) (apps (.var k) ys) → n = k ∧ Each Conv.eq xs ys
  neutral : Conv.eq (apps (.var n) xs) b → Canonical.head b = some h → False

theorem Conv.refl [Conv] (a : Expr) : Conv.eq a a := Conv.of (.refl _)
theorem Conv.apps [Conv] {t u xs ys} (h : Conv.eq t u) (k : Each Conv.eq xs ys) : Conv.eq (apps t xs) (apps u ys) := by
  induction k generalizing t u with
  | nil => exact h
  | cons a _ ih => exact ih (Conv.app h a)
@[elab_as_elim]
theorem fromEnd {α} {p : List α → Prop} (nil : p []) (snoc : ∀ xs x, p xs → p (xs ++ [x])) (xs : List α) : p xs := by
  rw [← List.reverse_reverse xs]
  induction xs.reverse with
  | nil => exact nil
  | cons x _ ih => rw [List.reverse_cons]; exact snoc _ x ih

theorem starVars {n : Nat} {xs : List Expr} {t} (p : Star (apps (.var n) xs) t) : ∃ ys, t = apps (.var n) ys ∧ Meet xs ys := by
  induction xs using fromEnd generalizing t with
  | nil => exact ⟨[],Yuta.Typing.starVar p,.nil⟩
  | snoc xs x ih =>
    have e : apps (.var n) (xs ++ [x]) = .app (apps (.var n) xs) x := by simp [apps]
    rw [e] at p
    obtain ⟨_,x',rfl,q,r⟩ := starHead p (by
      intro f' q
      obtain ⟨ys,rfl,_⟩ := ih q
      rintro ⟨_,_,_,_,e⟩
      induction ys using fromEnd with
      | nil => cases e
      | snoc => simp [apps] at e)
    obtain ⟨ys,rfl,m⟩ := ih q
    exact ⟨ys ++ [x'],by simp [apps],m.append (.cons r.join .nil)⟩

theorem appsVar {n k : Nat} {xs ys : List Expr} (h : apps (.var n) xs = apps (.var k) ys) : n = k ∧ xs = ys := by
  induction xs using fromEnd generalizing ys with
  | nil =>
    induction ys using fromEnd with
    | nil => cases h; exact ⟨rfl,rfl⟩
    | snoc => simp [apps] at h
  | snoc xs x ih =>
    induction ys using fromEnd with
    | nil => simp [apps] at h
    | snoc ys y =>
      simp only [apps,List.foldl_append,List.foldl_cons,List.foldl_nil,Expr.app.injEq] at h
      obtain ⟨rfl,rfl⟩ := ih h.1
      exact ⟨rfl,by rw [h.2]⟩

theorem starIntro {xs t key j} (h : Star (.intro key j xs) t) : ∃ ys, t = .intro key j ys ∧ Meet xs ys := by
  generalize e : Expr.intro key j xs = s at h
  induction h generalizing xs with
  | refl => exact ⟨_,e.symm,.refl _⟩
  | cons p _ ih =>
    subst e
    cases p with
    | intro p =>
      obtain ⟨ys,e,m⟩ := ih rfl
      exact ⟨ys,e,(Yuta.Typing.Pars.meet p).trans m⟩

theorem meetIntro {k l i j xs ys} (h : Join (.intro k i xs) (.intro l j ys)) : k = l ∧ i = j ∧ Meet xs ys := by
  obtain ⟨_,a,b⟩ := h
  obtain ⟨us,rfl,p⟩ := starIntro a
  obtain ⟨vs,e,q⟩ := starIntro b
  cases e
  exact ⟨rfl,rfl,p.trans q.symm⟩

theorem meetAt {xs ys : List Expr} (h : Meet xs ys) : ∀ {i : Nat} {x y : Expr}, xs[i]? = some x → ys[i]? = some y → Join x y := by
  induction h with
  | nil => intro i _ _ e; simp at e
  | cons p _ ih =>
    intro i x y e f
    cases i with
    | zero => cases e; cases f; exact p
    | succ i => exact ih e f

theorem Join.vars {n k xs ys} (h : Join (apps (.var n) xs) (apps (.var k) ys)) : n = k ∧ Meet xs ys := by
  obtain ⟨_,a,b⟩ := h
  obtain ⟨us,rfl,p⟩ := starVars a
  obtain ⟨vs,e,q⟩ := starVars b
  obtain ⟨rfl,rfl⟩ := appsVar e
  exact ⟨rfl,p.trans q.symm⟩

theorem joinOpen {a b x y} (h : Join a b) (k : Join x y) : Join (Yuta.Term.subst [x] a) (Yuta.Term.subst [y] b) :=
  (h.map (fun t => Yuta.Term.subst [x] t) fun q => q.inst (.same _)).trans ((Meet.cons k .nil).inst b)

/-- Equal by computation. -/
instance byComputing : Conv where
  eq := Join
  symm := .symm
  trans := .trans
  of := id
  erase := eraseJoin
  inst t k := (meetEach k).inst t
  app := .app
  fam k := (meetEach k).fam _
  intro k := (meetEach k).map _ fun p => .intro p
  elim h := h.map (fun t => .elim _ _ _ _ t) fun h => .elim (.same _) (.same _) h
  split h := h.map (fun t => .split t _ _) fun h => .split h (.same _) (.same _)
  ofPi h := ⟨h.pi.2.2.1,fun k => joinOpen h.pi.2.2.2 k⟩
  ofSigma h := ⟨h.sigma.2.2.1,fun k => joinOpen h.sigma.2.2.2 k⟩
  ofFam h := ⟨(Meet.of h).1,eachMeet (Meet.of h).2⟩
  ofIntro h := ⟨(meetIntro h).1,(meetIntro h).2.1,eachMeet (meetIntro h).2.2⟩
  ofUniv h := h.levels
  head h := Canonical.Join.head h
instance : Conv.Free where
  run s h := h.runBoth s
  ofVar h := ⟨(Join.vars h).1,eachMeet (Join.vars h).2⟩
  neutral h e := by
    obtain ⟨_,a,b⟩ := h
    obtain ⟨ys,rfl,_⟩ := starVars a
    have := Canonical.Star.head b e
    induction ys using fromEnd with
    | nil => cases this
    | snoc => simp [apps,Canonical.head] at this
end Yuta.Admission.Many
