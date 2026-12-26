import Yuta.Kernel.UK3.Action
namespace UK3
open UK2
mutual
inductive Par : Expr → Expr → Prop where
  | univ : Par (.univ l) (.univ l)
  | var : Par (.var i) (.var i)
  | global : Par (.global key) (.global key)
  | pi : Par a a' → Par t t' → Par (.pi k b a t) (.pi k b a' t')
  | sigma : Par a a' → Par t t' → Par (.sigma b c a t) (.sigma b c a' t')
  | lam : Par a a' → Par t t' → Par (.lam k b a t) (.lam k b a' t')
  | app : Par f f' → Par x x' → Par (.app f x) (.app f' x')
  | pack : Par s s' → Par x x' → Par y y' → Par (.pack s x y) (.pack s' x' y')
  | split : Par x x' → Par m m' → Par t t' → Par (.split x m t) (.split x' m' t')
  | fam : Pars X X' → Par (.fam key X) (.fam key X')
  | intro : Pars X X' → Par (.intro key j X) (.intro key j X')
  | elim : Par m m' → Pars B B' → Par x x' → Par (.elim key p m B x) (.elim key p m' B' x')
  | beta : Par t t' → Par x x' → Par (.app (.lam k b a t) x) (UK2.subst [x'] t')
  | pair : Par t t' → Par x x' → Par y y' → Par (.split (.pack S x y) M t) (UK2.subst [y',x'] t')
  | iota : Par m m' → Pars bs bs' → Pars xs xs' → bs'[j]? = some b' → p[j]? = some bits →
      bits.length = xs'.length → Par (.elim key p m bs (.intro key j xs)) (apps b' (inputs key p m' bs' xs' bits))
inductive Pars : List Expr → List Expr → Prop where
  | nil : Pars [] []
  | cons : Par x x' → Pars X X' → Pars (x::X) (x'::X')
end

theorem Par.same (t : Expr) : Par t t := by
  induction t using Expr.rec (motive_2 := fun xs => Pars xs xs) <;> constructor <;> assumption

theorem Pars.same (xs : List Expr) : Pars xs xs := by
  induction xs <;> constructor <;> first | assumption | apply Par.same

theorem Pars.size {xs ys} (h : Pars xs ys) : xs.length = ys.length := by
  induction xs generalizing ys <;> cases h <;> simp_all <;> solve_by_elim

theorem Pars.get {xs ys} (h : Pars xs ys) {j : Nat} {x} (e : xs[j]? = some x) :
    ∃ y, ys[j]? = some y ∧ Par x y := by
  induction xs generalizing ys j with
  | nil => simp at e
  | cons a xs ih =>
    cases h with
    | cons h t =>
      cases j with
      | zero => simp at e; subst x; exact ⟨_,rfl,h⟩
      | succ j => exact ih t e

theorem runInputs (s : Sub) (key p m bs xs bits) :
    (inputs key p m bs xs bits).map (run s) =
      inputs key p (run s m) (bs.map (run s)) (xs.map (run s)) bits := by
  induction xs generalizing bits with
  | nil => simp [inputs]
  | cons x xs ih =>
    cases bits with
    | nil => simp [inputs]
    | cons bit bits => unfold inputs at *; cases bit <;> simp [ih]

theorem Par.act (P : Sub → Sub → Prop) (v : ∀ {s r}, P s r → ∀ i, Par (s i) (r i))
    (u : ∀ {s r}, P s r → P (up s) (up r)) {t w} (h : Par t w) {s r} (e : P s r) :
    Par (run s t) (run r w) := by
  induction h using Par.rec (motive_2 := fun xs ys _ => ∀ {s r}, P s r →
    Pars (xs.map (run s)) (ys.map (run r))) generalizing s r with
  | var => simp; exact v e _
  | univ | global => simp; constructor
  | nil => intros; exact .nil
  | cons _ _ a b => rename_i _ _ l; exact .cons (a l) (b l)
  | beta _ _ a b => simp only [runApp,runLam,runSub,List.map_cons,List.map_nil]; exact .beta (a (u e)) (b e)
  | pair _ _ _ a b c => simp only [runSplit,runPack,runSub,List.map_cons,List.map_nil]; exact .pair (a (u (u e))) (b e) (c e)
  | iota _ _ _ arm bits len a b c =>
    simp only [runElim,runIntro,runApps,runInputs]
    exact .iota (a e) (b e) (c e) (by simp [arm]) bits (by simpa using len)
  | _ => simp only [runPi,runLam,runSigma,runSplit,runApp,runPack,runIntro,runFam,runElim]
         constructor <;> first | solve_by_elim [u] | assumption

theorem Par.shifted {t w} (h : Par t w) (n) : Par (lift n t) (lift n w) := by
  rw [← runShift]
  apply Par.act (fun s r => s = r ∧ ∀ i, ∃ j, s i = .var j) _ _ h ⟨rfl,fun i => ⟨_,rfl⟩⟩
  · rintro _ _ ⟨rfl,_⟩ i; exact .same _
  · rintro s _ ⟨rfl,h⟩
    refine ⟨rfl,?_⟩
    intro i
    cases i with
    | zero => exact ⟨_,rfl⟩
    | succ i => obtain ⟨j,h⟩ := h i; simp [up,h,lift,mapVars]

theorem Par.sub {t w} (h : Par t w) {s r : Sub} (e : ∀ i, Par (s i) (r i)) :
    Par (run s t) (run r w) := by
  apply Par.act (fun s r => ∀ i, Par (s i) (r i)) (fun a => a) _ h e
  intro s r a i
  cases i with
  | zero => exact .var
  | succ i => exact (a i).shifted 1

theorem Par.inst {t w xs ys} (h : Par t w) (l : Pars xs ys) :
    Par (UK2.subst xs t) (UK2.subst ys w) := by
  rw [← runPlug,← runPlug]
  apply h.sub
  intro i
  unfold plug
  cases e : xs[i]? with
  | none =>
    have k := List.getElem?_eq_none_iff.mp e
    rw [l.size] at k
    rw [List.getElem?_eq_none k,l.size]; exact .var
  | some x => obtain ⟨_,k,v⟩ := l.get e; rw [k]; exact v

theorem Par.spine {t w xs ys} (h : Par t w) (l : Pars xs ys) : Par (apps t xs) (apps w ys) := by
  induction xs generalizing ys t w with
  | nil => cases l; exact h
  | cons x xs ih => cases l with | cons a b => exact ih (w := .app w _) (.app h a) b

theorem Pars.args {m m' bs bs' xs xs'} (a : Par m m') (b : Pars bs bs') (c : Pars xs xs') (key p bits) :
    Pars (inputs key p m bs xs bits) (inputs key p m' bs' xs' bits) := by
  induction xs generalizing xs' bits with
  | nil => cases c; exact .nil
  | cons x xs ih =>
    cases c with
    | cons h t =>
      cases bits with
      | nil => exact .nil
      | cons bit bits =>
        cases bit
        · exact .cons h (ih t bits)
        · exact .cons h (.cons (.elim a b h) (ih t bits))


theorem diamond {a b c} (h : Par a b) (q : Par a c) : ∃ z, Par b z ∧ Par c z := by
  induction h using Par.rec (motive_2 := fun xs ys _ => ∀ {zs}, Pars xs zs → ∃ ws, Pars ys ws ∧ Pars zs ws)
      generalizing c with
  | univ | var | global => cases q; exact ⟨_,.same _,.same _⟩
  | nil => rename_i _ r; cases r; exact ⟨_,.nil,.nil⟩
  | cons _ _ i j =>
    rename_i _ r
    cases r with
    | cons a b =>
      obtain ⟨_,l,r⟩ := i a
      obtain ⟨_,s,t⟩ := j b
      exact ⟨_,.cons l s,.cons r t⟩
  | fam _ i => cases q with | fam a => obtain ⟨_,l,r⟩ := i a; exact ⟨_,.fam l,.fam r⟩
  | intro _ i => cases q with | intro a => obtain ⟨_,l,r⟩ := i a; exact ⟨_,.intro l,.intro r⟩
  | pi _ _ i j | sigma _ _ i j | lam _ _ i j =>
    cases q
    rename_i a b
    obtain ⟨_,l,r⟩ := i a
    obtain ⟨_,s,t⟩ := j b
    first | exact ⟨_,.pi l s,.pi r t⟩ | exact ⟨_,.lam l s,.lam r t⟩ | exact ⟨_,.sigma l s,.sigma r t⟩
  | pack _ _ _ i j k =>
    cases q with
    | pack a b c =>
      obtain ⟨_,l,r⟩ := i a
      obtain ⟨_,s,t⟩ := j b
      obtain ⟨_,u,v⟩ := k c
      exact ⟨_,.pack l s u,.pack r t v⟩
  | app h _ i j =>
    cases q with
    | app a b =>
      obtain ⟨_,l,r⟩ := i a
      obtain ⟨_,s,t⟩ := j b
      exact ⟨_,.app l s,.app r t⟩
    | beta a b =>
      cases h
      obtain ⟨_,l,r⟩ := i (.lam (.same _) a)
      obtain ⟨_,s,t⟩ := j b
      cases r with | lam _ d =>
        cases l
        case lam => rename_i e; exact ⟨_,.beta e s,d.inst (.cons t .nil)⟩
  | beta _ _ i j =>
    cases q with
    | beta a b =>
      obtain ⟨_,l,r⟩ := i a
      obtain ⟨_,s,t⟩ := j b
      exact ⟨_,l.inst (.cons s .nil),r.inst (.cons t .nil)⟩
    | app a b =>
      cases a with
      | lam _ a =>
        obtain ⟨_,l,r⟩ := i a
        obtain ⟨_,s,t⟩ := j b
        exact ⟨_,l.inst (.cons s .nil),.beta r t⟩
  | split h _ _ i j k =>
    cases q with
    | split a b c =>
      obtain ⟨_,l,r⟩ := i a
      obtain ⟨_,s,t⟩ := j b
      obtain ⟨_,u,v⟩ := k c
      exact ⟨_,.split l s u,.split r t v⟩
    | pair a b c =>
      cases h
      obtain ⟨_,l,r⟩ := i (.pack (.same _) b c)
      obtain ⟨_,s,t⟩ := k a
      cases r with
      | pack _ d e =>
        cases l with
        | pack _ f g => exact ⟨_,.pair s f g,t.inst (.cons e (.cons d .nil))⟩
  | pair _ _ _ i j k =>
    cases q with
    | pair a b c =>
      obtain ⟨_,l,r⟩ := i a
      obtain ⟨_,s,t⟩ := j b
      obtain ⟨_,u,v⟩ := k c
      exact ⟨_,l.inst (.cons u (.cons s .nil)),r.inst (.cons v (.cons t .nil))⟩
    | split z _ a =>
      cases z with
      | pack _ b c =>
        obtain ⟨_,l,r⟩ := i a
        obtain ⟨_,s,t⟩ := j b
        obtain ⟨_,u,v⟩ := k c
        exact ⟨_,l.inst (.cons u (.cons s .nil)),.pair r t v⟩
  | elim _ _ h i j k =>
    cases q with
    | elim a b c =>
      obtain ⟨_,l,r⟩ := i a
      obtain ⟨_,s,t⟩ := j b
      obtain ⟨_,u,v⟩ := k c
      exact ⟨_,.elim l s u,.elim r t v⟩
    | iota a b c e f g =>
      cases h
      obtain ⟨_,l,r⟩ := i a
      obtain ⟨_,s,t⟩ := j b
      obtain ⟨_,u,v⟩ := k (.intro c)
      obtain ⟨_,arm,br⟩ := t.get e
      cases u with
      | intro u => cases v with
        | intro v => exact ⟨_,.iota l s u arm f (g.trans v.size),br.spine (Pars.args r t v _ _ _)⟩
  | iota _ _ _ e f g i j k =>
    cases q with
    | elim a b z =>
      cases z with
      | intro c =>
        obtain ⟨_,l,r⟩ := i a
        obtain ⟨_,s,t⟩ := j b
        obtain ⟨_,u,v⟩ := k c
        obtain ⟨_,arm,br⟩ := s.get e
        exact ⟨_,br.spine (Pars.args l s u _ _ _),.iota r t v arm f (g.trans u.size)⟩
    | iota a b c E F _ =>
      obtain ⟨_,l,r⟩ := i a
      obtain ⟨_,s,t⟩ := j b
      obtain ⟨_,u,v⟩ := k c
      obtain ⟨_,arm,br⟩ := s.get e
      obtain ⟨_,arm',br'⟩ := t.get E
      cases Option.some.inj (arm.symm.trans arm')
      cases Option.some.inj (f.symm.trans F)
      exact ⟨_,br.spine (Pars.args l s u _ _ _),br'.spine (Pars.args r t v _ _ _)⟩

inductive Star : Expr → Expr → Prop where
  | refl : Star t t
  | cons : Par t u → Star u w → Star t w

def Join (a b : Expr) := ∃ z, Star a z ∧ Star b z
variable {a b c : Expr}
theorem Star.trans (p : Star a b) (q : Star b c) : Star a c := by
  induction p with
  | refl => exact q
  | cons l _ ih => exact .cons l (ih q)

theorem Star.map (p : Star a b) (f : Expr → Expr)
    (lift : ∀ {u v}, Par u v → Par (f u) (f v)) : Star (f a) (f b) := by
  induction p with
  | refl => exact .refl
  | cons l _ ih => exact .cons (lift l) ih

theorem strip (p : Star a b) (q : Par a c) : ∃ z, Par b z ∧ Star c z := by
  induction p generalizing c with
  | refl => exact ⟨_,q,.refl⟩
  | cons h _ ih =>
    obtain ⟨_,l,r⟩ := diamond h q
    obtain ⟨_,s,t⟩ := ih l
    exact ⟨_,s,.cons r t⟩

theorem confluence (p : Star a b) (q : Star a c) : Join b c := by
  induction p generalizing c with
  | refl => exact ⟨_,q,.refl⟩
  | cons h _ ih =>
    obtain ⟨_,u,v⟩ := strip q h
    obtain ⟨_,s,t⟩ := ih v
    exact ⟨_,s,.cons u t⟩

theorem Join.trans (p : Join a b) (q : Join b c) : Join a c := by
  obtain ⟨_,l,r⟩ := p
  obtain ⟨_,s,t⟩ := q
  obtain ⟨_,u,v⟩ := confluence r s
  exact ⟨_,l.trans u,t.trans v⟩
theorem Join.symm (p : Join a b) : Join b a := by obtain ⟨_,l,r⟩ := p; exact ⟨_,r,l⟩
theorem Star.join (p : Star a b) : Join a b := ⟨_,p,.refl⟩
theorem Par.join (p : Par a b) : Join a b := Star.join (.cons p .refl)
theorem Join.refl (a) : Join a a := Star.join .refl
theorem Join.map (p : Join a b) (f : Expr → Expr)
    (lift : ∀ {u v}, Par u v → Par (f u) (f v)) : Join (f a) (f b) := by
  obtain ⟨_,l,r⟩ := p
  exact ⟨_,l.map f lift,r.map f lift⟩
#print axioms confluence
end UK3
