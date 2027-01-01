import Yuta.Kernel_Reduction
import Yuta.Kernel_SubstitutionAction
namespace Yuta.Metatheory
open Yuta.Term

theorem Par.same (t : Expr) : Par t t := by
  induction t using Expr.rec (motive_2 := fun xs => Pars xs xs) <;> constructor <;> assumption

instance : Std.Refl Par := ⟨Par.same⟩

/-- Reduce both arguments of a binary constructor, from left to right. -/
theorem Star.map₂ {a b t u : Expr} (f : Expr → Expr → Expr)
    (congr : ∀ {a b t u}, Par a b → Par t u → Par (f a t) (f b u))
    (l : Star a b) (r : Star t u) : Star (f a t) (f b u) :=
  (l.map (f · t) (fun e => congr e (.same _))).trans
    (r.map (f b) (fun e => congr (.same _) e))

theorem runInputs (s : Sub) (key p m bs xs bits) :
    (inputs key p m bs xs bits).map (run s) =
      inputs key p (run s m) (bs.map (run s)) (xs.map (run s)) bits := by
  apply mapInputs
  intro x; simp [run,mapVars]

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
  exact Par.act (· = ·) (by rintro _ _ rfl i; exact .same _) (by rintro _ _ rfl; rfl) h rfl

theorem Par.sub {t w} (h : Par t w) {s r : Sub} (e : ∀ i, Par (s i) (r i)) :
    Par (run s t) (run r w) := by
  apply Par.act (fun s r => ∀ i, Par (s i) (r i)) (fun a => a) _ h e
  intro s r a i
  cases i with
  | zero => exact .var
  | succ i => exact (a i).shifted 1

/-- Substitution leaves the same shifted variable on either side past the list. -/
theorem plugRel {R : Expr → Expr → Prop} {xs ys : List Expr}
    (var : ∀ i, R (.var i) (.var i)) (len : xs.length = ys.length)
    (get : ∀ (i : Nat) x, xs[i]? = some x → ∃ y, ys[i]? = some y ∧ R x y) :
    ∀ i, R (plug xs i) (plug ys i) := by
  intro i
  unfold plug
  cases e : xs[i]? with
  | none =>
    have k := List.getElem?_eq_none_iff.mp e
    rw [len] at k
    rw [List.getElem?_eq_none k,len]; exact var _
  | some x => obtain ⟨_,k,v⟩ := get i x e; rw [k]; exact v

theorem Par.inst {t w xs ys} (h : Par t w) (l : Pars xs ys) :
    Par (Yuta.Term.subst xs t) (Yuta.Term.subst ys w) := by
  rw [← runPlug,← runPlug]
  exact h.sub (plugRel (fun _ => .var) l.size (fun _ _ e => l.atIndex e))

theorem relateApps {R : Expr → Expr → Prop} {t w xs ys}
    (app : ∀ {f g x y}, R f g → R x y → R (.app f x) (.app g y))
    (h : R t w) (l : Paired R xs ys) : R (apps t xs) (apps w ys) := by
  induction l generalizing t w with
  | nil => exact h
  | cons a _ ih => exact ih (app h a)

/-- Only recursive fields require the eliminator to preserve the relation. -/
theorem relateInputs {R : Expr → Expr → Prop} {key p m m' bs bs' xs ys}
    (l : Paired R xs ys) (bits)
    (step : ∀ {x y}, R x y → R (.elim key p m bs x) (.elim key p m' bs' y)) :
    Paired R (inputs key p m bs xs bits) (inputs key p m' bs' ys bits) := by
  induction l generalizing bits with
  | nil => exact .nil
  | cons h _ ih =>
    match bits with
    | [] => exact .nil
    | false :: tail => exact .cons h (ih tail)
    | true :: tail => exact .cons h (.cons (step h) (ih tail))

theorem Par.spine {t w xs ys} (h : Par t w) (l : Pars xs ys) : Par (apps t xs) (apps w ys) :=
  relateApps Par.app h l

theorem Pars.args {m m' bs bs' xs xs'} (a : Par m m') (b : Pars bs bs') (c : Pars xs xs') (key p bits) :
    Pars (inputs key p m bs xs bits) (inputs key p m' bs' xs' bits) :=
  relateInputs c bits (fun h => .elim a b h)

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
      obtain ⟨_,arm,br⟩ := t.atIndex e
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
        obtain ⟨_,arm,br⟩ := s.atIndex e
        exact ⟨_,br.spine (Pars.args l s u _ _ _),.iota r t v arm f (g.trans u.size)⟩
    | iota a b c E F _ =>
      obtain ⟨_,l,r⟩ := i a
      obtain ⟨_,s,t⟩ := j b
      obtain ⟨_,u,v⟩ := k c
      obtain ⟨_,arm,br⟩ := s.atIndex e
      obtain ⟨_,arm',br'⟩ := t.atIndex E
      cases Option.some.inj (arm.symm.trans arm')
      cases Option.some.inj (f.symm.trans F)
      exact ⟨_,br.spine (Pars.args l s u _ _ _),br'.spine (Pars.args r t v _ _ _)⟩

variable {a b c : Expr}
theorem confluence (p : Star a b) (q : Star a c) : Join b c :=
  StepsOf.confluence diamond p q

theorem Join.trans (p : Join a b) (q : Join b c) : Join a c := by
  obtain ⟨_,l,r⟩ := p
  obtain ⟨_,s,t⟩ := q
  obtain ⟨_,u,v⟩ := confluence r s
  exact ⟨_,l.trans u,t.trans v⟩
theorem Join.symm (p : Join a b) : Join b a := by obtain ⟨_,l,r⟩ := p; exact ⟨_,r,l⟩
theorem StepsOf.join (p : Star a b) : Join a b := ⟨_,p,.refl⟩
theorem Par.join (p : Par a b) : Join a b := StepsOf.join (.cons p .refl)
theorem Join.refl (a) : Join a a := StepsOf.join .refl
theorem Join.map (p : Join a b) (f : Expr → Expr)
    (lift : ∀ {u v}, Par u v → Par (f u) (f v)) : Join (f a) (f b) := by
  obtain ⟨_,l,r⟩ := p
  exact ⟨_,l.map f lift,r.map f lift⟩
#print axioms confluence
end Yuta.Metatheory
