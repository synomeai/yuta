import Yuta.Kernel.Interchange
import Yuta.Kernel.CanonicalValues

/-! `elim` with one branch that ignores its fields. For a closed proof of an
equation it computes to that branch, and for a proof that is still unknown it
does not compute at all. Let it always be its branch. The new rule does not
disturb computation (`Drift.confluence`), so terms that are equal with it show
the same value wherever a closed term of data is asked for (`Even.value`). That
is why the rule may be used under a binder: two functions that differ in such
moves agree at every argument. No relation indexed by types is needed. -/
namespace Yuta.Admission.Moves
open Yuta.Term Yuta.Metatheory Expr
open Yuta.Admission.Many (Under)
open Yuta.Metatheory.Compute (Stars starApp starPack starSplit starElim)

mutual
inductive Drop : Expr → Expr → Prop where
  | univ : Drop (.univ l) (.univ l)
  | var : Drop (.var i) (.var i)
  | global : Drop (.global key) (.global key)
  | pi : Drop a a' → Drop t t' → Drop (.pi k b a t) (.pi k b a' t')
  | sigma : Drop a a' → Drop t t' → Drop (.sigma b c a t) (.sigma b c a' t')
  | lam : Drop a a' → Drop t t' → Drop (.lam k b a t) (.lam k b a' t')
  | app : Drop f f' → Drop x x' → Drop (.app f x) (.app f' x')
  | pack : Drop s s' → Drop x x' → Drop y y' → Drop (.pack s x y) (.pack s' x' y')
  | split : Drop x x' → Drop m m' → Drop t t' → Drop (.split x m t) (.split x' m' t')
  | fam : Drops X X' → Drop (.fam key X) (.fam key X')
  | intro : Drops X X' → Drop (.intro key j X) (.intro key j X')
  | elim : Drop m m' → Drops B B' → Drop x x' → Drop (.elim key p m B x) (.elim key p m' B' x')
  | drop : bits.all (!·) = true → Under bits.length b t → Drop t t' → Drop (.elim key [bits] m [b] x) t'
inductive Drops : List Expr → List Expr → Prop where
  | nil : Drops [] []
  | cons : Drop x x' → Drops X X' → Drops (x::X) (x'::X')
end

theorem Drop.same (t : Expr) : Drop t t := by
  induction t using Expr.rec (motive_2 := fun xs => Drops xs xs) <;> constructor <;> assumption
theorem Drops.same (xs : List Expr) : Drops xs xs := by
  induction xs <;> constructor <;> first | assumption | apply Drop.same
theorem Drops.size {xs ys} (h : Drops xs ys) : xs.length = ys.length := by
  induction xs generalizing ys <;> cases h <;> simp_all <;> solve_by_elim
theorem Drops.get {xs ys} (h : Drops xs ys) {j : Nat} {x} (e : xs[j]? = some x) : ∃ y, ys[j]? = some y ∧ Drop x y := by
  induction xs generalizing ys j with
  | nil => simp at e
  | cons a xs ih =>
    cases h with
    | cons h t =>
      cases j with
      | zero => simp at e; subst x; exact ⟨_,rfl,h⟩
      | succ j => exact ih t e

theorem Drop.act (P : Sub → Sub → Prop) (v : ∀ {s r}, P s r → ∀ i, Drop (s i) (r i))
    (u : ∀ {s r}, P s r → P (up s) (up r)) {t w} (h : Drop t w) {s r} (e : P s r) : Drop (run s t) (run r w) := by
  induction h using Drop.rec (motive_2 := fun xs ys _ => ∀ {s r}, P s r → Drops (xs.map (run s)) (ys.map (run r))) generalizing s r with
  | var => simp; exact v e _
  | univ | global => simp; constructor
  | nil => intros; exact .nil
  | cons _ _ a b => rename_i _ _ l; exact .cons (a l) (b l)
  | drop f w _ ih => simp only [runElim,List.map_cons,List.map_nil]; exact .drop f (w.run s) (ih e)
  | _ => simp only [runPi,runLam,runSigma,runSplit,runApp,runPack,runIntro,runFam,runElim]
         constructor <;> first | solve_by_elim [u] | assumption

theorem Drop.shifted {t w} (h : Drop t w) (n) : Drop (lift n t) (lift n w) := by
  rw [← runShift]
  apply Drop.act (fun s r => s = r) _ _ h rfl
  · rintro _ _ rfl i; exact .same _
  · rintro s _ rfl; rfl
theorem Drop.sub {t w} (h : Drop t w) {s r : Sub} (e : ∀ i, Drop (s i) (r i)) : Drop (run s t) (run r w) := by
  apply Drop.act (fun s r => ∀ i, Drop (s i) (r i)) (fun a => a) _ h e
  intro s r a i
  cases i with
  | zero => exact .var
  | succ i => exact (a i).shifted 1
theorem Drop.inst {t w xs ys} (h : Drop t w) (l : Drops xs ys) : Drop (Yuta.Term.subst xs t) (Yuta.Term.subst ys w) := by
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
theorem Drop.spine {t w xs ys} (h : Drop t w) (l : Drops xs ys) : Drop (apps t xs) (apps w ys) := by
  induction xs generalizing ys t w with
  | nil => cases l; exact h
  | cons x xs ih => cases l with | cons a b => exact ih (w := .app w _) (.app h a) b
theorem Drops.args {m m' bs bs' xs xs'} (a : Drop m m') (b : Drops bs bs') (c : Drops xs xs') (key p bits) :
    Drops (inputs key p m bs xs bits) (inputs key p m' bs' xs' bits) := by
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

/-! ### A binder that is not used stays unused -/

theorem liftInj {t u : Expr} (h : lift 1 t = lift 1 u) : t = u := by
  have := congrArg (Yuta.Term.subst [.univ 0]) h
  rwa [Yuta.Typing.dropOne,Yuta.Typing.dropOne] at this

theorem Under.fixed {n b t} (w : Under n b t) {s} (h : run s b = b) : run s t = t := by
  induction w with
  | bare => exact h
  | under _ ih =>
    rw [runLam] at h
    have := (Expr.lam.inj h).2.2.2
    rw [show run (up s) (lift 1 _) = lift 1 (run s _) from runLift s 1 _] at this
    exact ih (liftInj this)

theorem Drop.fixed {t u} (h : Drop t u) : ∀ {s}, run s t = t → run s u = u := by
  induction h using Drop.rec (motive_2 := fun xs ys _ => ∀ {s}, xs.map (run s) = xs → ys.map (run s) = ys) with
  | drop _ w _ ih =>
    intro s e
    simp only [runElim,Expr.elim.injEq,List.map_cons,List.map_nil,List.cons.injEq] at e
    exact ih (Under.fixed w e.2.2.2.1.1)
  | nil => rfl
  | cons _ _ a b => rename_i e; simp only [List.map_cons,List.cons.injEq] at e ⊢; exact ⟨a e.1,b e.2⟩
  | _ => intro s e; simp_all

theorem Drop.lifted {t u} (h : Drop (lift 1 t) u) : ∃ v, u = lift 1 v ∧ Drop t v := by
  have e : lift 1 (Yuta.Term.subst [.univ 0] u) = u := by
    have f := h.fixed (s := Yuta.Metatheory.Sub.put (fun i => .var (i+1)) (.univ 0)) (by rw [snocLift,runShift])
    conv => rhs; rw [← f]
    rw [← runPlug,← runShift,runRun]
    congr 1
    funext i
    cases i with
    | zero => simp [plug,Yuta.Metatheory.Sub.put]
    | succ i => simp [plug,Yuta.Metatheory.Sub.put,runVar]
  refine ⟨_,e.symm,?_⟩
  have := h.inst (.cons (.same (.univ 0)) .nil)
  rwa [Yuta.Typing.dropOne] at this

theorem Under.drop {n b t} (w : Under n b t) : ∀ {c}, Drop b c → ∃ u, Under n c u ∧ Drop t u := by
  induction w with
  | bare => exact fun h => ⟨_,.bare,h⟩
  | under _ ih =>
    intro c h
    cases h with
    | lam _ h =>
      obtain ⟨_,rfl,q⟩ := Drop.lifted h
      obtain ⟨u,a,b⟩ := ih q
      exact ⟨u,.under a,b⟩
theorem Under.raise {n b t} (w : Under n b t) : ∀ {u}, Drop t u → ∃ c, Under n c u ∧ Drop b c := by
  induction w with
  | bare => exact fun h => ⟨_,.bare,h⟩
  | under _ ih =>
    intro u h
    obtain ⟨c,a,b⟩ := ih h
    exact ⟨_,.under a,.lam (.same _) (b.shifted 1)⟩
theorem Under.star {n b t} (w : Under n b t) : ∀ {c}, Star b c → ∃ u, Under n c u ∧ Star t u := by
  have one : ∀ {n b t}, Under n b t → ∀ {c}, Par b c → ∃ u, Under n c u ∧ Par t u := by
    intro n b t w
    induction w with
    | bare => exact fun h => ⟨_,.bare,h⟩
    | under _ ih =>
      intro c h
      cases h with
      | lam _ h =>
        obtain ⟨_,rfl,q⟩ := Yuta.Typing.parLift h
        obtain ⟨u,a,b⟩ := ih q
        exact ⟨u,.under a,b⟩
  intro c h
  induction h generalizing t with
  | refl => exact ⟨_,w,.refl⟩
  | cons p _ ih =>
    obtain ⟨_,a,b⟩ := one w p
    obtain ⟨u,c,d⟩ := ih a
    exact ⟨u,c,.cons b d⟩
theorem Under.same {n b t u} (w : Under n b t) (v : Under n b u) : t = u := by
  induction w generalizing u with
  | bare => cases v; rfl
  | under _ ih =>
    generalize e : Expr.lam _ _ _ _ = b at v
    cases v with
    | under v => simp only [Expr.lam.injEq] at e; exact ih (liftInj e.2.2.2 ▸ v)

theorem plainInputs {key p m bs} : ∀ {xs : List Expr} {bits}, bits.all (!·) = true → bits.length = xs.length → inputs key p m bs xs bits = xs
  | [],_,_,_ => by simp [inputs]
  | x::xs,[],_,l => by simp at l
  | x::xs,b::bits,f,l => by
    simp only [List.all_cons,Bool.and_eq_true,Bool.not_eq_true'] at f
    have := plainInputs (key := key) (p := p) (m := m) (bs := bs) (xs := xs) f.2 (by simpa using l)
    unfold inputs at this ⊢
    simp [f.1,this]

/-! ### The rule does not disturb computation -/

theorem Drop.diamond {a b c} (h : Drop a b) (q : Drop a c) : ∃ z, Drop b z ∧ Drop c z := by
  induction h using Drop.rec (motive_2 := fun xs ys _ => ∀ {zs}, Drops xs zs → ∃ ws, Drops ys ws ∧ Drops zs ws) generalizing c with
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
  | pi _ _ i j | sigma _ _ i j | lam _ _ i j | app _ _ i j =>
    cases q
    rename_i a b
    obtain ⟨_,l,r⟩ := i a
    obtain ⟨_,s,t⟩ := j b
    first | exact ⟨_,.pi l s,.pi r t⟩ | exact ⟨_,.lam l s,.lam r t⟩ | exact ⟨_,.sigma l s,.sigma r t⟩ | exact ⟨_,.app l s,.app r t⟩
  | pack _ _ _ i j k | split _ _ _ i j k =>
    cases q
    rename_i a b c
    obtain ⟨_,l,r⟩ := i a
    obtain ⟨_,s,t⟩ := j b
    obtain ⟨_,u,v⟩ := k c
    first | exact ⟨_,.pack l s u,.pack r t v⟩ | exact ⟨_,.split l s u,.split r t v⟩
  | elim _ hb _ i j k =>
    cases q with
    | elim a b c =>
      obtain ⟨_,l,r⟩ := i a
      obtain ⟨_,s,t⟩ := j b
      obtain ⟨_,u,v⟩ := k c
      exact ⟨_,.elim l s u,.elim r t v⟩
    | drop f w d =>
      obtain ⟨_,w',e⟩ := Under.raise w d
      obtain ⟨_,s,t⟩ := j (.cons e .nil)
      cases hb with
      | cons hb n =>
        cases n
        cases s with | cons s n => cases n; cases t with | cons t _ =>
          obtain ⟨_,x,_⟩ := Under.drop w hb
          obtain ⟨_,y,g⟩ := Under.drop x s
          obtain ⟨_,z,h⟩ := Under.drop w' t
          cases Under.same y z
          exact ⟨_,.drop f x g,h⟩
  | drop f w _ i =>
    cases q with
    | elim _ b _ =>
      cases b with
      | cons b n =>
        cases n
        obtain ⟨_,x,e⟩ := Under.drop w b
        obtain ⟨_,l,r⟩ := i e
        exact ⟨_,l,.drop f x r⟩
    | drop _ v d => cases Under.same w v; exact i d

/-- What a step of computation and the new rule have in common. -/
def Meets (b c : Expr) := ∃ e z, Drop b e ∧ Star e z ∧ Star c z

theorem Stars.join {xs ys : List Expr} (h : Pars xs ys) : Stars xs ys := by
  induction xs generalizing ys with
  | nil => cases h; exact .nil
  | cons x xs ih => cases h with | cons a b => exact .cons (.cons a .refl) (ih b)
theorem Stars.get {xs ys : List Expr} (h : Stars xs ys) {j : Nat} {x} (e : xs[j]? = some x) : ∃ y, ys[j]? = some y ∧ Star x y := by
  induction h generalizing j with
  | nil => simp at e
  | cons a _ ih =>
    cases j with
    | zero => simp at e; subst x; exact ⟨_,rfl,a⟩
    | succ j => exact ih e
theorem Stars.size {xs ys : List Expr} (h : Stars xs ys) : xs.length = ys.length := by induction h <;> simp_all

theorem starPi {k b a a' t t'} (p : Star a a') (q : Star t t') : Star (.pi k b a t) (.pi k b a' t') :=
  (p.map (.pi k b · t) (fun h => .pi h (.same _))).trans (q.map (.pi k b a' ·) (fun h => .pi (.same _) h))
theorem starSigma {k b a a' t t'} (p : Star a a') (q : Star t t') : Star (.sigma k b a t) (.sigma k b a' t') :=
  (p.map (.sigma k b · t) (fun h => .sigma h (.same _))).trans (q.map (.sigma k b a' ·) (fun h => .sigma (.same _) h))
theorem starLam {k b a a' t t'} (p : Star a a') (q : Star t t') : Star (.lam k b a t) (.lam k b a' t') :=
  (p.map (.lam k b · t) (fun h => .lam h (.same _))).trans (q.map (.lam k b a' ·) (fun h => .lam (.same _) h))
theorem starInst {t t' xs ys} (p : Star t t') (q : Stars xs ys) : Star (Yuta.Term.subst xs t) (Yuta.Term.subst ys t') :=
  (p.map (Yuta.Term.subst xs) (fun h => h.inst (.same _))).trans (q.under (Yuta.Term.subst · t') (fun h => (Par.same _).inst h))
theorem starSpine {t t' xs ys} (p : Star t t') (q : Stars xs ys) : Star (apps t xs) (apps t' ys) :=
  (p.map (apps · xs) (fun h => h.spine (.same _))).trans (q.under (apps t' ·) (fun h => (Par.same _).spine h))
theorem starArgs {m m' bs bs' xs xs'} (a : Star m m') (b : Stars bs bs') (c : Stars xs xs') (key p bits) :
    Stars (inputs key p m bs xs bits) (inputs key p m' bs' xs' bits) := by
  induction c generalizing bits with
  | nil => exact .nil
  | cons h _ ih =>
    cases bits with
    | nil => exact .nil
    | cons bit bits =>
      cases bit
      · exact .cons h (ih bits)
      · exact .cons h (.cons (starElim a b h) (ih bits))

theorem Drop.par {a b c} (h : Par a b) (q : Drop a c) : Meets b c := by
  induction h using Par.rec (motive_2 := fun xs ys _ => ∀ {zs}, Drops xs zs → ∃ es ws, Drops ys es ∧ Stars es ws ∧ Stars zs ws) generalizing c with
  | univ | var | global => cases q; exact ⟨_,_,.same _,.refl,.refl⟩
  | nil => rename_i _ r; cases r; exact ⟨_,_,.nil,.nil,.nil⟩
  | cons _ _ i j =>
    rename_i _ r
    cases r with
    | cons a b =>
      obtain ⟨_,_,d,l,r⟩ := i a
      obtain ⟨_,_,e,s,t⟩ := j b
      exact ⟨_,_,.cons d e,.cons l s,.cons r t⟩
  | fam _ i => cases q with | fam a => obtain ⟨_,_,d,l,r⟩ := i a; exact ⟨_,_,.fam d,l.under _ .fam,r.under _ .fam⟩
  | intro _ i => cases q with | intro a => obtain ⟨_,_,d,l,r⟩ := i a; exact ⟨_,_,.intro d,l.under _ .intro,r.under _ .intro⟩
  | pi _ _ i j | sigma _ _ i j | lam _ _ i j | app _ _ i j =>
    cases q
    rename_i a b
    obtain ⟨_,_,d,l,r⟩ := i a
    obtain ⟨_,_,e,s,t⟩ := j b
    first
      | exact ⟨_,_,.pi d e,starPi l s,starPi r t⟩ | exact ⟨_,_,.lam d e,starLam l s,starLam r t⟩
      | exact ⟨_,_,.sigma d e,starSigma l s,starSigma r t⟩ | exact ⟨_,_,.app d e,starApp l s,starApp r t⟩
  | pack _ _ _ i j k | split _ _ _ i j k =>
    cases q
    rename_i a b c
    obtain ⟨_,_,d,l,r⟩ := i a
    obtain ⟨_,_,e,s,t⟩ := j b
    obtain ⟨_,_,f,u,v⟩ := k c
    first | exact ⟨_,_,.pack d e f,starPack l s u,starPack r t v⟩ | exact ⟨_,_,.split d e f,starSplit l s u,starSplit r t v⟩
  | beta _ _ i j =>
    cases q with
    | app a b =>
      cases a with
      | lam _ a =>
        obtain ⟨_,_,d,l,r⟩ := i a
        obtain ⟨_,_,e,s,t⟩ := j b
        exact ⟨_,_,d.inst (.cons e .nil),starInst l (.cons s .nil),.cons (.beta (.same _) (.same _)) (starInst r (.cons t .nil))⟩
  | pair _ _ _ i j k =>
    cases q with
    | split z _ a =>
      cases z with
      | pack _ b c =>
        obtain ⟨_,_,d,l,r⟩ := i a
        obtain ⟨_,_,e,s,t⟩ := j b
        obtain ⟨_,_,f,u,v⟩ := k c
        exact ⟨_,_,d.inst (.cons f (.cons e .nil)),starInst l (.cons u (.cons s .nil)),
          .cons (.pair (.same _) (.same _) (.same _)) (starInst r (.cons v (.cons t .nil)))⟩
  | elim _ hb _ i j k =>
    cases q with
    | elim a b c =>
      obtain ⟨_,_,d,l,r⟩ := i a
      obtain ⟨_,_,e,s,t⟩ := j b
      obtain ⟨_,_,f,u,v⟩ := k c
      exact ⟨_,_,.elim d e f,starElim l s u,starElim r t v⟩
    | drop f w d =>
      obtain ⟨_,w',e⟩ := Under.raise w d
      obtain ⟨_,_,g,s,t⟩ := j (.cons e .nil)
      cases hb with
      | cons hb n =>
        cases n
        cases g with | cons g n => cases n; cases s with | cons s n => cases n; cases t with | cons t _ =>
          obtain ⟨_,x,_⟩ := Under.star w (.cons hb .refl)
          obtain ⟨_,y,g⟩ := Under.drop x g
          obtain ⟨_,z,s⟩ := Under.star y s
          obtain ⟨_,z',t⟩ := Under.star w' t
          cases Under.same z z'
          exact ⟨_,_,.drop f x g,s,t⟩
  | @iota _ _ _ _ _ _ j' _ _ _ _ _ hb _ arm route len i j k =>
    cases q with
    | elim a b z =>
      cases z with
      | intro c =>
        obtain ⟨_,_,d,l,r⟩ := i a
        obtain ⟨_,_,e,s,t⟩ := j b
        obtain ⟨_,_,f,u,v⟩ := k c
        obtain ⟨_,arm₁,e₁⟩ := e.get arm
        obtain ⟨_,arm₂,s₁⟩ := Stars.get s arm₁
        refine ⟨_,_,e₁.spine (Drops.args d e f _ _ _),starSpine s₁ (starArgs l s u _ _ _),
          (starElim r t (v.under _ .intro)).trans (.cons (.iota (.same _) (.same _) (.same _) arm₂ route ?_) .refl)⟩
        rw [len,f.size,Stars.size u]
    | drop f w d =>
      obtain ⟨_,w',e⟩ := Under.raise w d
      obtain ⟨_,_,g,s,t⟩ := j (.cons e .nil)
      cases hb with
      | cons hb n =>
        cases n
        cases g with | cons g n => cases n; cases s with | cons s n => cases n; cases t with | cons t _ =>
          match j',arm,route with
          | 0,arm,route =>
          cases arm; cases route
          obtain ⟨_,z',t⟩ := Under.star w' t
          rw [plainInputs f len]
          refine ⟨_,_,g.spine (.same _),(s.map (apps · _) (fun h => h.spine (.same _))).trans ?_,t⟩
          simpa [apps] using z'.star _ len.symm []

/-- One step of computation, or of the new rule. -/
inductive Drift : Expr → Expr → Prop where
  | refl : Drift t t
  | par : Par t u → Drift u w → Drift t w
  | drop : Drop t u → Drift u w → Drift t w
variable {a b c d : Expr}
theorem Drift.trans (p : Drift a b) (q : Drift b c) : Drift a c := by
  induction p with
  | refl => exact q
  | par l _ ih => exact .par l (ih q)
  | drop l _ ih => exact .drop l (ih q)
theorem Drift.star (p : Star a b) : Drift a b := by induction p with | refl => exact .refl | cons l _ ih => exact .par l ih
theorem Drift.map (p : Drift a b) (f : Expr → Expr) (l : ∀ {u v}, Par u v → Par (f u) (f v))
    (r : ∀ {u v}, Drop u v → Drop (f u) (f v)) : Drift (f a) (f b) := by
  induction p with
  | refl => exact .refl
  | par h _ ih => exact .par (l h) ih
  | drop h _ ih => exact .drop (r h) ih

theorem Drop.star (p : Star a b) (q : Drop a c) : Meets b c := by
  induction p generalizing c with
  | refl => exact ⟨_,_,q,.refl,.refl⟩
  | cons h _ ih =>
    obtain ⟨_,_,x,l,r⟩ := Drop.par h q
    obtain ⟨_,_,y,s,t⟩ := ih x
    obtain ⟨_,u,v⟩ := Yuta.Metatheory.confluence l t
    exact ⟨_,_,y,s.trans v,r.trans u⟩

/-- The rule once, and then computation. -/
def Late (a b : Expr) := ∃ d, Drop a d ∧ Star d b

theorem Late.diamond (p : Late a b) (q : Late a c) : ∃ z, Late b z ∧ Late c z := by
  obtain ⟨_,p,l⟩ := p
  obtain ⟨_,q,r⟩ := q
  obtain ⟨_,s,t⟩ := p.diamond q
  obtain ⟨_,_,x,u,v⟩ := s.star l
  obtain ⟨_,_,y,w,z⟩ := t.star r
  obtain ⟨_,m,n⟩ := Yuta.Metatheory.confluence v z
  exact ⟨_,⟨_,x,u.trans m⟩,⟨_,y,w.trans n⟩⟩

inductive Lates : Expr → Expr → Prop where
  | refl : Lates t t
  | cons : Late t u → Lates u w → Lates t w
theorem Drift.lates (p : Drift a b) : Lates a b := by
  induction p with
  | refl => exact .refl
  | par h _ ih => exact .cons ⟨_,.same _,.cons h .refl⟩ ih
  | drop h _ ih => exact .cons ⟨_,h,.refl⟩ ih
theorem Lates.drift (p : Lates a b) : Drift a b := by
  induction p with
  | refl => exact .refl
  | cons h _ ih => obtain ⟨_,x,y⟩ := h; exact .drop x ((Drift.star y).trans ih)
theorem Lates.strip (p : Lates a b) (q : Late a c) : ∃ z, Late b z ∧ Lates c z := by
  induction p generalizing c with
  | refl => exact ⟨_,q,.refl⟩
  | cons h _ ih =>
    obtain ⟨_,l,r⟩ := h.diamond q
    obtain ⟨_,s,t⟩ := ih l
    exact ⟨_,s,.cons r t⟩

/-- **The new rule does not disturb computation.** -/
theorem Drift.confluence (p : Drift a b) (q : Drift a c) : ∃ z, Drift b z ∧ Drift c z := by
  have : ∀ {a b c}, Lates a b → Lates a c → ∃ z, Lates b z ∧ Lates c z := by
    intro a b c p q
    induction p generalizing c with
    | refl => exact ⟨_,q,.refl⟩
    | cons h _ ih =>
      obtain ⟨_,u,v⟩ := q.strip h
      obtain ⟨_,s,t⟩ := ih v
      exact ⟨_,s,.cons u t⟩
  obtain ⟨_,l,r⟩ := this p.lates q.lates
  exact ⟨_,l.drift,r.drift⟩

/-- Equal by computation and the new rule. -/
def Even (a b : Expr) := ∃ z, Drift a z ∧ Drift b z
theorem Even.refl (a) : Even a a := ⟨_,.refl,.refl⟩
theorem Even.symm (p : Even a b) : Even b a := by obtain ⟨_,l,r⟩ := p; exact ⟨_,r,l⟩
theorem Even.trans (p : Even a b) (q : Even b c) : Even a c := by
  obtain ⟨_,l,r⟩ := p
  obtain ⟨_,s,t⟩ := q
  obtain ⟨_,u,v⟩ := r.confluence s
  exact ⟨_,l.trans u,t.trans v⟩
theorem Even.of (p : Join a b) : Even a b := by obtain ⟨_,l,r⟩ := p; exact ⟨_,.star l,.star r⟩
theorem Even.map (p : Even a b) (f : Expr → Expr) (l : ∀ {u v}, Par u v → Par (f u) (f v))
    (r : ∀ {u v}, Drop u v → Drop (f u) (f v)) : Even (f a) (f b) := by
  obtain ⟨_,x,y⟩ := p
  exact ⟨_,x.map f l r,y.map f l r⟩
open Yuta.Admission.Many (Each)
theorem parsAlong (h : Par a b) (vs) : ∀ us, Pars (us ++ a::vs) (us ++ b::vs)
  | [] => .cons h (.same vs)
  | u::us => .cons (.same u) (parsAlong h vs us)
theorem dropsAlong (h : Drop a b) (vs) : ∀ us, Drops (us ++ a::vs) (us ++ b::vs)
  | [] => .cons h (.same vs)
  | u::us => .cons (.same u) (dropsAlong h vs us)
theorem Even.along {xs ys} (h : Each Even xs ys) (F : List Expr → Expr) (p : ∀ {us vs}, Pars us vs → Par (F us) (F vs))
    (d : ∀ {us vs}, Drops us vs → Drop (F us) (F vs)) : Even (F xs) (F ys) :=
  h.along .refl .trans F fun us {x y} vs e => e.map (fun x => F (us ++ x::vs))
    (fun q => p (parsAlong q vs us)) fun q => d (dropsAlong q vs us)
theorem Even.inst {a b xs ys} (p : Even a b) (q : Each Even xs ys) : Even (Yuta.Term.subst xs a) (Yuta.Term.subst ys b) :=
  (p.map (Yuta.Term.subst xs) (fun h => h.inst (.same _)) fun h => h.inst (.same _)).trans
    (.along q (fun xs => Yuta.Term.subst xs b) (fun h => (Par.same _).inst h) fun h => (Drop.same _).inst h)
theorem Even.app {f g x y} (p : Even f g) (q : Even x y) : Even (.app f x) (.app g y) :=
  (p.map (.app · x) (fun h => .app h (.same _)) fun h => .app h (.same _)).trans
    (q.map (.app g) (fun h => .app (.same _) h) fun h => .app (.same _) h)

/-! ### What the new rule leaves as it is -/

theorem eachPars : ∀ {xs ys}, Pars xs ys → Each Even xs ys
  | [],_,h => by cases h; exact .nil
  | _::_,_,h => by cases h with | cons a b => exact .cons (.of a.join) (eachPars b)
theorem eachDrops : ∀ {xs ys}, Drops xs ys → Each Even xs ys
  | [],_,h => by cases h; exact .nil
  | _::_,_,h => by cases h with | cons a b => exact .cons ⟨_,.drop a .refl,.refl⟩ (eachDrops b)
theorem Even.par (h : Par a b) : Even a b := .of h.join
theorem Even.drop (h : Drop a b) : Even a b := ⟨_,.drop h .refl,.refl⟩

/-- What each step keeps is kept. -/
theorem Drift.keeps {I : Expr → Prop} (p : ∀ {t u}, I t → Par t u → I u) (d : ∀ {t u}, I t → Drop t u → I u)
    (h : Drift a b) (i : I a) : I b := by
  induction h with
  | refl => exact i
  | par h _ ih => exact ih (p i h)
  | drop h _ ih => exact ih (d i h)

theorem Drift.fam {k xs t} (h : Drift (.fam k xs) t) : ∃ ys, t = .fam k ys ∧ Each Even xs ys := by
  refine h.keeps (I := fun t => ∃ ys, t = .fam k ys ∧ Each Even xs ys) ?_ ?_ ⟨_,rfl,.refl .refl _⟩
  · rintro _ _ ⟨ys,rfl,m⟩ q; cases q with | fam q => exact ⟨_,rfl,m.trans .trans (eachPars q)⟩
  · rintro _ _ ⟨ys,rfl,m⟩ q; cases q with | fam q => exact ⟨_,rfl,m.trans .trans (eachDrops q)⟩
theorem Drift.intro {k j xs t} (h : Drift (.intro k j xs) t) : ∃ ys, t = .intro k j ys ∧ Each Even xs ys := by
  refine h.keeps (I := fun t => ∃ ys, t = .intro k j ys ∧ Each Even xs ys) ?_ ?_ ⟨_,rfl,.refl .refl _⟩
  · rintro _ _ ⟨ys,rfl,m⟩ q; cases q with | intro q => exact ⟨_,rfl,m.trans .trans (eachPars q)⟩
  · rintro _ _ ⟨ys,rfl,m⟩ q; cases q with | intro q => exact ⟨_,rfl,m.trans .trans (eachDrops q)⟩
theorem Drift.pi {k m x y t} (h : Drift (.pi k m x y) t) : ∃ x' y', t = .pi k m x' y' ∧ Even x x' ∧ Even y y' := by
  refine h.keeps (I := fun t => ∃ x' y', t = .pi k m x' y' ∧ Even x x' ∧ Even y y') ?_ ?_ ⟨_,_,rfl,.refl _,.refl _⟩
  · rintro _ _ ⟨_,_,rfl,p,q⟩ h; cases h with | pi r s => exact ⟨_,_,rfl,p.trans (.par r),q.trans (.par s)⟩
  · rintro _ _ ⟨_,_,rfl,p,q⟩ h; cases h with | pi r s => exact ⟨_,_,rfl,p.trans (.drop r),q.trans (.drop s)⟩
theorem Drift.sigma {k m x y t} (h : Drift (.sigma k m x y) t) : ∃ x' y', t = .sigma k m x' y' ∧ Even x x' ∧ Even y y' := by
  refine h.keeps (I := fun t => ∃ x' y', t = .sigma k m x' y' ∧ Even x x' ∧ Even y y') ?_ ?_ ⟨_,_,rfl,.refl _,.refl _⟩
  · rintro _ _ ⟨_,_,rfl,p,q⟩ h; cases h with | sigma r s => exact ⟨_,_,rfl,p.trans (.par r),q.trans (.par s)⟩
  · rintro _ _ ⟨_,_,rfl,p,q⟩ h; cases h with | sigma r s => exact ⟨_,_,rfl,p.trans (.drop r),q.trans (.drop s)⟩
theorem Drift.univ {n t} (h : Drift (.univ n) t) : t = .univ n := by
  refine h.keeps (I := (· = .univ n)) ?_ ?_ rfl
  · rintro _ _ rfl q; cases q; rfl
  · rintro _ _ rfl q; cases q; rfl
theorem Drift.head {h} (p : Drift a b) (e : Canonical.head a = some h) : Canonical.head b = some h := by
  refine p.keeps (I := (Canonical.head · = some h)) ?_ ?_ e
  · intro _ _ i q; exact Canonical.Star.head (.cons q .refl) i
  · intro _ _ i q; cases q <;> simp_all [Canonical.head]
theorem dropVars {n : Nat} {xs : List Expr} {t} (p : Drop (apps (.var n) xs) t) : ∃ ys, t = apps (.var n) ys ∧ Each Even xs ys := by
  induction xs using Many.fromEnd generalizing t with
  | nil => cases p; exact ⟨[],rfl,.nil⟩
  | snoc xs x ih =>
    have e : apps (.var n) (xs ++ [x]) = .app (apps (.var n) xs) x := by simp [apps]
    rw [e] at p
    cases p with
    | app p q =>
      obtain ⟨ys,rfl,m⟩ := ih p
      exact ⟨ys ++ [_],by simp [apps],m.append (.cons (.drop q) .nil)⟩
theorem Drift.vars {n xs t} (h : Drift (apps (.var n) xs) t) : ∃ ys, t = apps (.var n) ys ∧ Each Even xs ys := by
  refine h.keeps (I := fun t => ∃ ys, t = apps (.var n) ys ∧ Each Even xs ys) ?_ ?_ ⟨_,rfl,.refl .refl _⟩
  · rintro _ _ ⟨ys,rfl,m⟩ q
    obtain ⟨zs,rfl,r⟩ := Many.starVars (.cons q .refl)
    exact ⟨_,rfl,m.trans .trans ((Many.eachMeet r).mono .of)⟩
  · rintro _ _ ⟨ys,rfl,m⟩ q
    obtain ⟨zs,rfl,r⟩ := dropVars q
    exact ⟨_,rfl,m.trans .trans r⟩

theorem Under.erased {n b t} (w : Under n b t) : Under n (Many.erase b) (Many.erase t) := by
  induction w with
  | bare => exact .bare
  | under _ ih => simp only [Many.erase,Many.eraseLift]; exact .under ih
theorem Drop.erased {t u} (h : Drop t u) : Drop (Many.erase t) (Many.erase u) := by
  induction h using Drop.rec (motive_2 := fun xs ys _ => Drops (xs.map Many.erase) (ys.map Many.erase)) with
  | nil => exact .nil
  | cons _ _ a b => exact .cons a b
  | drop f w _ ih => simp only [Many.erase]; exact .drop f (Under.erased w) ih
  | _ => simp only [Many.erase]; constructor <;> first | assumption | exact .same _

theorem Even.run (h : Even a b) (s : Sub) : Even (Yuta.Metatheory.run s a) (Yuta.Metatheory.run s b) :=
  h.map (Yuta.Metatheory.run s) (fun h => h.sub fun _ => .same _) fun h => h.sub fun _ => .same _
theorem Even.fam {k xs ys} (h : Each Even xs ys) : Even (.fam k xs) (.fam k ys) := .along h (.fam _) (fun h => .fam h) fun h => .fam h
theorem Even.intro {k j xs ys} (h : Each Even xs ys) : Even (.intro k j xs) (.intro k j ys) := .along h (.intro _ _) (fun h => .intro h) fun h => .intro h
theorem Even.elim {k p m bs x y} (h : Even x y) : Even (.elim k p m bs x) (.elim k p m bs y) :=
  h.map (.elim _ _ _ _) (fun h => .elim (.same _) (.same _) h) fun h => .elim (.same _) (.same _) h
theorem Even.split {m t x y} (h : Even x y) : Even (.split x m t) (.split y m t) :=
  h.map (.split · _ _) (fun h => .split h (.same _) (.same _)) fun h => .split h (.same _) (.same _)
theorem Even.pi {k b k' b' a a' t t'} (h : Even (.pi k b a t) (.pi k' b' a' t')) : Even a a' ∧ Even t t' := by
  obtain ⟨_,l,r⟩ := h
  obtain ⟨_,_,rfl,a,b⟩ := l.pi
  obtain ⟨_,_,e,c,d⟩ := r.pi
  cases e; exact ⟨a.trans c.symm,b.trans d.symm⟩
theorem Even.sigma {k b k' b' a a' t t'} (h : Even (.sigma k b a t) (.sigma k' b' a' t')) : Even a a' ∧ Even t t' := by
  obtain ⟨_,l,r⟩ := h
  obtain ⟨_,_,rfl,a,b⟩ := l.sigma
  obtain ⟨_,_,e,c,d⟩ := r.sigma
  cases e; exact ⟨a.trans c.symm,b.trans d.symm⟩
theorem Even.ofFam {k l xs ys} (h : Even (.fam k xs) (.fam l ys)) : k = l ∧ Each Even xs ys := by
  obtain ⟨_,l,r⟩ := h
  obtain ⟨_,rfl,a⟩ := l.fam
  obtain ⟨_,e,b⟩ := r.fam
  cases e; exact ⟨rfl,a.trans .trans (b.symm .symm)⟩
theorem Even.ofIntro {k l i j xs ys} (h : Even (.intro k i xs) (.intro l j ys)) : k = l ∧ i = j ∧ Each Even xs ys := by
  obtain ⟨_,l,r⟩ := h
  obtain ⟨_,rfl,a⟩ := l.intro
  obtain ⟨_,e,b⟩ := r.intro
  cases e; exact ⟨rfl,rfl,a.trans .trans (b.symm .symm)⟩
theorem Even.levels {m n} (h : Even (.univ m) (.univ n)) : m = n := by
  obtain ⟨_,l,r⟩ := h
  cases l.univ; cases r.univ; rfl
theorem Even.head {h h'} (p : Even a b) (e : Canonical.head a = some h) (f : Canonical.head b = some h') : h = h' := by
  obtain ⟨_,l,r⟩ := p
  exact Option.some.inj ((l.head e).symm.trans (r.head f))

/-- Equal by computation and the new rule, as `Relation` asks of an equality. -/
@[reducible] def byMoving : Many.Conv where
  eq := Even
  symm := .symm
  trans := .trans
  of := .of
  erase h := h.map Many.erase Many.erasePar .erased
  inst _ := .inst (.refl _)
  app := .app
  fam := .fam
  intro := .intro
  elim := .elim
  split := .split
  ofPi h := ⟨h.pi.1,fun k => .inst h.pi.2 (.cons k .nil)⟩
  ofSigma h := ⟨h.sigma.1,fun k => .inst h.sigma.2 (.cons k .nil)⟩
  ofFam h := Even.ofFam h
  ofIntro h := Even.ofIntro h
  ofUniv h := Even.levels h
  head h := Even.head h
theorem movingFree : @Many.Conv.Free byMoving := @Many.Conv.Free.mk byMoving (fun s h => Even.run h s)
  (fun h => by
    obtain ⟨_,l,r⟩ := h
    obtain ⟨_,rfl,a⟩ := l.vars
    obtain ⟨_,e,b⟩ := r.vars
    obtain ⟨rfl,rfl⟩ := Many.appsVar e
    exact ⟨rfl,a.trans .trans (b.symm .symm)⟩)
  fun h e => by
    obtain ⟨_,l,r⟩ := h
    obtain ⟨ys,rfl,_⟩ := l.vars
    have := r.head e
    induction ys using Many.fromEnd with
    | nil => cases this
    | snoc => simp [apps,Canonical.head] at this

/-- Nothing in particular for every variable. -/
def closing : Sub := fun _ => .univ 0
theorem closed (t : Expr) (s : Sub) : Yuta.Metatheory.run s (Yuta.Metatheory.run closing t) = Yuta.Metatheory.run closing t := by
  rw [runRun]; congr 1; funext i; exact runUniv ..
theorem closingSame {t : Expr} (h : ∀ s, Yuta.Metatheory.run s t = t) : Yuta.Metatheory.run closing t = t := h _

/-- The same, once every variable is replaced by one closed term. Then every
term is equal to a closed one (`toClosed`), so what is shown for the closed
members of a type holds for all of them. -/
@[reducible] def byClosing : Many.Conv where
  eq a b := Even (Yuta.Metatheory.run closing a) (Yuta.Metatheory.run closing b)
  symm := .symm
  trans := .trans
  of h := (Even.of h).run _
  erase h := by
    have e : Many.erase ∘ closing = closing := by funext i; simp [closing,Many.erase]
    have := h.map Many.erase Many.erasePar .erased
    rwa [Many.eraseRun,Many.eraseRun,e] at this
  inst {xs ys} t k := by
    rw [runSub,runSub,k.size]
    exact .inst (.refl _) (Many.eachMap k)
  app h k := by simp only [runApp]; exact .app h k
  fam k := by simp only [runFam]; exact .fam (Many.eachMap k)
  intro k := by simp only [runIntro]; exact .intro (Many.eachMap k)
  elim h := by simp only [runElim]; exact .elim h
  split h := by simp only [runSplit]; exact .split h
  ofPi h := by
    simp only [runPi] at h
    refine ⟨h.pi.1,fun k => ?_⟩
    rw [runSub,runSub]; exact .inst h.pi.2 (.cons k .nil)
  ofSigma h := by
    simp only [runSigma] at h
    refine ⟨h.sigma.1,fun k => ?_⟩
    rw [runSub,runSub]; exact .inst h.sigma.2 (.cons k .nil)
  ofFam h := by
    simp only [runFam] at h
    exact ⟨h.ofFam.1,Many.mapEach h.ofFam.2⟩
  ofIntro h := by
    simp only [runIntro] at h
    exact ⟨h.ofIntro.1,h.ofIntro.2.1,Many.mapEach h.ofIntro.2.2⟩
  ofUniv h := by simp only [runUniv] at h; exact h.levels
  head {a _ b _} p e f := by
    have k : ∀ {t h}, Canonical.head t = some h → Canonical.head (Yuta.Metatheory.run closing t) = some h := by
      intro t h e; cases t <;> simp_all [Canonical.head,Yuta.Metatheory.run,mapVars]
    exact Even.head p (k e) (k f)

theorem toClosed (t : Expr) : byClosing.eq t (Yuta.Metatheory.run closing t) := by
  show Even _ _
  rw [closed]; exact .refl _

/-! ### Closed data -/

open Yuta.Admission.Many (Shows Value)
theorem Shows.wide {T v t} (h : Shows T v t) : @Shows byMoving T v t := by
  induction h with
  | node a b c d _ ih => exact @Shows.node byMoving _ _ _ _ _ _ _ _ a (.of b) c d ih
theorem Shows.even {T v w t u} (h : Shows T v t) (k : Shows T w u) (p : Even t u) : v = w :=
  @Shows.unique byMoving movingFree _ _ _ _ _ (Shows.wide h) (Shows.wide k) p

section
open Yuta.Admission.Many (erase eraseJoin firstTy firstOrder)
open Yuta.Typing (Sig Types Insts Declared)
variable {s : Sig}

theorem instTyped {g xs} : ∀ {bs seen}, Insts s g seen bs xs → ∀ x ∈ xs, ∃ a, Types s g x a := by
  induction xs with
  | nil => simp
  | cons y xs ih =>
    intro bs seen h x m
    cases h with
    | cons j r => cases m with | head => exact ⟨_,j⟩ | tail _ m => exact ih r x m

/-- How a value is made. Computation does not change it. -/
def former : Expr → Option Nat
  | .univ _ => some 0
  | .pi .. => some 1
  | .sigma .. => some 2
  | .fam .. => some 3
  | .lam .. => some 4
  | .pack .. => some 5
  | .intro .. => some 6
  | _ => none
theorem Star.former {t u n} (p : Star t u) (e : former t = some n) : former u = some n := by
  induction p with
  | refl => exact e
  | cons p _ ih => exact ih (by cases p <;> simp_all [Moves.former])
theorem Join.former {t u n m} (p : Join t u) (e : former t = some n) (f : former u = some m) : n = m := by
  obtain ⟨_,l,r⟩ := p
  exact Option.some.inj ((Star.former l e).symm.trans (Star.former r f))

/-- The value that is seen without the annotations is the value. -/
theorem Shows.back (h : Declared s) (shut : s.holes = []) {v u} (k : Shows s.fams v u) : ∀ {t a}, Types s [] t a → Join u (erase t) → Shows s.fams v t := by
  induction k with
  | @node key j vs u f ps ys found w lp lv _ ih =>
    intro t a ty e
    obtain ⟨n,p,val⟩ := h.canonical shut ty
    have q := (w.symm.trans e).trans (eraseJoin p.join)
    cases val with
    | intro _ _ args _ =>
      simp only [erase] at q
      obtain ⟨rfl,rfl,m⟩ := Many.meetIntro q
      have len := Yuta.Typing.Meet.size m
      simp only [List.length_append,List.length_map] at len
      rename_i xs _ _ _
      refine .node (ps := xs.take ps.length) (ys := xs.drop ps.length) found (by rw [List.take_append_drop]; exact p.join) (by simp; omega) (by simp; omega) fun i v x a b => ?_
      rw [List.getElem?_drop] at b
      obtain ⟨_,ty⟩ := instTyped args x (List.mem_of_getElem? b)
      have lt := (List.getElem?_eq_some_iff.mp a).1
      refine ih i v _ a (List.getElem?_eq_getElem (by omega)) ty (Many.meetAt m (i := ps.length+i) ?_ (by rw [List.getElem?_map,b]; rfl))
      rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]; exact List.getElem?_eq_getElem _
    | _ => simp only [erase] at q; cases Join.former q rfl rfl

/-- A closed term of data shows a value. -/
theorem shown (h : Declared s) (shut : s.holes = []) {t a} (j : Types s [] t a)
    (first : firstTy s.fams (firstOrder s.fams) (fun _ => false) a = true) : ∃ v, Shows s.fams v t := by
  obtain ⟨v,p,_⟩ := Many.interchange (ι := Unit) (V := fun _ => none) ⟨nofun,nofun⟩ h shut
    (θ := fun _ _ => .univ 0) .nil (fun _ _ e => by simp at e) j first fun _ _ _ => runUniv ..
  have p := p ()
  rw [Yuta.Typing.typedFixed j _ (by simp)] at p
  exact ⟨v,Shows.back h shut p j (.refl _)⟩

/-- **Equal by the new rule means the same value.** The annotations may differ too. -/
theorem Even.value (h : Declared s) (shut : s.holes = []) {t u a b} (e : Even (erase t) (erase u)) (j : Types s [] t a) (k : Types s [] u b)
    (first : firstTy s.fams (firstOrder s.fams) (fun _ => false) a = true)
    (first' : firstTy s.fams (firstOrder s.fams) (fun _ => false) b = true) : ∃ v, Shows s.fams v t ∧ Shows s.fams v u := by
  obtain ⟨v,p⟩ := shown h shut j first
  obtain ⟨w,q⟩ := shown h shut k first'
  cases Shows.even p.erased q.erased e
  exact ⟨v,p,q⟩

/-- **No closed program of data tells such terms apart**, functions among them. -/
theorem Even.inside (h : Declared s) (shut : s.holes = []) {t u a b c} (e : Even (erase t) (erase u))
    (j : Types s [] (Yuta.Term.subst [t] c) a) (k : Types s [] (Yuta.Term.subst [u] c) b)
    (first : firstTy s.fams (firstOrder s.fams) (fun _ => false) a = true)
    (first' : firstTy s.fams (firstOrder s.fams) (fun _ => false) b = true) :
    ∃ v, Shows s.fams v (Yuta.Term.subst [t] c) ∧ Shows s.fams v (Yuta.Term.subst [u] c) := by
  refine Even.value h shut ?_ j k first first'
  rw [Many.eraseSub,Many.eraseSub]
  exact Even.inst (.refl _) (.cons e .nil)
end

#print axioms Even.inside
end Yuta.Admission.Moves
