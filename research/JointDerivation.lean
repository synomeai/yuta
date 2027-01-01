import research.EnvironmentAudit
import research.ResourceReduction

open Yuta.Typing (MayShare TypesWith Listed Head Normal)
open Yuta.Typing.Ordered (asSig)

namespace Yuta.Decision.Total
open Yuta.Term Yuta.Metatheory
open YutaUsage (Grant Fits)

-- A split can use a convertible type in the typing derivation and a
-- normalized type for charging. Keep those two contexts distinct internally.
mutual
inductive Joint (d : Env) : Ctx → Ctx → Bool → Expr → Expr → Uses → Prop where
  | var : g[i]? = some b → h[i]?.isSome = true →
      Joint d g h l (.var i) (lift (i+1) b.ty) (delta i)
  | global : (e,i) ∈ d.globals.zipIdx → e.name = key →
      found (d.globals.zipIdx.find? (fun z => z.1.name == key)) z →
      Joint d g h l (.global key) e.binding.ty (delta (h.length+z.2))
  | univ : Joint d g h l (.univ n) (.univ (n+1)) Yuta.Metatheory.zero
  | pi : MayShare (TypesWith Listed (asSig d)) (Shareable d.data) h ⟨b,a⟩ → Joint d g h false a (.univ i) u →
      Joint d (⟨b,a⟩::g) (⟨b,a⟩::h) false e (.univ j) v →
      Joint d g h l (.pi k b a e) (.univ (max i j)) Yuta.Metatheory.zero
  | sigma : MayShare (TypesWith Listed (asSig d)) (Shareable d.data) h ⟨b,a⟩ →
      MayShare (TypesWith Listed (asSig d)) (Shareable d.data) (⟨b,a⟩::h) ⟨c,e⟩ →
      Joint d g h false a (.univ i) u →
      Joint d (⟨b,a⟩::g) (⟨b,a⟩::h) false e (.univ j) v →
      Joint d g h l (.sigma b c a e) (.univ (max i j)) Yuta.Metatheory.zero
  | lam : MayShare (TypesWith Listed (asSig d)) (Shareable d.data) h ⟨b,a⟩ → Joint d g h false a (.univ i) u →
      Joint d (⟨b,a⟩::g) (⟨b,a⟩::h) l e y v → Yuta.Admission.Demand.closure l (Capture (resources d h)) k b v →
      Joint d g h l (.lam k b a e) (.pi k b a y) (tail v)
  | app : Joint d g h l f ty u → Join ty (.pi k b a e) →
      Head (TypesWith Listed (asSig d)) h f (.pi k' c a' e') →
      Joint d g h (l && c.consumes) x (Yuta.Term.subst [] a) v →
      Joint d g h l (.app f x) (Yuta.Term.subst [x] e) (plus u (plus (times c.weight v) Yuta.Metatheory.zero))
  | pack : Joint d g h false s (.univ i) w → Join s (.sigma b c a e) →
      Normal (TypesWith Listed (asSig d)) h s (.sigma r q a' e') →
      Joint d g h (l && r.consumes) x (Yuta.Term.subst [] a) u →
      Joint d g h (l && q.consumes) y (Yuta.Term.subst [x] e) v →
      Joint d g h l (.pack s x y) s (plus (times r.weight u) (plus (times q.weight v) Yuta.Metatheory.zero))
  | split : Joint d g h l x ty u → Join ty (.sigma b c a e) →
      Head (TypesWith Listed (asSig d)) h x (.sigma r q a' e') →
      Joint d (.index ty::g) (.index (.sigma r q a' e')::h) false m (.univ i) w →
      Joint d (⟨c,e⟩::⟨b,a⟩::g) (⟨q,e'⟩::⟨r,a'⟩::h) l t (exposePair ty m) v →
      (l = true → Fits r (v 1) ∧ Fits q (v 0)) →
      Joint d g h l (.split x m t) (Yuta.Term.subst [x] m) (plus u (tail (tail v)))
  | fam : family d key = .ok f →
      JointArgs d g h false [] (f.indices.map Binder.index) xs u →
      Joint d g h l (.fam key xs) (.univ 0) Yuta.Metatheory.zero
  | intro : family d key = .ok f → f.rows[j]? = some row →
      JointArgs d g h l [] (row.fields.map (Field.binding key)) xs u →
      Joint d g h l (.intro key j xs) (.fam key (row.result.map (Yuta.Term.subst xs.reverse))) u
  | elim : family d key = .ok f → p.length = f.rows.length → bs.length = f.rows.length →
      Joint d g h false m (motiveTy key f i) w → Joint d g h l x ty u → Join ty (.fam key ix) →
      JointArms d g h key m l f.rows.zipIdx p bs plans →
      Joint d g h l (.elim key p m bs x) (apps m (ix ++ [x])) (plus u (charge plans))
  | conv : Joint d g h l t a u → Join a b → Joint d g h l t b u
inductive JointArgs (d : Env) : Ctx → Ctx → Bool → List Expr → Ctx → List Expr → Uses → Prop where
  | nil : JointArgs d g h l seen [] [] Yuta.Metatheory.zero
  | cons : Joint d g h (l && b.mode.consumes) x (Yuta.Term.subst seen b.ty) u →
      JointArgs d g h l (x::seen) bs xs v →
      JointArgs d g h l seen (b::bs) (x::xs) (plus (times b.mode.weight u) v)
inductive JointArms (d : Env) :
    Ctx → Ctx → String → Expr → Bool → List (Row × Nat) → Routes → List Expr → BranchPlans → Prop where
  | empty : JointArms d g h key m l [] [] [] []
  | branch : branchScope key row bits m = .ok s →
      Joint d g h l arm (s.expected key j row m) u →
      JointArms d g h key m l rs p bs ps →
      JointArms d g h key m l ((row,j)::rs) (bits::p) (arm::bs) ((s.recursive,⟨.univ 0,u⟩)::ps)
end

variable {d : Env} {g h : Ctx} {t a : Expr} {u : Uses} {l : Bool}

theorem Joint.project (j : Joint d g h l t a u) : TypesWith Listed (asSig d) g t a ∧ Allow d h l t u := by
  induction j using Joint.rec
    (motive_2 := fun g h l seen bs xs u _ => Inst d g seen bs xs ∧
      actual l (bs.map Binder.mode) xs (fun x _ b => Allow d h b x) u)
    (motive_3 := fun g h k m l rs p bs ps _ => Methods d g k m (rs.zip (p.zip bs)) ∧
      arms k m l rs p bs (fun x _ b => Allow d h b x) ps) with
  | var e f => exact ⟨.var e,by rw [Allow]; exact ⟨f,rfl⟩⟩
  | global e n f => exact ⟨.global (Yuta.Typing.Ordered.listedEntry e n),by rw [Allow]; exact ⟨_,f,rfl⟩⟩
  | univ => exact ⟨.univ,by rw [Allow]; rfl⟩
  | pi m _ _ a e => exact ⟨.pi a.1 e.1,by rw [Allow]; exact ⟨m,_,a.2,_,e.2,rfl⟩⟩
  | sigma m n _ _ a e => exact ⟨.sigma a.1 e.1,by rw [Allow]; exact ⟨m,n,_,a.2,_,e.2,rfl⟩⟩
  | lam m _ _ c a e => exact ⟨.lam a.1 e.1,by rw [Allow]; exact ⟨m,_,a.2,_,e.2,c,rfl⟩⟩
  | app _ v p _ f x =>
    exact ⟨.app f.1 v (.cons x.1 .nil),by rw [Allow]; exact ⟨_,p,_,f.2,_,x.2,rfl⟩⟩
  | pack _ v p _ _ s x y =>
    exact ⟨.pack s.1 v (.cons x.1 (.cons y.1 .nil)),by
      rw [Allow]; exact ⟨_,p,_,s.2,_,x.2,_,y.2,rfl⟩⟩
  | split _ v p _ _ c x m t =>
    exact ⟨.split x.1 v m.1 t.1,by rw [Allow]; exact ⟨_,p,_,x.2,_,m.2,_,t.2,c,rfl⟩⟩
  | fam f _ xs =>
    refine ⟨.fam (Yuta.Typing.Ordered.found f) xs.1,?_⟩
    have z := xs.2
    simp only [List.map_map,Function.comp_def,Binder.index] at z
    rw [Allow,f]; exact ⟨_,rfl,_,z,rfl⟩
  | intro f r _ xs =>
    exact ⟨.intro (Yuta.Typing.Ordered.found f) r xs.1,by rw [Allow,f]; exact ⟨_,rfl,_,r,xs.2⟩⟩
  | elim f p b _ _ v _ m x bs =>
    exact ⟨.elimZero (Yuta.Typing.Ordered.found f) p b m.1 x.1 v bs.1,by
      rw [Allow,f]; exact ⟨_,rfl,⟨p,b⟩,_,m.2,_,x.2,_,bs.2,rfl⟩⟩
  | conv _ c j => exact ⟨.conv j.1 c,j.2⟩
  | nil => exact ⟨.nil,rfl⟩
  | cons _ _ x xs => exact ⟨.cons x.1 xs.1,⟨_,x.2,_,xs.2,rfl⟩⟩
  | empty => exact ⟨.empty,rfl⟩
  | branch e _ _ x xs =>
    refine ⟨.branch (Yuta.Typing.Ordered.scopeZero.mp e) .zero x.1 xs.1,?_⟩
    rw [arms,e]; exact ⟨_,rfl,_,x.2,_,xs.2,rfl⟩


private abbrev Decorate (d : Env) (g : Ctx) (t a : Expr) :=
  ∀ {h l u}, Allow d h l t u → Joint d g h l t a u

private inductive Spine (d : Env) (g : Ctx) : List Expr → Ctx → List Expr → Prop where
  | nil : Spine d g seen [] []
  | cons : Decorate d g x (Yuta.Term.subst seen b.ty) → Spine d g (x::seen) bs xs →
      Spine d g seen (b::bs) (x::xs)

private theorem assemble {seen bs xs} (s : Spine d g seen bs xs)
    (p : actual l (bs.map Binder.mode) xs (fun x _ b => Allow d h b x) u) :
    JointArgs d g h l seen bs xs u := by
  induction s generalizing u with
  | nil => change Yuta.Metatheory.zero = u at p; subst u; exact .nil
  | cons hd _ ih =>
    obtain ⟨_,x,_,xs,e⟩ := p
    unfold yields at e; subst u; exact .cons (hd x) (ih xs)

theorem fuse (j : TypesWith Listed (asSig d) g t a) (p : Allow d h l t u) : Joint d g h l t a u := by
  revert h l u
  induction j using Yuta.Typing.Types.induct
    (motive_2 := fun g seen bs xs _ => Spine d g seen bs xs)
    (motive_3 := fun g n Ps key ps m cs _ => (n,Ps,ps) = (0,[],[]) → ∀ {h l rs p bs ps}, cs = rs.zip (p.zip bs) →
      p.length = rs.length → bs.length = rs.length →
      arms key m l rs p bs (fun x _ b => Allow d h b x) ps →
      JointArms d g h key m l rs p bs ps) with
  | nil => exact .nil
  | cons _ _ x xs => exact .cons x xs
  | empty =>
    rename_i h l rs p bs ps eq e f r
    cases rs with
    | nil =>
      simp at e f; subst p bs
      change [] = ps at r; subst ps; exact .empty
    | cons => cases p <;> cases bs <;> simp_all
  | branch raw _ _ _ hd ih =>
    rename_i zeroParams h l rs p bs ps eq e f r
    cases zeroParams
    have sc := Yuta.Typing.Ordered.scopeZero.mpr raw
    cases rs <;> cases p <;> cases bs <;> simp at eq
    obtain ⟨⟨rfl,rfl,rfl⟩,rfl⟩ := eq
    rw [arms,sc] at r
    obtain ⟨_,z,_,x,_,xs,y⟩ := r
    change some _ = some _ at z
    cases z
    unfold yields at y; subst ps
    exact .branch sc (hd x) (ih rfl rfl (Nat.succ.inj e) (Nat.succ.inj f) xs)
  | conv _ c ih => exact fun {_ _ _} p => .conv (ih p) c
  | var w =>
    intro h u l p; rw [Allow] at p
    obtain ⟨s,e⟩ := p; unfold yields at e; subst u; exact .var w s
  | global raw =>
    obtain ⟨_,_,w,n,rfl⟩ := Yuta.Typing.Ordered.sourceEntry raw
    intro h u l p; rw [Allow] at p
    obtain ⟨_,s,e⟩ := p; unfold yields at e; subst u; exact .global w n s
  | univ =>
    intro h u l p; rw [Allow] at p; unfold yields at p; subst u; exact .univ
  | pi _ _ a b =>
    intro h u l p; rw [Allow] at p
    obtain ⟨m,_,x,_,y,e⟩ := p; unfold yields at e; subst u; exact .pi m (a x) (b y)
  | sigma _ _ a b =>
    intro h u l p; rw [Allow] at p
    obtain ⟨m,n,_,x,_,y,e⟩ := p; unfold yields at e; subst u; exact .sigma m n (a x) (b y)
  | lam _ _ a b =>
    intro h u l p; rw [Allow] at p
    obtain ⟨m,_,x,_,y,c,e⟩ := p; unfold yields at e; subst u; exact .lam m (a x) (b y) c
  | app _ v _ f xs =>
    intro h u l p; rw [Allow] at p
    obtain ⟨_,_,_,_,r,_,w,_,z,e⟩ := viaPi_inv p
    unfold yields at e; subst u
    cases xs with | cons hd _ => exact .app (f w) v r (hd z)
  | pack _ v _ s xs =>
    intro h u l p; rw [Allow] at p
    obtain ⟨_,_,_,_,r,_,w,_,x,_,y,e⟩ := viaPair_inv p
    unfold yields at e; subst u
    cases xs with
    | cons a rest => cases rest with | cons b _ => exact .pack (s w) v r (a x) (b y)
  | split _ v _ _ x m b =>
    intro h u l p; rw [Allow] at p
    obtain ⟨_,_,_,_,r,_,w,_,y,_,z,c,e⟩ := viaPair_inv p
    unfold yields at e; subst u; exact .split (x w) v r (m y) (b z) c
  | fam raw _ xs =>
    obtain ⟨_,f,rfl⟩ := Yuta.Typing.Ordered.sourceFamily raw
    intro h u l p; rw [Allow,f] at p
    obtain ⟨_,r,_,w,e⟩ := p; cases (show some _ = some _ from r)
    unfold yields at e; subst u
    exact .fam f (assemble xs (by simpa only [List.map_map,Function.comp_def,Binder.index] using w))
  | intro raw r _ xs =>
    obtain ⟨_,f,rfl⟩ := Yuta.Typing.Ordered.sourceFamily raw
    simp only [Yuta.Typing.Ordered.decl] at r
    intro h u l p; rw [Allow,f] at p
    obtain ⟨_,z,_,y,w⟩ := p; cases (show some _ = some _ from z)
    unfold found at y; rw [r] at y; cases y
    exact .intro f r (assemble xs w)
  | elim raw r b _ v _ _ _ _ x m bs =>
    obtain ⟨_,f,rfl⟩ := Yuta.Typing.Ordered.sourceFamily raw
    rw [Yuta.Typing.Ordered.motiveZero] at m
    intro h u l p; rw [Allow,f] at p
    obtain ⟨_,z,_,_,w,_,y,_,q,e⟩ := p; cases (show some _ = some _ from z)
    unfold yields at e; subst u
    exact .elim f r b (m w) (x y) v (bs rfl rfl (by simpa [Yuta.Typing.Ordered.decl] using r) (by simpa [Yuta.Typing.Ordered.decl] using b) q)


theorem Joint.iff : Joint d g h l t a u ↔ TypesWith Listed (asSig d) g t a ∧ Allow d h l t u :=
  ⟨Joint.project,fun ⟨j,p⟩ => fuse j p⟩

theorem factor_joint :
    Factor d g a t u ↔ Formed d g ∧ TypeOf d g a ∧ FrameOK d g ∧
      (∃ v, Allow d g false a v) ∧ Joint d g g true t a u := by
  simp only [Factor, Joint.iff, and_assoc, and_left_comm, and_comm]

theorem accepts_joint (d : Env) (q : Request) (t : Expr) :
    accepts d q t = true ↔ Built d ∧ Formed d q.ctx ∧ TypeOf d q.ctx q.expected ∧
      FrameOK d q.ctx ∧ (∃ x, Allow d q.ctx false q.expected x) ∧
      ∃ u, Joint d q.ctx q.ctx true t q.expected u ∧ InBudget (resources d q.ctx) u := by
  simp only [accepts_iff, RequestOK, factor_joint, and_assoc, exists_and_left]

/-! `Allow` relates a term to at most one demand, in any context. -/

namespace One
theorem actual {live ms xs} {go : ChildRules xs} (h : ∀ x m b, One (go x m b)) :
    One (actual live ms xs go) := by
  induction ms generalizing xs with
  | nil => cases xs <;> first | exact yields | exact reject
  | cons b ms ih =>
    cases xs with
    | nil => exact reject
    | cons x xs => exact thenR (h _ _ _) fun _ => thenR (ih fun _ _ _ => h _ _ _) fun _ => yields

theorem arms {k m live rs p xs} {go : ChildRules xs} (h : ∀ x m b, One (go x m b)) :
    One (arms k m live rs p xs go) := by
  induction rs generalizing p xs with
  | nil => cases p <;> cases xs <;> first | exact yields | exact reject
  | cons r rs ih =>
    cases p <;> cases xs <;> first
      | exact reject
      | exact thenR found fun _ => thenR (h _ _ _) fun _ => thenR (ih fun _ _ _ => h _ _ _) fun _ => yields

theorem allow (ok : UniqueNames d.globals) (g : Ctx) (live : Bool) (t : Expr) : One (Allow d g live t) := by
  cases t <;> rw [Allow]
  case univ => exact yields
  case var => exact require yields
  case global => exact thenR found fun _ => yields
  case pi => exact require (thenR (allow ok _ _ _) fun _ => thenR (allow ok _ _ _) fun _ => yields)
  case sigma => exact require (require (thenR (allow ok _ _ _) fun _ => thenR (allow ok _ _ _) fun _ => yields))
  case lam => exact require (thenR (allow ok _ _ _) fun _ => thenR (allow ok _ _ _) fun _ => require yields)
  case app =>
    refine thenR (Head.one (uniqueByNames ok)) fun x => ?_
    cases x <;> first
      | exact reject
      | exact thenR (allow ok _ _ _) fun _ => thenR (allow ok _ _ _) fun _ => yields
  case pack =>
    refine thenR Normal.one fun x => ?_
    cases x <;> first
      | exact reject
      | exact thenR (allow ok _ _ _) fun _ => thenR (allow ok _ _ _) fun _ =>
          thenR (allow ok _ _ _) fun _ => yields
  case split =>
    refine thenR (Head.one (uniqueByNames ok)) fun x => ?_
    cases x <;> first
      | exact reject
      | exact thenR (allow ok _ _ _) fun _ => thenR (allow ok _ _ _) fun _ =>
          thenR (allow ok _ _ _) fun _ => require yields
  case fam => exact thenR found fun _ => thenR (actual fun x _ b => allow ok g b x) fun _ => yields
  case intro => exact thenR found fun _ => thenR found fun _ => actual fun x _ b => allow ok g b x
  case elim => exact thenR found fun _ => require (thenR (allow ok _ _ _) fun _ => thenR (allow ok _ _ _) fun _ =>
      thenR (arms fun x _ b => allow ok g b x) fun _ => yields)
termination_by sizeOf t
decreasing_by
  all_goals first | decreasing_tactic | (have := List.sizeOf_lt_of_mem (by assumption); simp_wf; omega)
end One

theorem uniqueOutputs (v : Built d) {b w} (x : Joint d g g true t a u) (y : Joint d g g true t b w) :
    Join a b ∧ u = w := by
  exact ⟨uniqueByNames v.foundation.names x.project.1 y.project.1,
    One.allow v.foundation.names g true t x.project.2 y.project.2⟩

def Account (d : Env) (g : Ctx) (t a : Expr) (u : Uses) :=
  TypesWith Listed (asSig d) g t a ∧ Spends d g t u ∧ InBudget (resources d g) u

theorem initial (j : Joint d g g true t a u) (b : InBudget (resources d g) u) :
    Account d g t a u := ⟨j.project.1,spends j.project.2,b⟩

theorem preserve (v : Built d) (j : Account d g t a u) {r} (p : Star t r) :
    ∃ w, Account d g r a w ∧ Within w u := by
  obtain ⟨w,s,b⟩ := Usage.multiFrom v.foundation.scopeOK
    (Yuta.Typing.Ordered.agreeOfUnique v.foundation.names)
    j.1 p j.2.1 (Usage.upperBudget j.2.2)
  exact ⟨w,⟨multiType v.foundation.scopeOK j.1 p,s,b.budget j.2.2⟩,b⟩

theorem acceptedReduction {q : Request} {r} (ok : accepts d q t = true) (p : Star t r) :
    ∃ u w, Joint d q.ctx q.ctx true t q.expected u ∧ InBudget (resources d q.ctx) u ∧
      Account d q.ctx r q.expected w ∧ Within w u := by
  obtain ⟨v,_,_,_,_,u,z,b⟩ := (accepts_joint ..).mp ok
  obtain ⟨w,c,k⟩ := preserve v (initial z b) p
  exact ⟨u,w,z,b,c,k⟩

theorem transportAccount (v : Built d) {s F} (j : Account d g t a u)
    (xs : Assignment d s g h F) (safe : Safe d g h F) :
    Account d h (run s t) (run s a) (F u) :=
  ⟨substitution (signature v.foundation.scopeOK) j.1 xs.1,
   spendSub (signature v.foundation.scopeOK) j.2.1 xs,safe _ j.2.2⟩

theorem composeAccount (v : Built d) {s r F G k} (j : Joint d g g true t a u)
    (b : InBudget (resources d g) u)
    (xs : Assignment d s g h F) (safe : Safe d g h F)
    (ys : Assignment d r h k G) (next : Safe d h k G) :
    Account d k (run r (run s t)) (run r (run s a)) (G (F u)) :=
  transportAccount v (transportAccount v (initial j b) xs safe) ys next

#print axioms accepts_joint
#print axioms Joint.iff
#print axioms uniqueOutputs
#print axioms acceptedReduction
#print axioms composeAccount
end Yuta.Decision.Total
