import Yuta.Kernel_ResourceOrigin_Judgment
import Yuta.Kernel_Closure_Agreement
import Yuta.Kernel_PlacementPreservation

open Yuta.Term Yuta.Metatheory Yuta.Admission Yuta.Typing
open YutaUsage (Grant Fits)

namespace Yuta.Origin.Rules
variable {A : Type} {r : Rules A} {encode : Uses → Nat → A}
variable {d : Fams} {s : Scope} {l : Bool} {t : Expr} {u : Uses} {v : Nat → A}

/-- Row operations commute with encoding. Local permissions must be exact,
but a route may impose stronger copy conditions than the kernel does. -/
structure Projection (r : Rules A) (encode : Uses → Nat → A) : Prop where
  unit : ∀ i, encode (delta i) = r.unit i
  plus : ∀ u v, encode (Metatheory.plus u v) = r.add (encode u) (encode v)
  times : ∀ b u, encode (Metatheory.times b.weight u) = r.through b (encode u)
  tail : ∀ u, encode (Metatheory.tail u) = outer (encode u)
  spend : ∀ ps, encode (spent ps) = r.spend (ps.map fun q => (q.1,encode q.2))
  live : ∀ b : Grant, b.consumes = r.active b
  pay : ∀ b u i, Fits b (u i) ↔ r.permit b (encode u i)
  ask : ∀ {δ g b}, r.ask δ g b → Asks δ g b
  copy : ∀ {δ g x}, r.copy δ g x → Copyable δ (marks g) x

theorem Projection.zero (e : Projection r encode) : encode Metatheory.zero = r.zero := by
  have empty : spent [] = Metatheory.zero := by
    funext i
    apply YutaUsage.Grade.ext
    intro c
    match c with | 0 | 1 => rfl
  rw [← empty]
  exact e.spend []

open YutaUsage in
theorem Projection.reuse (e : Projection r encode) (g u) :
    Reusable g u ↔ r.reusable g (encode u) := by
  refine forall_congr' fun i => forall_congr' fun b => forall_congr' fun _ => ?_
  rw [← e.unit, ← e.times, ← e.plus, ← e.pay]
  simp only [Metatheory.plus, Metatheory.times, delta, beq_self_eq_true, ↓reduceIte,
    Rig.mc _ (1 : D), Rig.om, id_eq]
  constructor
  · intro h
    rw [h]
    exact fun c => ⟨bounds _ _, Nat.le_refl _⟩
  · intro h
    exact Grade.ext fun c => rank_injective (Nat.le_antisymm (h c).2 (Q.le_add _ _))

theorem Projection.give (e : Projection r encode) {δ g b x} :
    r.give δ g b x → Gives δ g b x := fun h m => e.copy (h m)

theorem Projection.fill (e : Projection r encode) {δ g ns xs} :
    r.fill δ g ns xs → Filled δ g ns xs := fun h i hi x hx => e.copy (h i hi x hx)

/-- Only copy premises can require extra evidence. With P = False no
typing is required. With P = True typing is propagated to every child. -/
structure Guards (r : Rules A) (δ : Sig) (P : Prop) : Prop where
  tidy : P → Tidy δ
  ask : ∀ {g b}, (P → Formed δ g) → (P → TypeOf δ g b.ty) → Asks δ g b → r.ask δ g b
  copy : ∀ {g x}, (P → Formed δ g) → (P → Has δ g x) → Copyable δ (marks g) x → r.copy δ g x

theorem Guards.give {δ P} (c : Guards r δ P) {g b x} (w : P → Formed δ g) (j : P → Has δ g x) :
    Gives δ g b x → r.give δ g b x := fun h m => c.copy w j (h m)

theorem Guards.fill {δ P} (c : Guards r δ P) {g ns xs} (w : P → Formed δ g)
    (j : P → ∀ x ∈ xs, Has δ g x) : Filled δ g ns xs → r.fill δ g ns xs :=
  fun h i hi x hx => c.copy w (fun p => j p x (List.mem_of_getElem? hx)) (h i hi x hx)

/-- Reflection needs no typing. Only preservation can demand extra copy evidence. -/
private structure Transfer (r : Rules A) (d : Fams) (s : Scope) {X Y : Type}
    (f : X → Y) (exactBill : X → Prop) (route : Y → Prop) (typed : Prop) : Prop where
  lift : ∀ {v}, route v → ∃ u, exactBill u ∧ f u = v
  lower : ∀ {P : Prop}, Guards r d.sig P → ∀ {u}, exactBill u →
    (P → Formed d.sig s.ctx) → (P → typed) → route (f u)

/-- The same syntax induction supplies both directions, even for the domain
and body inside a visible redex. Argument and branch lists share the list motive. -/
private theorem Projection.transfer (e : Projection r encode) (d : Fams) (t : Expr) :
    ∀ {s l}, Transfer r d s encode (Admit d s l t) (Route r d s l t) (Has d.sig s.ctx (s.at_ t)) := by
  induction t using Expr.brecOn
    (motive_2 := fun xs =>
      (∀ {s l ms}, Transfer r d s encode (Hands d s l ms xs) (Args r d s l ms xs)
        (∀ x ∈ xs, Has d.sig s.ctx (s.at_ x))) ∧
      (∀ {s l n k} {cs : Cases}, cs.map (fun z => z.2.2) = xs →
        Transfer r d s (fun (ps : List (List Grant × Uses)) => ps.map fun q => (q.1,encode q.2))
          (Branches d s l n k cs) (Arms r d s l n k cs)
          (∀ z ∈ cs, Has d.sig s.ctx (s.at_ z.2.2)))) with
  | F_1 _ ih =>
    intro s l
    constructor
    · intro v p
      cases p with
      | var h => exact ⟨_,.useVar h,e.unit _⟩
      | univ => exact ⟨_,.useUniv,e.zero⟩
      | pi h x₀ y₀ =>
        obtain ⟨_,x,_⟩ := ih.1.1.lift x₀
        obtain ⟨_,y,_⟩ := ih.2.1.lift y₀
        exact ⟨_,.usePi (e.ask h) x y,e.zero⟩
      | sigma h k x₀ y₀ =>
        obtain ⟨_,x,_⟩ := ih.1.1.lift x₀
        obtain ⟨_,y,_⟩ := ih.2.1.lift y₀
        exact ⟨_,.useSigma (e.ask h) (e.ask k) x y,e.zero⟩
      | lam h x₀ y₀ hpay =>
        obtain ⟨_,x,_⟩ := ih.1.1.lift x₀
        obtain ⟨_,y,rfl⟩ := ih.2.1.lift y₀
        exact ⟨_,.useLam (e.ask h) x y (by simpa only [Accounting.closure,Demand.closure,e.pay,e.reuse,e.tail] using hpay),e.tail _⟩
      | redex a b c g x₀ y₀ z₀ r =>
        obtain ⟨⟨_,⟨dom,_⟩,body,_⟩,val,_⟩ := ih
        obtain ⟨_,x,_⟩ := dom.lift x₀
        obtain ⟨_,y,rfl⟩ := val.lift y₀
        obtain ⟨_,z,rfl⟩ := body.lift z₀
        refine ⟨_,.redex (e.ask a) b c (e.give g) x (by simpa only [Demand.input,e.live] using y) z
          (by simpa only [Demand.substitution,e.pay] using r),?_⟩
        rw [e.plus,e.times,e.tail]
      | app a b x₀ y₀ r =>
        obtain ⟨_,x,rfl⟩ := ih.1.1.lift x₀
        obtain ⟨_,y,rfl⟩ := ih.2.1.lift y₀
        refine ⟨_,.useApp a b x (by simpa only [Demand.input,e.live] using y) (e.give r),?_⟩
        rw [e.plus,e.times]
      | pack a x₀ y₀ z₀ b c =>
        obtain ⟨⟨ann,_⟩,⟨left,_⟩,right,_⟩ := ih
        obtain ⟨_,x,_⟩ := ann.lift x₀
        obtain ⟨_,y,rfl⟩ := left.lift y₀
        obtain ⟨_,z,rfl⟩ := right.lift z₀
        refine ⟨_,.usePack a x (by simpa only [Demand.input,e.live] using y)
          (by simpa only [Demand.input,e.live] using z) (e.give b) (e.give c),?_⟩
        rw [e.plus,e.times,e.times]
      | split a b x₀ y₀ z₀ r =>
        obtain ⟨⟨pair,_⟩,⟨mot,_⟩,fields,_⟩ := ih
        obtain ⟨_,x,rfl⟩ := pair.lift x₀
        obtain ⟨_,y,_⟩ := mot.lift y₀
        obtain ⟨_,z,rfl⟩ := fields.lift z₀
        refine ⟨_,.split a b x y z (by simpa only [Demand.fields,e.pay] using r),?_⟩
        rw [e.plus,e.tail,e.tail]
      | fam a x₀ b =>
        obtain ⟨_,x,_⟩ := ih.1.1.lift x₀
        exact ⟨_,.useFam a x (e.fill b),e.zero⟩
      | intro a b x₀ c =>
        obtain ⟨_,x,rfl⟩ := ih.1.1.lift x₀
        exact ⟨_,.useIntro a b x (e.fill c),rfl⟩
      | elim f lp lb x₀ y₀ z₀ =>
        obtain ⟨⟨mot,_⟩,⟨arms,_⟩,subject,_⟩ := ih
        obtain ⟨_,x,_⟩ := mot.lift x₀
        obtain ⟨_,y,rfl⟩ := subject.lift y₀
        obtain ⟨_,z,rfl⟩ := (arms.2 (caseBodies lp lb)).lift z₀
        refine ⟨_,.useElim f lp lb x y z,?_⟩
        rw [e.plus,e.spend]
    · intro P c u p w j
      cases p with
      | useVar h => rw [e.unit]; exact .var h
      | useUniv => rw [e.zero]; exact .univ
      | usePi q x y =>
        rw [atPi] at j
        rw [e.zero]
        exact .pi (c.ask w (fun p => (j p).pi.1) q) (ih.1.1.lower c x w fun p => ⟨_,(j p).pi.1.choose_spec⟩)
          (ih.2.1.lower c y (fun p => .cons (w p) (j p).pi.1.choose_spec) fun p => ⟨_,(j p).pi.2.choose_spec⟩)
      | useSigma q k x y =>
        rw [atSigma] at j
        rw [e.zero]
        exact .sigma (c.ask w (fun p => (j p).sigma.1) q)
          (c.ask (fun p => .cons (w p) (j p).sigma.1.choose_spec) (fun p => (j p).sigma.2) k)
          (ih.1.1.lower c x w fun p => ⟨_,(j p).sigma.1.choose_spec⟩)
          (ih.2.1.lower c y (fun p => .cons (w p) (j p).sigma.1.choose_spec) fun p => ⟨_,(j p).sigma.2.choose_spec⟩)
      | useLam q x y h =>
        rw [atLam] at j
        rw [e.tail]
        exact .lam (c.ask w (fun p => (j p).lam.1) q) (ih.1.1.lower c x w fun p => ⟨_,(j p).lam.1.choose_spec⟩)
          (ih.2.1.lower c y (fun p => .cons (w p) (j p).lam.1.choose_spec) fun p => (j p).lam.2)
          (by simpa only [Accounting.closure,Demand.closure,e.pay,e.reuse,e.tail] using h)
      | useRedex q ty arg g a x y h =>
        obtain ⟨⟨_,⟨dom,_⟩,body,_⟩,val,_⟩ := ih
        rw [atRedex] at j
        rw [e.plus,e.times,e.tail]
        simp only [Demand.input,e.live] at x
        exact .redex (c.ask w (fun _ => ⟨_,ty⟩) q) ⟨_,ty⟩ arg (c.give w (fun _ => ⟨_,arg⟩) g)
          (dom.lower c a w fun _ => ⟨_,ty⟩) (val.lower c x w fun _ => ⟨_,arg⟩) (body.lower c y w j)
          (by simpa only [Demand.substitution,e.pay] using h)
      | useApp no f x y q =>
        rw [atApp no] at j
        rw [e.plus,e.times]
        simp only [Demand.input,e.live] at y
        refine .app no f (ih.1.1.lower c x w fun _ => ⟨_,f⟩) (ih.2.1.lower c y w ?_) (c.give w ?_ q)
        all_goals intro p; obtain ⟨_,_,_,_,_,z⟩ := (j p).app; exact ⟨_,z⟩
      | usePack v a b z q k =>
        obtain ⟨⟨ann,_⟩,⟨left,_⟩,right,_⟩ := ih
        rw [atPack] at j
        rw [e.plus,e.times,e.times]
        simp only [Demand.input,e.live] at b z
        have args := fun p => (j p).pack
        apply Route.pack v (ann.lower c a w fun p => ⟨_,(args p).1.choose_spec⟩) (left.lower c b w ?_)
          (right.lower c z w ?_)
          (c.give w ?_ q) (c.give w ?_ k)
        all_goals intro p; obtain ⟨_,_,_,_,_,_,l,h⟩ := args p; first | exact ⟨_,l⟩ | exact ⟨_,h⟩
      | @useSplit _ _ b k a body _ _ _ _ _ _ _ _ f ty x y z h =>
        obtain ⟨⟨pair,_⟩,⟨mot,_⟩,fields,_⟩ := ih
        rw [atSplit (.index (.sigma b k a body)) ⟨b,a⟩ ⟨k,body⟩] at j
        rw [e.plus,e.tail,e.tail]
        obtain ⟨l,h'⟩ := Has.sigma ⟨_,ty⟩
        have sub := fun p => Has.split (c.tidy p) f (j p)
        exact .split f ⟨_,ty⟩ (pair.lower c x w fun _ => ⟨_,f⟩)
          (mot.lower c y (fun p => .cons (w p) ty) fun p => ⟨_,(sub p).1.choose_spec⟩)
          (fields.lower c z (fun p => .cons (.cons (w p) l.choose_spec) h'.choose_spec) fun p => ⟨_,(sub p).2⟩)
          (by simpa only [Demand.fields,e.pay] using h)
      | useFam f x q =>
        rw [atFam] at j
        rw [e.zero]
        exact .fam f (ih.1.1.lower c x w fun p => allMap (j p).indices) (c.fill w (fun p => (j p).indices) q)
      | useIntro f h x q =>
        rw [atIntro] at j
        exact .intro f h (ih.1.1.lower c x w fun p => allMap (j p).fields) (c.fill w (fun p => (j p).fields) q)
      | useElim f lp lb x y z =>
        obtain ⟨⟨mot,_⟩,⟨arms,_⟩,subject,_⟩ := ih
        rw [atElim] at j
        rw [e.plus,e.spend]
        refine .elim f lp lb (mot.lower c x w ?_) (subject.lower c y w ?_) ((arms.2 (caseBodies lp lb)).lower c z w ?_)
        all_goals
          intro p
          obtain ⟨_,_,_,⟨_,lp',lb',_,_,⟨_,n⟩,i⟩,a,_⟩ := Yuta.Typing.Types.elimination (j p).choose_spec
          first | exact ⟨_,n⟩ | exact ⟨_,a⟩ | exact casesMem (allMap (armsAll lp' lb' i))
  | F_2 xs ih =>
    constructor
    · intro s l ms
      constructor
      · intro v p
        cases p with
        | nil => exact ⟨_,.useNil,e.zero⟩
        | cons x₀ h y₀ =>
          obtain ⟨_,x,rfl⟩ := ih.1.1.lift x₀
          obtain ⟨_,y,rfl⟩ := ih.2.1.1.lift y₀
          refine ⟨_,.useCons (by simpa only [Demand.input,e.live] using x) (e.give h) y,?_⟩
          rw [e.plus,e.times]
      · intro P c u p w j
        cases p with
        | useNil => rw [e.zero]; exact .nil
        | useCons x q y =>
          simp only [Demand.input,e.live] at x
          rw [e.plus,e.times]
          have firstArg := fun p => j p _ (List.mem_cons_self ..)
          exact .cons (ih.1.1.lower c x w firstArg) (c.give w firstArg q)
            (ih.2.1.1.lower c y w fun p t h => j p t (List.mem_cons_of_mem _ h))
    · intro s l n k cs eq
      subst xs
      constructor
      · intro v p
        cases p with
        | empty => exact ⟨_,.useEmpty,rfl⟩
        | branch h x₀ y₀ =>
          obtain ⟨_,x,rfl⟩ := ih.1.1.lift x₀
          obtain ⟨_,y,rfl⟩ := (ih.2.1.2 rfl).lift y₀
          exact ⟨_,.useBranch h x y,rfl⟩
      · intro P c u p w j
        cases p with
        | useEmpty => exact .empty
        | useBranch h x y =>
          exact .branch h (ih.1.1.lower c x w fun p => j p _ (List.mem_cons_self ..))
            ((ih.2.1.2 rfl).lower c y w fun p t h => j p t (List.mem_cons_of_mem _ h))

/-- No inverse on rows is assumed. Reconstruct witnesses from the route. -/
theorem Projection.liftRoute (e : Projection r encode) (p : Route r d s l t v) :
    ∃ u, Admit d s l t u ∧ encode u = v :=
  (e.transfer d t).lift p

theorem Projection.lower (e : Projection r encode) {P : Prop} (c : Guards r d.sig P)
    (a : Admit d s l t u) :
    (P → Formed d.sig s.ctx) → (P → Has d.sig s.ctx (s.at_ t)) → Route r d s l t (encode u) :=
  (e.transfer d t).lower c a

/-- The route relation is the image of the kernel judgment on the guarded domain. -/
theorem Projection.usage (e : Projection r encode) {P : Prop} (c : Guards r d.sig P)
    (w : P → Formed d.sig s.ctx) (j : P → Has d.sig s.ctx (s.at_ t)) :
    Route r d s l t v ↔ ∃ u, Admit d s l t u ∧ encode u = v :=
  ⟨e.liftRoute,by rintro ⟨u,h,rfl⟩; exact e.lower c h w j⟩

/-- A test on a route's bill can be pulled back along the encoding. -/
theorem Projection.observe (e : Projection r encode) {P : Prop} (c : Guards r d.sig P)
    (w : P → Formed d.sig s.ctx) (j : P → Has d.sig s.ctx (s.at_ t)) (test : (Nat → A) → Prop) :
    (∃ v, Route r d s l t v ∧ test v) ↔ ∃ u, Admit d s l t u ∧ test (encode u) := by
  simp only [e.usage c w j, ← exists_and_right, and_assoc]
  rw [exists_comm]
  simp

/-- If the second encoding factors through the first, its routes are
exactly the images of the first routes. Neither encoding needs an inverse. -/
theorem Projection.image {B : Type} {r' : Rules B} {encode' : Uses → Nat → B}
    (e : Projection r encode) (e' : Projection r' encode')
    (f : (Nat → A) → Nat → B) (factor : ∀ u, f (encode u) = encode' u)
    {P Q : Prop} (c : Guards r d.sig P) (c' : Guards r' d.sig Q)
    (w : P ∨ Q → Formed d.sig s.ctx) (j : P ∨ Q → Has d.sig s.ctx (s.at_ t)) {v'} :
    Route r' d s l t v' ↔ ∃ v, Route r d s l t v ∧ f v = v' := by
  rw [e.observe c (w ∘ Or.inl) (j ∘ Or.inl), e'.usage c' (w ∘ Or.inr) (j ∘ Or.inr)]
  simp only [factor]

/-- Pointwise permission agreement also determines the frame budget. -/
theorem Projection.validAt (e : Projection r encode) {P : Prop} (c : Guards r d.sig P)
    (w : P → Formed d.sig s.ctx) {a} :
    ValidAt r d s t a v ↔ ∃ u, TermOK d s t a u ∧ encode u = v := by
  simp only [ValidAt, TermOK, Judgment, and_assoc, exists_and_left]
  refine and_congr_right fun ty => ?_
  simpa only [← and_assoc, exists_eq_right, ← e.pay,Budget] using
    e.observe (l := true) (t := t) c w (fun _ => ⟨_,ty⟩) (fun z => (∀ i b, s.frame[i]? = some b → r.permit b.mode (z i)) ∧ z = v)

theorem Projection.entry (e : Projection r encode) {P : Prop} (c : Guards r d.sig P)
    (w : P → Formed d.sig s.ctx)
    {i} :
    Entry r d s i ↔ ItemOK d s i := by
  unfold Entry
  rw [← e.live]
  have body {x} (ty : Types d.sig s.ctx (s.at_ x) (s.at_ i.ty)) :=
    e.observe (l := i.mode.consumes) c w (t := x) (fun _ => ⟨_,ty⟩)
      (fun v => i.mode.consumes = true → r.reusable s.frame v)
  simp only [← e.reuse] at body
  constructor
  · rintro ⟨h,⟨_,p⟩,b⟩
    obtain ⟨_,z,_⟩ := e.liftRoute p
    refine ⟨h,⟨_,z⟩,fun x eq => ?_⟩
    obtain ⟨ty,g,q⟩ := b x eq
    exact ⟨ty,e.give g,(body ty).mp q⟩
  · intro h
    obtain ⟨_,z⟩ := h.shown
    refine ⟨h.type,⟨_,e.lower c z w (fun _ => ⟨_,h.type.choose_spec⟩)⟩,fun x eq => ?_⟩
    obtain ⟨ty,g,q⟩ := h.body x eq
    exact ⟨ty,c.give w (fun _ => ⟨_,ty⟩) g,(body ty).mpr q⟩

end Yuta.Origin.Rules
