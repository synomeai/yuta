import Candidate.Sigma
import research.ConversionGate

/-! R4a–b. Independent Π and Σ judgment. Share binding, demands, capability facts
    and the head relation with the candidate, never its typing derivations. -/
namespace Yuta.Pilot.R4
open Expr Gate

theorem chain (p : Spine a b) (q : Spine b c) : Spine a c := by
  induction p with
  | refl => exact q
  | step h _ ih => exact .step h (ih q)

theorem commonTail (p : Spine a b) (q : Spine a c) : Spine b c ∨ Spine c b := by
  induction p generalizing c with
  | refl => exact .inl q
  | step h rest ih =>
    cases q with
    | refl => exact .inr (.step h rest)
    | step s t =>
      cases h.unique s
      exact ih t

theorem trans (p : Meet a b) (q : Meet b c) : Meet a c := by
  obtain ⟨_,l,r⟩ := p
  obtain ⟨_,u,v⟩ := q
  rcases commonTail r u with h | h
  · exact ⟨_,chain l h,v⟩
  · exact ⟨_,l,chain v h⟩

theorem sym (p : Meet a b) : Meet b a := by
  obtain ⟨_,l,r⟩ := p
  exact ⟨_,r,l⟩

theorem renameMeet (p : Meet a b) (ρ : Ren) : Meet (rename ρ a) (rename ρ b) := by
  have go {x y} (q : Spine x y) : Spine (rename ρ x) (rename ρ y) := by
    induction q with
    | refl => exact .refl
    | step h _ ih => exact .step (h.ren ρ) ih
  obtain ⟨_,l,r⟩ := p
  exact ⟨_,go l,go r⟩

inductive Deriv : Ctx → Expr → Expr → Bag → Prop where
  | sort : Deriv g (.sort u) (.sort (next u)) []
  | nat : Deriv g (.const "Nat") (.sort (.type 0)) []
  | var : Slot g i b a → Deriv g (.var i) a (charge b i)
  | pi : Deriv g a (.sort u) [] → Allowed g b a u →
      Deriv ((b,a)::g) t (.sort v) [] →
      Deriv g (.pi k b a t) (.sort (product u v)) []
  | lam : Deriv g a (.sort u) [] → Allowed g b a u →
      Deriv ((b,a)::g) t (.sort v) [] →
      Deriv ((b,a)::g) e t (inside b d) → safe k d →
      Deriv g (.lam b a e) (.pi k b a t) d
  | app : Deriv g f (.pi k b a t) d → Deriv g x a r → safe b.usage r → Supply g b x →
      Deriv g (.app f x) (instantiate t x) (d ++ r)
  | sigma : Deriv g a (.sort u) [] → Allowed g b a u →
      Deriv ((b,a)::g) t (.sort v) [] → Allowed ((b,a)::g) s t v →
      Deriv g (.sigma b s a t) (.sort (sumSort u v)) []
  | pair : Deriv g (.sigma b s a t) (.sort u) [] →
      Deriv g x a d → safe b.usage d → Supply g b x →
      Deriv g y (instantiate t x) r → safe s.usage r → Supply g s y →
      Deriv g (.pair (.sigma b s a t) x y) (.sigma b s a t) (d ++ r)
  | unpack : Deriv g x (.sigma b s a t) d → Deriv g z (.sort u) [] →
      Deriv ((s,t)::(b,a)::g) e (liftTwo z) (inside s (inside b r)) →
      Deriv g (.unpack x e) z (d ++ r)
  | conv : Deriv g e a d → Deriv g a (.sort u) [] → Deriv g t (.sort u) [] →
      Meet a t → Deriv g e t d
  | perm : Deriv g e a d → d.Perm r → Deriv g e a r

inductive WF : Ctx → Prop where
  | nil : WF []
  | bind : WF g → Deriv g a (.sort u) [] → Allowed g b a u → WF ((b,a)::g)

variable {g h : Ctx} {e a : Expr} {d : Bag} {b : Binder} {u : Universe}
  {ρ : Ren} {σ : Sub} {m : Nat → Bag}

theorem Deriv.ren (q : Deriv g e a d) (p : RenOK g h ρ) :
    Deriv h (rename ρ e) (rename ρ a) (d.map ρ) := by
  induction q generalizing h ρ with
  | sort => exact .sort
  | nat => exact .nat
  | var s =>
    have r := Deriv.var (p s)
    simp only [charge] at r ⊢
    split <;> simp_all [rename]
  | pi _ ok _ ia it => exact .pi (ia p) (ok.ren p) (it p.lift)
  | lam _ ok _ _ cap ia it ie =>
    refine .lam (ia p) (ok.ren p) (it p.lift) ?_ (fun l => by simp [cap l])
    have r := ie p.lift
    simp only [inside, List.map_append, List.map_map, charge] at r ⊢
    split at r <;> simp only [*, ite_true, ite_false] <;> exact r
  | app _ _ arg sup f x =>
    rw [rename_open, List.map_append]
    exact .app (f p) (x p) (fun l => by simp [arg l]) (fun c w => (sup c w).ren p)
  | sigma _ l _ r ia it => exact .sigma (ia p) (l.ren p) (it p.lift) (r.ren p.lift)
  | pair _ _ l lx _ r ry ann ix iy =>
    have v := iy p
    rw [rename_open] at v
    rw [List.map_append]
    exact .pair (ann p) (ix p) (fun h => by simp [l h]) (fun c w => (lx c w).ren p)
      v (fun h => by simp [r h]) (fun c w => (ry c w).ren p)
  | unpack _ _ _ ix iz ie =>
    have v := ie (RenOK.lift p.lift)
    rw [map_inside,map_inside] at v
    rw [List.map_append]
    refine .unpack (ix p) (iz p) ?_
    simp only [liftTwo,rename_rename] at v ⊢
    exact v
  | conv _ _ _ eq ie ia it => exact .conv (ie p) (ia p) (it p) (renameMeet eq ρ)
  | perm _ w ih => exact .perm (ih p) (w.map ρ)

-- m gives the demands of the substitution images for linear slots.
-- An unrestricted slot has zero charge and thus requires an empty demand.
def Images (g h : Ctx) (σ : Sub) (m : Nat → Bag) :=
  ∀ {i b a}, Slot g i b a → Deriv h (σ i) (subst σ a) ((charge b i).flatMap m) ∧ Supply h b (σ i)

theorem Images.lift (p : Images g h σ m) :
    Images ((b,a)::g) ((b,subst σ a)::h) (upSub σ) (extend m) := by
  intro i c t q
  cases q with
  | here =>
    refine ⟨?_, fun _ w => .param .here w⟩
    rw [subst_rename]
    have r := Deriv.var (Slot.here (g := h) (a := subst σ a) (b := b))
    rw [rename_subst] at r
    simp only [charge] at r ⊢
    split at r <;> simp only [*, ite_true, ite_false] <;> exact r
  | there s =>
    have wk : RenOK h ((b,subst σ a)::h) Nat.succ := fun v => .there v
    refine ⟨?_, fun c w => ((p s).2 c w).ren wk⟩
    have r := (p s).1.ren wk
    rw [rename_subst] at r
    rw [subst_rename]
    simp only [charge] at r ⊢
    split at r <;> simp only [*, ite_true, ite_false, List.flatMap_singleton] at r ⊢ <;> exact r

theorem factSub (v : Fact g c a) (p : Images g h σ m) : Fact h c (subst σ a) := by
  induction v generalizing h σ m with
  | nat => exact .nat
  | sort => exact .sort
  | fn => exact .fn
  | sigmaV => exact .sigmaV
  | sigmaS l r => exact .sigmaS l r
  | result _ ih => exact .result (ih p.lift)
  | param q w => exact (p q).2 _ w
  | family _ ih => exact .family (ih p.lift)
  | atIndex _ ih => exact .atIndex (ih p)
  | expand s _ ih => exact .expand (s.sub σ) (ih p)

theorem allowedSub (v : Allowed g b a u) (p : Images g h σ m) :
    Allowed h b (subst σ a) u :=
  ⟨v.basic.imp_right (fun q => ⟨q.1,q.2.sub⟩), fun l => factSub (v.copy l) p,
   fun l => ⟨(v.repr l).1, factSub (v.repr l).2 p⟩⟩

theorem Deriv.sub (q : Deriv g e a d) (p : Images g h σ m) :
    Deriv h (subst σ e) (subst σ a) (d.flatMap m) := by
  induction q generalizing h σ m with
  | sort => exact .sort
  | nat => exact .nat
  | var s => exact (p s).1
  | pi _ ok _ ia it => exact .pi (ia p) (allowedSub ok p) (it p.lift)
  | lam _ ok _ _ cap ia it ie =>
    have r := ie p.lift
    rw [extend_inside] at r
    exact .lam (ia p) (allowedSub ok p) (it p.lift) r (fun l => by simp [cap l])
  | app _ _ arg sup f x =>
    rw [subst_instantiate, List.flatMap_append]
    exact .app (f p) (x p) (fun l => by simp [arg l]) (fun c w => factSub (sup c w) p)
  | sigma _ l _ r ia it => exact .sigma (ia p) (allowedSub l p) (it p.lift) (allowedSub r p.lift)
  | pair _ _ l lx _ r ry ann ix iy =>
    have v := iy p
    rw [subst_instantiate] at v
    rw [List.flatMap_append]
    exact .pair (ann p) (ix p) (fun h => by simp [l h]) (fun c w => factSub (lx c w) p)
      v (fun h => by simp [r h]) (fun c w => factSub (ry c w) p)
  | unpack _ _ _ ix iz ie =>
    have v := ie (Images.lift p.lift)
    rw [extend_inside,extend_inside] at v
    rw [List.flatMap_append]
    refine .unpack (ix p) (iz p) ?_
    simp only [liftTwo,subst_rename,rename_subst] at v ⊢
    exact v
  | conv _ _ _ eq ie ia it => exact .conv (ie p) (ia p) (it p) (stable eq σ)
  | perm _ w ih => exact .perm (ih p) (w.flatMap_right m)

variable {x t : Expr} {r : Bag} {k : Usage}

theorem plug (v : Deriv g x a r) (s : safe b.usage r) (sup : Supply g b x) :
    Images ((b,a)::g) g (single x) (replace r) := by
  intro i c z q
  cases q with
  | here =>
    refine ⟨?_,sup⟩
    rw [show subst (single x) (rename Nat.succ a) = a from instantiate_shift a x]
    unfold charge
    split
    · simpa [single, replace] using v
    · have hr := s (by cases hb : b.usage <;> simp_all)
      subst r
      exact v
  | @there _ j c z _ l =>
    refine ⟨?_,fun _ w => .param l w⟩
    rw [show subst (single x) (rename Nat.succ z) = z from instantiate_shift z x]
    have w := Deriv.var l
    simp only [charge] at w ⊢
    split at w <;> simp only [*, ite_true, ite_false] <;> exact w

theorem beta (body : Deriv ((b,a)::g) e t (inside b d))
    (v : Deriv g x a r) (s : safe b.usage r) (sup : Supply g b x) :
    Deriv g (instantiate e x) (instantiate t x) (d ++ r) := by
  have w := body.sub (plug v s sup)
  rw [replace_inside s] at w
  exact w.perm List.perm_append_comm



-- Inversion follows an arbitrary chain of conversions to a visible Pi.
theorem invert (q : Deriv g (.lam b a e) t d) (m : Meet t (.pi k b' a' z)) :
    b' = b ∧ a' = a ∧ safe k d ∧ ∃ w, Deriv ((b,a)::g) e z (inside b w) ∧ w.Perm d := by
  generalize he : Expr.lam b a e = y at q
  induction q <;> cases he
  case lam cap _ _ _ _ _ body _ =>
    obtain ⟨rfl,rfl,rfl,rfl⟩ := piRigid m
    exact ⟨rfl,rfl,cap,_,body,.refl _⟩
  case conv _ _ eq _ _ _ ih => exact ih (trans eq m) rfl
  case perm p _ ih =>
    obtain ⟨hb,ha,cap,w,body,pw⟩ := ih m rfl
    exact ⟨hb,ha,(fun l => by have z := cap l; rw [z] at p; exact p.symm.eq_nil),w,body,pw.trans p⟩

theorem preserve (q : Deriv g (.app (.lam b a e) x) t d) :
    Deriv g (instantiate e x) t d := by
  generalize he : Expr.app (.lam b a e) x = z at q
  induction q <;> cases he
  case app s f _ v sup _ =>
    obtain ⟨rfl,rfl,_,w,body,p⟩ := invert f ⟨_,.refl,.refl⟩
    exact (beta body v s sup).perm (p.append_right _)
  case perm p _ ih => exact (ih rfl).perm p
  case conv l r eq _ _ _ ih => exact .conv (ih rfl) l r eq

def Valid (g : Ctx) (e a : Expr) :=
  WF g ∧ ∃ d, Deriv g e a d ∧ Complete g d

-- Merely typing each image cannot rule out two slots aliasing a resource.
-- Check the sum on the context budget, independently of the client term.
theorem accepted_sub (q : Valid g e a) (wf : WF h) (p : Images g h σ m)
    (all : Complete h ((budget g).flatMap m)) :
    Valid h (subst σ e) (subst σ a) := by
  obtain ⟨_,d,typed,used⟩ := q
  exact ⟨wf,_,typed.sub p,(List.Perm.flatMap_right m used).trans all⟩


theorem head (s : Head e x) (v : Deriv g e t d) : Deriv g x t d := by
  induction v generalizing x with
  | perm _ p ih => exact (ih s).perm p
  | conv _ l r w ih _ _ => exact .conv (ih s) l r w
  | app f v safe sup ih _ =>
    cases s with
    | beta => exact preserve (.app f v safe sup)
    | left h => exact .app (ih h) v safe sup
  | sort | nat | var | pi | lam | sigma | pair | unpack => cases s

theorem acceptedHead (v : Valid g e t) (s : Head e x) : Valid g x t := by
  obtain ⟨wf,_,q,p⟩ := v
  exact ⟨wf,_,head s q,p⟩


def Form (g : Ctx) (a : Expr) := ∃ u, Deriv g a (.sort u) []

theorem Form.weaken (q : Form g a) (p : Binder × Expr) :
    Form (p::g) (rename Nat.succ a) := by
  obtain ⟨_,h⟩ := q
  have w : RenOK g (p::g) Nat.succ := fun v => .there v
  exact ⟨_,h.ren w⟩

theorem slotForm (q : Slot g i b a) (wf : WF g) : Form g a := by
  induction q with
  | here =>
    cases wf with
    | bind _ h _ => exact Form.weaken ⟨_,h⟩ _
  | there _ ih =>
    cases wf with
    | bind w _ _ => exact (ih w).weaken _

theorem piResult (q : Deriv g (.pi k b a t) x d) : Form ((b,a)::g) t := by
  generalize he : Expr.pi k b a t = z at q
  induction q <;> cases he
  case pi => exact ⟨_,by assumption⟩
  case perm _ _ ih => exact ih rfl
  case conv ih => exact ih rfl

theorem regular (q : Deriv g e a d) (wf : WF g) : Form g a := by
  induction q with
  | sort | nat | pi | sigma => exact ⟨_,.sort⟩
  | pair h _ _ _ _ _ _ _ _ _ => exact ⟨_,h⟩
  | unpack _ t _ _ _ _ => exact ⟨_,t⟩
  | var s => exact slotForm s wf
  | lam h ok t _ _ _ _ _ => exact ⟨_,.pi h ok t⟩
  | app _ v s sup ih _ =>
    obtain ⟨_,p⟩ := ih wf
    obtain ⟨_,r⟩ := piResult p
    exact ⟨_,r.sub (plug v s sup)⟩
  | conv _ _ h _ _ _ _ => exact ⟨_,h⟩
  | perm _ _ ih => exact ih wf

-- Invert a typed redex even if the consumer ignores its argument.
theorem argument (q : Deriv g (.app (.lam b a e) x) t d) :
    ∃ r, Deriv g x a r ∧ safe b.usage r ∧ Supply g b x := by
  generalize he : Expr.app (.lam b a e) x = z at q
  induction q <;> cases he
  case app s f _ v sup _ =>
    obtain ⟨rfl,rfl,_⟩ := invert f ⟨_,.refl,.refl⟩
    exact ⟨_,v,s,sup⟩
  case perm _ _ ih => exact ih rfl
  case conv ih => exact ih rfl

theorem factBeta (v : Fact g c (.app (.lam b a e) x))
    (q : Deriv g (.app (.lam b a e) x) t d) : Fact g c (instantiate e x) := by
  obtain ⟨_,arg,s,sup⟩ := argument q
  cases v with
  | atIndex f =>
    cases f with
    | family body => exact factSub body (plug arg s sup)
  | expand step w => rw [step.unique .beta] at w; exact w

theorem functionPart (q : Deriv g (.app e x) t d) : ∃ a r, Deriv g e a r := by
  generalize he : Expr.app e x = z at q
  induction q <;> cases he
  case app _ f _ _ _ _ => exact ⟨_,_,f⟩
  case perm _ _ ih => exact ih rfl
  case conv ih => exact ih rfl

theorem factHead (s : Head a y) (q : Deriv g a t d) : Fact g c a ↔ Fact g c y := by
  induction s generalizing d t with
  | beta => exact ⟨fun w => factBeta w q, fun w => .expand .beta w⟩
  | left h ih =>
    obtain ⟨_,_,fn⟩ := functionPart q
    refine ⟨?_,fun w => .expand (.left h) w⟩
    intro v
    cases v with
    | atIndex f => exact .atIndex ((ih fn).mp f)
    | expand step w => rw [step.unique (.left h)] at w; exact w


theorem factSpine (p : Spine a x) (h : Deriv g a t d) : Fact g c a ↔ Fact g c x := by
  induction p with
  | refl => rfl
  | step s _ ih => exact (factHead s h).trans (ih (head s h))

theorem allowedMeet (p : Meet a x) (l : Deriv g a (.sort u) []) (r : Deriv g x (.sort u) []) :
    Allowed g b a u ↔ Allowed g b x u := by
  obtain ⟨_,s,t⟩ := p
  have facts (c : Cap) := (factSpine (c := c) s l).trans (factSpine t r).symm
  have prov := (Conversion.providerPath (runtime := b.requires.value) s.path).trans
    (Conversion.providerPath t.path).symm
  constructor
  · intro h
    exact ⟨h.basic.imp_right (fun w => ⟨w.1,prov.mp w.2⟩),
      fun z => (facts _).mp (h.copy z),fun z => ⟨(h.repr z).1,(facts _).mp (h.repr z).2⟩⟩
  · intro h
    exact ⟨h.basic.imp_right (fun w => ⟨w.1,prov.mpr w.2⟩),
      fun z => (facts _).mpr (h.copy z),fun z => ⟨(h.repr z).1,(facts _).mpr (h.repr z).2⟩⟩

-- A variable can move only inside the class of its declared type.
theorem variableView (p : Deriv g (.var i) t d) :
    ∃ b a, Slot g i b a ∧ Meet a t ∧ (charge b i).Perm d := by
  generalize eq : Expr.var i = e at p
  induction p <;> cases eq
  case var s => exact ⟨_,_,s,⟨_,.refl,.refl⟩,.refl _⟩
  case perm w _ ih =>
    obtain ⟨_,_,s,m,h⟩ := ih rfl
    exact ⟨_,_,s,m,h.trans w⟩
  case conv _ _ w _ _ _ ih =>
    obtain ⟨_,_,s,m,h⟩ := ih rfl
    exact ⟨_,_,s,trans m w,h⟩


-- Count term occurrences, excluding indices and annotations.
def uses : Expr → Nat → Nat
  | .var j, i => if j = i then 1 else 0
  | .unpack x e, i => uses x i + uses e (i+2)
  | .app f x, i | .pair _ f x, i => uses f i + uses x i
  | .lam _ _ e, i => uses e (i+1)
  | _, _ => 0

theorem slotUnique (p : Slot g i b a) (q : Slot g i b' a') : b = b' ∧ a = a' := by
  induction p generalizing b' a' with
  | here => cases q; exact ⟨rfl,rfl⟩
  | there _ ih =>
    cases q with
    | there z =>
      obtain ⟨rfl,rfl⟩ := ih z
      exact ⟨rfl,rfl⟩

theorem countInside (b : Binder) (d : Bag) (i : Nat) :
    (inside b d).count (i+1) = d.count i := by
  have step : (d.map Nat.succ).count (i+1) = d.count i := by
    induction d with
    | nil => rfl
    | cons j ds ih => simp [List.count_cons,ih]
  simp [inside,charge,List.count_append,step]
  split <;> simp

theorem countUses (p : Deriv g e t d) (s : Slot g i b a) (lin : b.usage = .linear) :
    d.count i = uses e i := by
  induction p generalizing i b a with
  | var v =>
    rename_i j c z
    by_cases eq : j = i
    · subst j
      obtain ⟨rfl,rfl⟩ := slotUnique v s
      simp [charge,lin,uses]
    · simp [uses,eq,charge]
      split <;> simp [eq]
  | unpack _ _ _ ix _ ie =>
    have q := ie (.there (.there s)) lin
    rw [countInside,countInside] at q
    rw [List.count_append,ix s lin,q]; rfl
  | app _ _ _ _ f x | pair _ _ _ _ _ _ _ _ f x => rw [List.count_append, f s lin, x s lin]; rfl
  | lam _ _ _ _ _ _ _ ih =>
    have q := ih (.there s) lin
    rw [countInside] at q
    exact q
  | conv _ _ _ _ ih _ _ => exact ih s lin
  | perm _ w ih => exact (w.count_eq i).symm.trans (ih s lin)
  | _ => rfl

theorem boundOnce (p : Deriv g (.lam b a e) t d) (lin : b.usage = .linear) :
    uses e 0 = 1 := by
  generalize eq : Expr.lam b a e = v at p
  induction p <;> cases eq
  case lam body =>
    have c := countUses body .here lin
    rw [← c]
    simp [inside,charge,lin,List.count_eq_zero_of_not_mem]
  case perm _ _ ih => exact ih rfl
  case conv ih => exact ih rfl

section
variable {g : Ctx} {b s : Binder} {a t x y e z ann : Expr} {d r p q : Bag}

theorem substitutePair
    (l : Deriv g x a p) (sl : safe b.usage p) (cl : Supply g b x)
    (h : Deriv g y (instantiate t x) q) (sh : safe s.usage q) (ch : Supply g s y)
    (body : Deriv ((s,t)::(b,a)::g) e z (inside s (inside b d))) :
    Deriv g (openPair e x y) (openPair z x y) (d ++ p ++ q) := by
  have w := body.sub (Images.lift (b := s) (a := t) (plug l sl cl))
  rw [extend_inside] at w
  have v := beta w h sh ch
  rw [replace_inside sl] at v
  exact v.perm (List.perm_append_comm.append_right _)


theorem pairView (v : Deriv g (.pair ann x y) z r) (m : Meet z (.sigma b s a t)) :
    ann = .sigma b s a t ∧ ∃ p q, Deriv g x a p ∧ safe b.usage p ∧ Supply g b x ∧
      Deriv g y (instantiate t x) q ∧ safe s.usage q ∧ Supply g s y ∧ (p ++ q).Perm r := by
  generalize he : Expr.pair ann x y = u at v
  induction v <;> cases he
  case pair =>
    obtain ⟨rfl,rfl,rfl,rfl⟩ := sigmaRigid m
    exact ⟨rfl,_,_,by assumption,by assumption,by assumption,by assumption,by assumption,
      by assumption,.refl _⟩
  case perm p _ ih =>
    obtain ⟨eq,_,_,l,sl,cl,h,sh,ch,pq⟩ := ih m rfl
    exact ⟨eq,_,_,l,sl,cl,h,sh,ch,pq.trans p⟩
  case conv _ _ eq _ _ _ ih => exact ih (trans eq m) rfl

theorem preserveUnpack (v : Deriv g (.unpack (.pair ann x y) e) z r) :
    Deriv g (openPair e x y) z r := by
  generalize he : Expr.unpack (.pair ann x y) e = u at v
  induction v <;> cases he
  case unpack _ _ pkg _ body _ =>
    obtain ⟨_,_,_,l,sl,cl,h,sh,ch,pq⟩ := pairView pkg ⟨_,.refl,.refl⟩
    have w := substitutePair l sl cl h sh ch body
    rw [openLift,List.append_assoc] at w
    exact w.perm (List.perm_append_comm.trans (pq.append_right _))
  case perm p _ ih => exact (ih rfl).perm p

  case conv l r eq _ _ _ ih => exact .conv (ih rfl) l r eq

end
end Yuta.Pilot.R4
