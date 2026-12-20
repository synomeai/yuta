import Yuta.Kernel.Binding

/-! Declarative rules of the Pi candidate. No conversion or execution judgment.
    A demand is a bag of linear indices, represented up to permutation. -/
namespace Yuta.Pilot
open Expr

abbrev Ctx := List (Binder × Expr)
abbrev Bag := List Nat

def charge (b : Binder) (i : Nat) : Bag :=
  if b.usage = .linear then [i] else []

def inside (b : Binder) (d : Bag) := charge b 0 ++ d.map Nat.succ
def safe (k : Usage) (d : Bag) := k = .unrestricted → d = []

def next : Universe → Universe
  | .prop => .type 0
  | .type i => .type (i+1)

def product : Universe → Universe → Universe
  | _, .prop => .prop
  | .prop, v => v
  | .type i, .type j => .type (max i j)

inductive Slot : Ctx → Nat → Binder → Expr → Prop where
  | here : Slot ((b,a)::g) 0 b (rename Nat.succ a)
  | there : Slot g i b a → Slot (p::g) (i+1) b (rename Nat.succ a)

inductive Cap where
  | value | share

def asks (b : Binder) : Cap → Prop
  | .value => b.requires.value = true
  | .share => b.requires.share = true

-- One weak-head step. No reduction of arguments or private symbols.
inductive Head : Expr → Expr → Prop where
  | beta : Head (.app (.lam b a e) x) (instantiate e x)
  | left : Head f f' → Head (.app f x) (.app f' x)

theorem Head.unique (l : Head t x) (r : Head t y) : x = y := by
  induction l generalizing y with
  | beta =>
    cases r with
    | beta => rfl
    | left h => cases h
  | left h ih =>
    cases r with
    | beta => cases h
    | left h' => rw [ih h']

theorem rename_open (ρ : Ren) (t x : Expr) :
    rename ρ (instantiate t x) = instantiate (rename (upRen ρ) t) (rename ρ x) := by
  unfold instantiate
  rw [rename_subst, subst_rename]
  congr 1
  funext i
  cases i <;> rfl

theorem Head.ren (s : Head t x) (ρ : Ren) : Head (rename ρ t) (rename ρ x) := by
  induction s with
  | beta => rw [rename_open]; exact .beta
  | left _ ih => exact .left ih

theorem Head.sub (s : Head t x) (σ : Sub) : Head (subst σ t) (subst σ x) := by
  induction s with
  | beta => rw [subst_instantiate]; exact .beta
  | left _ ih => exact .left ih

-- The flag says whether the client requires runtime representation.
-- A proposition or predicate may publish share, never value.
inductive Provider (runtime : Bool) : Expr → Prop where
  | type : Provider runtime (.sort (.type i))
  | prop : runtime = false → Provider runtime (.sort .prop)
  | fn : Provider runtime t → Provider runtime (.pi k b a t)
  | expand : Head (.app f x) z → Provider runtime z → Provider runtime (.app f x)

-- Shape evidence is always paired with typing at the use site.
-- For families the guarantee concerns every result, not the closure.
inductive Fact : Ctx → Cap → Expr → Prop where
  | nat : Fact g c (.const "Nat")
  | sort : Fact g .share (.sort u)
  | sigmaV : Fact g .value (.sigma b s a t)
  | sigmaS {b s : Binder} : b.usage = .unrestricted → s.usage = .unrestricted →
      Fact g .share (.sigma b s a t)
  | fn : Fact g .share (.pi .unrestricted b a t)
  | result : Fact ((b,a)::g) .value t → Fact g .value (.pi k b a t)
  | param : Slot g i b a → asks b c → Fact g c (.var i)
  | family : Fact ((b,a)::g) c t → Fact g c (.lam b a t)
  | atIndex : Fact g c f → Fact g c (.app f x)
  | expand : Head (.app f x) z → Fact g c z → Fact g c (.app f x)

def Supply (g : Ctx) (b : Binder) (x : Expr) := ∀ c, asks b c → Fact g c x

theorem empty {b : Binder} {x : Expr} {g : Ctx} (h : b.requires = {}) : Supply g b x := by
  intro c hc
  cases c <;> simp [asks,h] at hc

structure Allowed (g : Ctx) (b : Binder) (a : Expr) (u : Universe) : Prop where
  basic : b.requires = {} ∨ (b.phase = .erase ∧ Provider b.requires.value a)
  copy : b.usage = .unrestricted → Fact g .share a
  repr : b.phase = .exist → u ≠ .prop ∧ Fact g .value a

def level : Universe → Nat
  | .prop => 0
  | .type i => i

def sumSort (u v : Universe) := Universe.type (max (level u) (level v))
def liftTwo (e : Expr) := rename Nat.succ (rename Nat.succ e)

theorem lowerTwo (e : Expr) : rename (fun i => i - 2) (liftTwo e) = e := by
  unfold liftTwo
  rw [rename_rename,rename_rename]
  exact rename_id e

-- The call contract is chosen in the derivation, never recomputed from captures.
inductive Has : Ctx → Expr → Expr → Bag → Prop where
  | sort : Has g (.sort u) (.sort (next u)) []
  | nat : Has g (.const "Nat") (.sort (.type 0)) []
  | var : Slot g i b a → Has g (.var i) a (charge b i)
  | pi : Has g a (.sort u) [] → Allowed g b a u →
      Has ((b,a)::g) t (.sort v) [] →
      Has g (.pi k b a t) (.sort (product u v)) []
  | lam : Has g a (.sort u) [] → Allowed g b a u →
      Has ((b,a)::g) t (.sort v) [] →
      Has ((b,a)::g) e t (inside b d) → safe k d →
      Has g (.lam b a e) (.pi k b a t) d
  | app : Has g f (.pi k b a t) d → Has g x a r → safe b.usage r → Supply g b x →
      Has g (.app f x) (instantiate t x) (d ++ r)
  | sigma : Has g a (.sort u) [] → Allowed g b a u →
      Has ((b,a)::g) t (.sort v) [] → Allowed ((b,a)::g) s t v →
      Has g (.sigma b s a t) (.sort (sumSort u v)) []
  | pair : Has g (.sigma b s a t) (.sort u) [] →
      Has g x a d → safe b.usage d → Supply g b x →
      Has g y (instantiate t x) r → safe s.usage r → Supply g s y →
      Has g (.pair (.sigma b s a t) x y) (.sigma b s a t) (d ++ r)
  | unpack : Has g x (.sigma b s a t) d → Has g z (.sort u) [] →
      Has ((s,t)::(b,a)::g) e (liftTwo z) (inside s (inside b r)) →
      Has g (.unpack x e) z (d ++ r)
  | perm : Has g e a d → d.Perm r → Has g e a r

inductive Well : Ctx → Prop where
  | nil : Well []
  | bind : Well g → Has g a (.sort u) [] → Allowed g b a u → Well ((b,a)::g)

-- Open judgments account for demand. A complete use of a context must
-- additionally discharge every linear slot exactly once.
def budget (g : Ctx) : Bag :=
  (List.range g.length).flatMap fun i =>
    match g[i]? with
    | some (b,_) => charge b i
    | none => []

def Complete (g : Ctx) (d : Bag) := d.Perm (budget g)

variable {g h : Ctx} {e a : Expr} {d : Bag} {b : Binder} {u : Universe}
  {ρ : Ren} {σ : Sub} {m : Nat → Bag}

theorem Provider.ren (v : Provider runtime a) : Provider runtime (rename ρ a) := by
  induction v generalizing ρ with
  | type => exact .type
  | prop h => exact .prop h
  | fn _ ih => exact .fn ih
  | expand s _ ih => exact .expand (s.ren ρ) ih

theorem Provider.sub (v : Provider runtime a) : Provider runtime (subst σ a) := by
  induction v generalizing σ with
  | type => exact .type
  | prop h => exact .prop h
  | fn _ ih => exact .fn ih
  | expand s _ ih => exact .expand (s.sub σ) ih

def RenOK (g h : Ctx) (ρ : Ren) :=
  ∀ {i b a}, Slot g i b a → Slot h (ρ i) b (rename ρ a)

theorem RenOK.lift (p : RenOK g h ρ) :
    RenOK ((b,a)::g) ((b,rename ρ a)::h) (upRen ρ) := by
  intro i c t q
  cases q with
  | here =>
    have r := Slot.here (g := h) (a := rename ρ a) (b := b)
    rw [rename_rename] at r ⊢
    exact r
  | there s =>
    have r := Slot.there (p := (b,rename ρ a)) (p s)
    rw [rename_rename] at r ⊢
    exact r

theorem Fact.ren (v : Fact g c a) (p : RenOK g h ρ) : Fact h c (rename ρ a) := by
  induction v generalizing h ρ with
  | nat => exact .nat
  | sort => exact .sort
  | fn => exact .fn
  | sigmaV => exact .sigmaV
  | sigmaS l r => exact .sigmaS l r
  | result _ ih => exact .result (ih p.lift)
  | param q w => exact .param (p q) w
  | family _ ih => exact .family (ih p.lift)
  | atIndex _ ih => exact .atIndex (ih p)
  | expand s _ ih => exact .expand (s.ren ρ) (ih p)

theorem Allowed.ren (v : Allowed g b a u) (p : RenOK g h ρ) :
    Allowed h b (rename ρ a) u :=
  ⟨v.basic.imp_right (fun q => ⟨q.1,q.2.ren⟩), fun l => (v.copy l).ren p,
   fun l => ⟨(v.repr l).1, (v.repr l).2.ren p⟩⟩

theorem map_inside (ρ : Ren) (b : Binder) (d : Bag) :
    (inside b d).map (upRen ρ) = inside b (d.map ρ) := by
  simp only [inside,List.map_append,List.map_map,charge]
  split <;> rfl

theorem Has.ren (q : Has g e a d) (p : RenOK g h ρ) :
    Has h (rename ρ e) (rename ρ a) (d.map ρ) := by
  induction q generalizing h ρ with
  | sort => exact .sort
  | nat => exact .nat
  | var s =>
    have r := Has.var (p s)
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
  | perm _ w ih => exact .perm (ih p) (w.map ρ)

-- m gives the demands of the substitution images for linear slots.
-- An unrestricted slot has zero charge and thus requires an empty demand.
def SubOK (g h : Ctx) (σ : Sub) (m : Nat → Bag) :=
  ∀ {i b a}, Slot g i b a → Has h (σ i) (subst σ a) ((charge b i).flatMap m) ∧ Supply h b (σ i)

def extend (m : Nat → Bag) : Nat → Bag
  | 0 => [0]
  | i+1 => (m i).map Nat.succ

theorem SubOK.lift (p : SubOK g h σ m) :
    SubOK ((b,a)::g) ((b,subst σ a)::h) (upSub σ) (extend m) := by
  intro i c t q
  cases q with
  | here =>
    refine ⟨?_, fun _ w => .param .here w⟩
    rw [subst_rename]
    have r := Has.var (Slot.here (g := h) (a := subst σ a) (b := b))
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

theorem Fact.sub (v : Fact g c a) (p : SubOK g h σ m) : Fact h c (subst σ a) := by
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

theorem Allowed.sub (v : Allowed g b a u) (p : SubOK g h σ m) :
    Allowed h b (subst σ a) u :=
  ⟨v.basic.imp_right (fun q => ⟨q.1,q.2.sub⟩), fun l => (v.copy l).sub p,
   fun l => ⟨(v.repr l).1, (v.repr l).2.sub p⟩⟩

theorem extend_inside (b : Binder) (d : Bag) (m : Nat → Bag) :
    (inside b d).flatMap (extend m) = inside b (d.flatMap m) := by
  simp only [inside, List.flatMap_append, List.flatMap_map, List.map_flatMap, charge]
  split <;> rfl

theorem Has.sub (q : Has g e a d) (p : SubOK g h σ m) :
    Has h (subst σ e) (subst σ a) (d.flatMap m) := by
  induction q generalizing h σ m with
  | sort => exact .sort
  | nat => exact .nat
  | var s => exact (p s).1
  | pi _ ok _ ia it => exact .pi (ia p) (ok.sub p) (it p.lift)
  | lam _ ok _ _ cap ia it ie =>
    have r := ie p.lift
    rw [extend_inside] at r
    exact .lam (ia p) (ok.sub p) (it p.lift) r (fun l => by simp [cap l])
  | app _ _ arg sup f x =>
    rw [subst_instantiate, List.flatMap_append]
    exact .app (f p) (x p) (fun l => by simp [arg l]) (fun c w => (sup c w).sub p)
  | sigma _ l _ r ia it => exact .sigma (ia p) (l.sub p) (it p.lift) (r.sub p.lift)
  | pair _ _ l lx _ r ry ann ix iy =>
    have v := iy p
    rw [subst_instantiate] at v
    rw [List.flatMap_append]
    exact .pair (ann p) (ix p) (fun h => by simp [l h]) (fun c w => (lx c w).sub p)
      v (fun h => by simp [r h]) (fun c w => (ry c w).sub p)
  | unpack _ _ _ ix iz ie =>
    have v := ie (SubOK.lift p.lift)
    rw [extend_inside,extend_inside] at v
    rw [List.flatMap_append]
    refine .unpack (ix p) (iz p) ?_
    simp only [liftTwo,subst_rename,rename_subst] at v ⊢
    exact v
  | perm _ w ih => exact .perm (ih p) (w.flatMap_right m)

def replace (r : Bag) : Nat → Bag
  | 0 => r
  | i+1 => [i]

variable {x t : Expr} {r : Bag} {k : Usage}

theorem plug (v : Has g x a r) (s : safe b.usage r) (sup : Supply g b x) :
    SubOK ((b,a)::g) g (single x) (replace r) := by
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
    have w := Has.var l
    simp only [charge] at w ⊢
    split at w <;> simp only [*, ite_true, ite_false] <;> exact w

theorem replace_inside (s : safe b.usage r) (d : Bag) :
    (inside b d).flatMap (replace r) = r ++ d := by
  simp only [inside, List.flatMap_append, List.flatMap_map, replace, charge]
  have hd : d.flatMap (fun i => [i]) = d := by induction d <;> simp_all
  rw [hd]
  split
  · simp [replace]
  · rw [s (by cases hb : b.usage <;> simp_all)]
    rfl

theorem beta (body : Has ((b,a)::g) e t (inside b d))
    (v : Has g x a r) (s : safe b.usage r) (sup : Supply g b x) :
    Has g (instantiate e x) (instantiate t x) (d ++ r) := by
  have w := body.sub (plug v s sup)
  rw [replace_inside s] at w
  exact w.perm List.perm_append_comm


theorem invertLam (q : Has g (.lam b a e) (.pi k b' a' t) d) :
    b' = b ∧ a' = a ∧ safe k d ∧ ∃ w, Has ((b,a)::g) e t (inside b w) ∧ w.Perm d := by
  generalize he : Expr.lam b a e = z at q
  generalize ht : Expr.pi k b' a' t = y at q
  induction q <;> cases he
  case lam cap _ _ _ _ _ body _ =>
    cases ht
    exact ⟨rfl, rfl, cap, _, body, .refl _⟩
  case perm p _ ih =>
    obtain ⟨hb,ha,cap,w,body,pw⟩ := ih rfl ht
    exact ⟨hb,ha,(fun l => by have z := cap l; rw [z] at p; exact p.symm.eq_nil),w,body,pw.trans p⟩

/-- Root beta preserves the very type and bag of the original application. -/
theorem preserve (q : Has g (.app (.lam b a e) x) t d) :
    Has g (instantiate e x) t d := by
  generalize he : Expr.app (.lam b a e) x = z at q
  induction q <;> cases he
  case app s f _ v sup _ =>
    obtain ⟨rfl,rfl,_,w,body,p⟩ := invertLam f
    exact (beta body v s sup).perm (p.append_right _)
  case perm p _ ih => exact (ih rfl).perm p

def Accept (g : Ctx) (e a : Expr) :=
  Well g ∧ ∃ d, Has g e a d ∧ Complete g d

-- Merely typing each image cannot rule out two slots aliasing a resource.
-- Check the sum on the context budget, independently of the client term.
theorem accepted_sub (q : Accept g e a) (wf : Well h) (p : SubOK g h σ m)
    (all : Complete h ((budget g).flatMap m)) :
    Accept h (subst σ e) (subst σ a) := by
  obtain ⟨_,d,typed,used⟩ := q
  exact ⟨wf,_,typed.sub p,(List.Perm.flatMap_right m used).trans all⟩

theorem accepted_beta (q : Accept g (.app (.lam b a e) x) t) :
    Accept g (instantiate e x) t := by
  obtain ⟨wf,d,typed,all⟩ := q
  exact ⟨wf,d,preserve typed,all⟩

theorem no_capture (q : Has g (.lam b a e) (.pi .unrestricted b' a' t) d) :
    d = [] := (invertLam q).2.2.1 rfl

theorem no_live_index (q : Has g (.pi k b a t) e d) : d = [] := by
  generalize hz : Expr.pi k b a t = z at q
  induction q <;> cases hz
  case pi => rfl
  case perm p _ ih =>
    have z := ih rfl
    rw [z] at p
    exact p.symm.eq_nil

-- Invert a typed redex even if the consumer ignores its argument.
theorem argument (q : Has g (.app (.lam b a e) x) t d) :
    ∃ r, Has g x a r ∧ safe b.usage r ∧ Supply g b x := by
  generalize he : Expr.app (.lam b a e) x = z at q
  induction q <;> cases he
  case app s f _ v sup _ =>
    obtain ⟨rfl,rfl,_⟩ := invertLam f
    exact ⟨_,v,s,sup⟩
  case perm _ _ ih => exact ih rfl

theorem Fact.beta (v : Fact g c (.app (.lam b a e) x))
    (q : Has g (.app (.lam b a e) x) t d) : Fact g c (instantiate e x) := by
  obtain ⟨_,arg,s,sup⟩ := argument q
  cases v with
  | atIndex f =>
    cases f with
    | family body => exact body.sub (plug arg s sup)
  | expand step w => rw [step.unique .beta] at w; exact w

theorem functionPart (q : Has g (.app e x) t d) : ∃ a r, Has g e a r := by
  generalize he : Expr.app e x = z at q
  induction q <;> cases he
  case app _ f _ _ _ _ => exact ⟨_,_,f⟩
  case perm _ _ ih => exact ih rfl

theorem Fact.head (s : Head a y) (q : Has g a t d) : Fact g c a ↔ Fact g c y := by
  induction s generalizing d t with
  | beta => exact ⟨fun w => w.beta q, fun w => .expand .beta w⟩
  | left h ih =>
    obtain ⟨_,_,fn⟩ := functionPart q
    refine ⟨?_,fun w => .expand (.left h) w⟩
    intro v
    cases v with
    | atIndex f => exact .atIndex ((ih fn).mp f)
    | expand step w => rw [step.unique (.left h)] at w; exact w

variable {s : Binder}

/-- The sort matters for runtime eligibility. Sharing has one rule. -/
theorem basicAllowed (plain : b.requires = {}) :
    Allowed g b a u ↔
      (b.usage = .unrestricted → Fact g .share a) ∧
      (b.phase = .exist → u ≠ .prop ∧ Fact g .value a) :=
  ⟨fun ok => ⟨ok.copy,ok.repr⟩, fun h => ⟨.inl plain,h.1,h.2⟩⟩

/-- Free binders must be justified before and after abstract specialization,
    even if the argument is erased and the type is a proposition. -/
theorem Allowed.sharedAfter (ok : Allowed g b a u) (free : b.usage = .unrestricted)
    (p : SubOK g h σ m) : Fact h .share (subst σ a) :=
  (ok.sub p).copy free

theorem Allowed.onceLinear (ok : Allowed g b (.pi .linear s a t) u) :
    b.usage = .linear := by
  cases w : b.usage with
  | linear => rfl
  | unrestricted => cases ok.copy w

theorem Allowed.proofErased (ok : Allowed g b a .prop) : b.phase = .erase := by
  cases w : b.phase with
  | erase => rfl
  | exist => exact False.elim ((ok.repr w).1 rfl)

/-- The context itself cannot introduce a free one-shot assumption. -/
theorem Slot.allowed (wf : Well g) (v : Slot g i b a) : ∃ u, Allowed g b a u := by
  induction v with
  | here =>
    cases wf with
    | bind _ _ ok => exact ⟨_,ok.ren (ρ := Nat.succ) (fun q => .there q)⟩
  | there _ ih =>
    cases wf with
    | bind prior _ _ =>
      obtain ⟨_,ok⟩ := ih prior
      exact ⟨_,ok.ren (ρ := Nat.succ) (fun q => .there q)⟩

theorem Slot.onceLinear (wf : Well g) (v : Slot g i b (.pi .linear s a t)) :
    b.usage = .linear := by
  obtain ⟨_,ok⟩ := v.allowed wf
  exact ok.onceLinear
end Yuta.Pilot
