import Yuta.Kernel.Binding

/-! A declarative substitution experiment. No conversion or execution judgment.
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

-- Only a type or a family returning a type can publish guarantees.
inductive Provider : Expr → Prop where
  | type : Provider (.sort (.type i))
  | fn : Provider t → Provider (.pi k b a t)
  | expand : Head (.app f x) z → Provider z → Provider (.app f x)

-- Shape evidence is always paired with typing at the use site.
-- For families the guarantee concerns every result, not the closure.
inductive Fact : Ctx → Cap → Expr → Prop where
  | nat : Fact g c (.const "Nat")
  | sort : Fact g .share (.sort u)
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
  basic : b.requires = {} ∨ (b.phase = .erase ∧ Provider a)
  copy : b.usage = .unrestricted → u ≠ .prop → Fact g .share a
  repr : b.phase = .exist → u ≠ .prop ∧ Fact g .value a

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

theorem Provider.ren (v : Provider a) : Provider (rename ρ a) := by
  induction v generalizing ρ with
  | type => exact .type
  | fn _ ih => exact .fn ih
  | expand s _ ih => exact .expand (s.ren ρ) ih

theorem Provider.sub (v : Provider a) : Provider (subst σ a) := by
  induction v generalizing σ with
  | type => exact .type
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
  | result _ ih => exact .result (ih p.lift)
  | param q w => exact .param (p q) w
  | family _ ih => exact .family (ih p.lift)
  | atIndex _ ih => exact .atIndex (ih p)
  | expand s _ ih => exact .expand (s.ren ρ) (ih p)

theorem Allowed.ren (v : Allowed g b a u) (p : RenOK g h ρ) :
    Allowed h b (rename ρ a) u :=
  ⟨v.basic.imp_right (fun q => ⟨q.1,q.2.ren⟩), fun l n => (v.copy l n).ren p,
   fun l => ⟨(v.repr l).1, (v.repr l).2.ren p⟩⟩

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
  | result _ ih => exact .result (ih p.lift)
  | param q w => exact (p q).2 _ w
  | family _ ih => exact .family (ih p.lift)
  | atIndex _ ih => exact .atIndex (ih p)
  | expand s _ ih => exact .expand (s.sub σ) (ih p)

theorem Allowed.sub (v : Allowed g b a u) (p : SubOK g h σ m) :
    Allowed h b (subst σ a) u :=
  ⟨v.basic.imp_right (fun q => ⟨q.1,q.2.sub⟩), fun l n => (v.copy l n).sub p,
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

theorem beta (body : Has ((b,a)::g) e t (inside b d))
    (v : Has g x a r) (s : safe b.usage r) (sup : Supply g b x) :
    Has g (instantiate e x) (instantiate t x) (d ++ r) := by
  have w := body.sub (plug v s sup)
  have eq : (inside b d).flatMap (replace r) = r ++ d := by
    simp only [inside, List.flatMap_append, List.flatMap_map, replace, charge]
    have hd : d.flatMap (fun i => [i]) = d := by induction d <;> simp_all
    rw [hd]
    split
    · simp [replace]
    · rw [s (by cases hb : b.usage <;> simp_all)]
      rfl
  rw [eq] at w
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

namespace Examples
def lin : Binder := ⟨.exist,.linear,{}⟩
def live : Binder := ⟨.exist,.unrestricted,{}⟩
def ghost : Binder := ⟨.erase,.linear,{}⟩
def idx : Binder := ⟨.erase,.unrestricted,{}⟩
def n := Expr.const "Nat"
def U := Expr.sort (.type 0)
def many := pi .unrestricted live n n
def ident := lam live n (.var 0)

theorem linOK : Allowed g lin n (.type 0) :=
  ⟨.inl rfl, by intro h; contradiction, fun _ => ⟨by decide, .nat⟩⟩
theorem liveOK : Allowed g live n (.type 0) :=
  ⟨.inl rfl, fun _ _ => .nat, fun _ => ⟨by decide, .nat⟩⟩
theorem manyOK : Allowed g live many (.type 0) :=
  ⟨.inl rfl, fun _ _ => .fn, fun _ => ⟨by decide, .result .nat⟩⟩
theorem manyTy : Has g many U [] := Has.pi .nat liveOK .nat
theorem identity : Has g ident many [] :=
  Has.lam .nat liveOK .nat (Has.var .here) (fun _ => rfl)

-- Closed linear identity used as a type-family argument.
def L := pi .unrestricted lin n n
def idL := lam lin n (.var 0)
def fam := pi .unrestricted idx L U
def env : Ctx := [(idx,fam)]
theorem lTy : Has g L U [] := Has.pi .nat linOK .nat
theorem lOK : Allowed g idx L (.type 0) :=
  ⟨.inl rfl, fun _ _ => .fn, by intro h; contradiction⟩
theorem envOK : Well env :=
  .bind .nil (.pi lTy lOK .sort) ⟨.inl rfl, fun _ _ => .fn, by intro h; contradiction⟩
theorem index_before : Accept env (app (lam idx L (app (.var 1) (.var 0))) idL) U := by
  have f : Has ((idx,L)::env) (.var 1) fam [] := Has.var (.there .here)
  have y : Has ((idx,L)::env) (.var 0) L [] := Has.var .here
  have body : Has ((idx,L)::env) (app (.var 1) (.var 0)) U [] :=
    Has.app f y (fun _ => rfl) (empty rfl)
  have v : Has env idL L [] := Has.lam .nat linOK .nat (Has.var .here) (fun _ => rfl)
  have fn : Has env (lam idx L (app (.var 1) (.var 0))) fam [] :=
    Has.lam lTy lOK .sort body (fun _ => rfl)
  exact ⟨envOK, [], Has.app fn v (fun _ => rfl) (empty rfl), .refl _⟩
theorem index_after : Accept env (app (.var 0) idL) U := accepted_beta index_before

-- A dependent codomain. A and the bound value both disappear at runtime.
def poly := lam idx U (lam ghost (.var 0) (.var 0))
def cod := pi .unrestricted ghost (.var 0) (.var 1)
theorem spec_before : Accept [] (app poly n) (pi .unrestricted ghost n n) := by
  have ok : Allowed [] idx U (.type 1) :=
    ⟨.inl rfl, fun _ _ => .sort, by intro h; contradiction⟩
  have z : Allowed [(idx,U)] ghost (.var 0) (.type 0) :=
    ⟨.inl rfl, by intro h; contradiction, by intro h; contradiction⟩
  have A : Has [(idx,U)] (.var 0) U [] := Has.var .here
  have B : Has [(ghost,.var 0),(idx,U)] (.var 1) U [] := Has.var (.there .here)
  have body : Has [(idx,U)] (lam ghost (.var 0) (.var 0)) cod [] :=
    Has.lam A z B (Has.var .here) (fun _ => rfl)
  have fn : Has [] poly (pi .unrestricted idx U cod) [] :=
    Has.lam .sort ok (.pi A z B) body (fun _ => rfl)
  exact ⟨.nil, [], Has.app fn .nat (fun _ => rfl) (empty rfl), .refl _⟩
theorem spec_after : Accept [] (lam ghost n (.var 0)) (pi .unrestricted ghost n n) :=
  accepted_beta spec_before

-- The hidden intermediate contract from Separate.lean.
def nested := app (lam live many (lam live many (lam live many (.var 3)))) ident
def result := pi .linear live many (pi .linear live many many)
theorem nested_before : Accept [] (app (lam lin many nested) ident) result := by
  let G : Ctx := [(lin,many)]
  let H := (live,many)::G
  let J := (live,many)::H
  have one : Has J (lam live many (.var 3)) (pi .linear live many many) [2] :=
    Has.lam manyTy manyOK manyTy (Has.var (.there (.there (.there .here)))) (by intro h; contradiction)
  have two : Has H (lam live many (lam live many (.var 3))) result [1] :=
    Has.lam manyTy manyOK (.pi manyTy manyOK manyTy) one (by intro h; contradiction)
  have ty {g : Ctx} : Has g result U [] := Has.pi manyTy manyOK (.pi manyTy manyOK manyTy)
  have make : Has G (lam live many (lam live many (lam live many (.var 3))))
      (pi .linear live many result) [0] :=
    Has.lam manyTy manyOK ty two (by intro h; contradiction)
  have inner : Has G nested result [0] := Has.app make identity (fun _ => rfl) (empty rfl)
  have ok : Allowed [] lin many (.type 0) :=
    ⟨.inl rfl, by intro h; contradiction, fun _ => ⟨by decide, .result .nat⟩⟩
  have outer : Has [] (lam lin many nested) (pi .unrestricted lin many result) [] :=
    Has.lam manyTy ok ty inner (fun _ => rfl)
  exact ⟨.nil, [], Has.app outer identity (by intro h; contradiction) (empty rfl), .refl _⟩
theorem nested_after :
    Accept [] (app (lam live many (lam live many (lam live many ident))) ident) result :=
  accepted_beta nested_before

def resource : Ctx := [(lin,n)]
theorem use_before : Accept resource (app idL (.var 0)) n := by
  have f : Has resource idL L [] := Has.lam .nat linOK .nat (Has.var .here) (fun _ => rfl)
  have v : Has resource (.var 0) n [0] := Has.var .here
  exact ⟨.bind .nil .nat linOK, [0], Has.app f v (by intro h; contradiction) (empty rfl), .refl _⟩

theorem use_after : Accept resource (.var 0) n := accepted_beta use_before

theorem cannot_drop : ¬ Complete resource [] := by
  intro p
  have bad : 0 = 1 := p.length_eq
  contradiction

theorem cannot_alias :
    ¬ Complete resource ((budget [(lin,n),(lin,n)]).flatMap (fun _ => [0])) := by
  intro p
  have bad : 2 = 1 := p.length_eq
  contradiction

theorem cannot_reuse_capture : ¬ Accept resource (lam live n (.var 1)) many := by
  rintro ⟨_,d,h,all⟩
  have z := no_capture h
  subst d
  exact cannot_drop all

-- A proof of P → P under an abstract proposition P.
theorem proofId : Accept [(idx,.sort .prop)] (lam idx (.var 0) (.var 0))
    (pi .unrestricted idx (.var 0) (.var 1)) := by
  have p : Has [(idx,.sort .prop)] (.var 0) (.sort .prop) [] := Has.var .here
  have q : Has [(idx,.var 0),(idx,.sort .prop)] (.var 1) (.sort .prop) [] :=
    Has.var (.there .here)
  have ok : Allowed [(idx,.sort .prop)] idx (.var 0) .prop :=
    ⟨.inl rfl, fun _ h => (h rfl).elim, by intro h; contradiction⟩
  exact ⟨.bind .nil .sort ⟨.inl rfl, fun _ _ => .sort, by intro h; contradiction⟩,
    [], Has.lam p ok q (Has.var .here) (fun _ => rfl), .refl _⟩


-- A family may be reusable while producing non-shareable types.
def dataArg : Binder := { idx with requires := ⟨true,false⟩ }
def both : Binder := { idx with requires := ⟨true,true⟩ }
def once := pi .linear live n n
def familyTy := pi .unrestricted idx n U
def constant (a : Expr) := lam idx n a

theorem dataOK : Allowed g dataArg U (.type 1) :=
  ⟨.inr ⟨rfl,.type⟩, fun _ _ => .sort, by intro h; contradiction⟩
theorem bothOK : Allowed g both U (.type 1) :=
  ⟨.inr ⟨rfl,.type⟩, fun _ _ => .sort, by intro h; contradiction⟩
theorem onceTy : Has g once U [] := Has.pi .nat liveOK .nat
theorem onceValue : Supply g dataArg once := by
  intro c w
  cases c with
  | value => exact .result .nat
  | share => contradiction

theorem onceNotShared : ¬ Supply g both once := by
  intro p
  cases p .share rfl

-- Accept a runtime binder for an abstract type. Swapping the two identical
-- universes must not let the newer parameter borrow an older guarantee.
theorem abstractLinear : Allowed [(dataArg,U)] lin (.var 0) (.type 0) :=
  ⟨.inl rfl, by intro h; contradiction, fun _ => ⟨by decide,.param .here rfl⟩⟩
theorem abstractFree : Allowed [(both,U)] live (.var 0) (.type 0) :=
  ⟨.inl rfl, fun _ _ => .param .here rfl, fun _ => ⟨by decide,.param .here rfl⟩⟩
theorem noBorrow : ¬ Allowed [(dataArg,U),(both,U)] live (.var 0) (.type 0) := by
  intro p
  cases p.copy rfl (by decide) with
  | param s w => cases s; contradiction

def client := lam dataArg U (lam lin (.var 0) (.var 0))
def out := pi .unrestricted lin (.var 0) (.var 1)
theorem clientTy : Has [] client (pi .unrestricted dataArg U out) [] := by
  have A : Has [(dataArg,U)] (.var 0) U [] := Has.var .here
  have B : Has [(lin,.var 0),(dataArg,U)] (.var 1) U [] := Has.var (.there .here)
  have body : Has [(dataArg,U)] (lam lin (.var 0) (.var 0)) out [] :=
    Has.lam A abstractLinear B (Has.var .here) (fun _ => rfl)
  exact Has.lam .sort dataOK (.pi A abstractLinear B) body (fun _ => rfl)

theorem specialize (v : Has [] a U []) (cap : Supply [] dataArg a) :
    Accept [] (instantiate (lam lin (.var 0) (.var 0)) a) (instantiate out a) :=
  accepted_beta ⟨.nil,[],Has.app clientTy v (fun _ => rfl) cap,.refl _⟩
theorem useOnce : Accept [] (lam lin once (.var 0)) (pi .unrestricted lin once once) :=
  specialize onceTy onceValue
theorem useNat : Accept [] (lam lin n (.var 0)) (pi .unrestricted lin n n) :=
  specialize (a := n) .nat (fun _ _ => .nat)

theorem indexOK : Allowed g idx n (.type 0) :=
  ⟨.inl rfl,fun _ _ => .nat,by intro h; contradiction⟩
theorem familyOK : Allowed g both familyTy (.type 1) :=
  ⟨.inr ⟨rfl,.fn .type⟩, fun _ _ => .fn, by intro h; contradiction⟩
theorem reusableProvider : Has [] (constant once) familyTy [] :=
  Has.lam .nat indexOK .sort onceTy (fun _ => rfl)
theorem familyValue : Supply [] dataArg (constant once) :=
  fun c w => .family (onceValue c w)
theorem familyNotShared : ¬ Supply [] both (constant once) := by
  intro p
  cases p .share rfl with
  | family body => cases body

-- Even if a consumer ignores F it must still check its contract.
theorem cannotSkip {t : Expr} {d : Bag} :
    ¬ Has [] (app (lam both familyTy n) (constant once)) t d := by
  intro q
  obtain ⟨_,_,_,sup⟩ := argument q
  exact familyNotShared sup

-- F and i are opaque. The public contract suffices to form a free binder F(i).
def inputs : Ctx := [(idx,n),(both,familyTy)]
def field := app (.var 1) (.var 0)
theorem fieldTy : Has inputs field U [] := by
  have f : Has inputs (.var 1) familyTy [] := Has.var (.there .here)
  have i : Has inputs (.var 0) n [] := Has.var .here
  exact Has.app f i (fun _ => rfl) (empty rfl)
theorem fieldAllowed : Allowed inputs live field (.type 0) :=
  ⟨.inl rfl,fun _ _ => .atIndex (.param (.there .here) rfl),
   fun _ => ⟨by decide,.atIndex (.param (.there .here) rfl)⟩⟩
theorem fieldWell : Well ((live,field)::inputs) :=
  .bind (.bind (.bind .nil (.pi .nat indexOK .sort) familyOK) .nat indexOK)
    fieldTy fieldAllowed

-- Replace the hidden family while retaining the index binder.
def natFamily := constant n
def inst := upSub (single natFamily)
theorem familySub : SubOK inputs [(idx,n)] inst (extend (replace [])) := by
  have ty : Has [] natFamily familyTy [] :=
    Has.lam .nat indexOK .sort .nat (fun _ => rfl)
  have cap : Supply [] both natFamily := fun _ _ => .family .nat
  intro i b a w
  exact SubOK.lift (b := idx) (a := n) (plug ty (fun _ => rfl) cap) w

theorem specializedField : Allowed [(idx,n)] live (app natFamily (.var 0)) (.type 0) :=
  fieldAllowed.sub familySub
theorem specializedTy : Has [(idx,n)] (app natFamily (.var 0)) U [] :=
  fieldTy.sub familySub
theorem reducedField : Fact [(idx,n)] .share n :=
  Fact.beta (specializedField.copy rfl (by decide)) specializedTy

-- Sharing a sort does not give a runtime representation.
def shareOnly : Binder := { idx with requires := ⟨false,true⟩ }
theorem propShare : Supply [] shareOnly (.sort .prop) := by
  intro c w
  cases c with
  | value => contradiction
  | share => exact .sort
theorem propNotValue : ¬ Supply [] dataArg (.sort .prop) := by
  intro p
  cases p .value rfl
end Examples
end Yuta.Pilot
