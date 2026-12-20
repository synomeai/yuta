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

inductive Share : Expr → Prop where
  | nat : Share (.const "Nat")
  | sort : Share (.sort u)
  | fn : Share (.pi .unrestricted b a t)

inductive Live : Expr → Prop where
  | nat : Live (.const "Nat")
  | fn : Live t → Live (.pi k b a t)

-- Conservative until abstract provider guarantees are represented.
structure Allowed (b : Binder) (a : Expr) (u : Universe) : Prop where
  basic : b.requires = {}
  copy : b.usage = .unrestricted → u ≠ .prop → Share a
  repr : b.phase = .exist → u ≠ .prop ∧ Live a

inductive Slot : Ctx → Nat → Binder → Expr → Prop where
  | here : Slot ((b,a)::g) 0 b (rename Nat.succ a)
  | there : Slot g i b a → Slot (p::g) (i+1) b (rename Nat.succ a)

-- The call contract is chosen in the derivation, never recomputed from captures.
inductive Has : Ctx → Expr → Expr → Bag → Prop where
  | sort : Has g (.sort u) (.sort (next u)) []
  | nat : Has g (.const "Nat") (.sort (.type 0)) []
  | var : Slot g i b a → Has g (.var i) a (charge b i)
  | pi : Has g a (.sort u) [] → Allowed b a u →
      Has ((b,a)::g) t (.sort v) [] →
      Has g (.pi k b a t) (.sort (product u v)) []
  | lam : Has g a (.sort u) [] → Allowed b a u →
      Has ((b,a)::g) t (.sort v) [] →
      Has ((b,a)::g) e t (inside b d) → safe k d →
      Has g (.lam b a e) (.pi k b a t) d
  | app : Has g f (.pi k b a t) d → Has g x a r → safe b.usage r →
      Has g (.app f x) (instantiate t x) (d ++ r)
  | perm : Has g e a d → d.Perm r → Has g e a r

inductive Well : Ctx → Prop where
  | nil : Well []
  | bind : Well g → Has g a (.sort u) [] → Allowed b a u → Well ((b,a)::g)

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

theorem Live.ren (v : Live a) : Live (rename ρ a) := by
  induction v generalizing ρ with
  | nat => exact .nat
  | fn _ ih => exact .fn ih

theorem Live.sub (v : Live a) : Live (subst σ a) := by
  induction v generalizing σ with
  | nat => exact .nat
  | fn _ ih => exact .fn ih

theorem Allowed.ren (p : Allowed b a u) : Allowed b (rename ρ a) u := by
  refine ⟨p.basic, fun l n => ?_, fun l => ⟨(p.repr l).1, (p.repr l).2.ren⟩⟩
  cases p.copy l n <;> constructor

theorem Allowed.sub (p : Allowed b a u) : Allowed b (subst σ a) u := by
  refine ⟨p.basic, fun l n => ?_, fun l => ⟨(p.repr l).1, (p.repr l).2.sub⟩⟩
  cases p.copy l n <;> constructor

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

theorem rename_open (ρ : Ren) (t x : Expr) :
    rename ρ (instantiate t x) = instantiate (rename (upRen ρ) t) (rename ρ x) := by
  unfold instantiate
  rw [rename_subst, subst_rename]
  congr 1
  funext i
  cases i <;> rfl

theorem Has.ren (q : Has g e a d) (p : RenOK g h ρ) :
    Has h (rename ρ e) (rename ρ a) (d.map ρ) := by
  induction q generalizing h ρ with
  | sort => exact .sort
  | nat => exact .nat
  | var s =>
    have r := Has.var (p s)
    simp only [charge] at r ⊢
    split <;> simp_all [rename]
  | pi _ ok _ ia it => exact .pi (ia p) ok.ren (it p.lift)
  | lam _ ok _ _ cap ia it ie =>
    refine .lam (ia p) ok.ren (it p.lift) ?_ (fun l => by simp [cap l])
    have r := ie p.lift
    simp only [inside, List.map_append, List.map_map, charge] at r ⊢
    split at r <;> simp only [*, ite_true, ite_false] <;> exact r
  | app _ _ arg f x =>
    rw [rename_open, List.map_append]
    exact .app (f p) (x p) (fun l => by simp [arg l])
  | perm _ w ih => exact .perm (ih p) (w.map ρ)

-- m gives the demands of the substitution images for linear slots.
-- An unrestricted slot has zero charge and thus requires an empty demand.
def SubOK (g h : Ctx) (σ : Sub) (m : Nat → Bag) :=
  ∀ {i b a}, Slot g i b a → Has h (σ i) (subst σ a) ((charge b i).flatMap m)

def extend (m : Nat → Bag) : Nat → Bag
  | 0 => [0]
  | i+1 => (m i).map Nat.succ

theorem SubOK.lift (p : SubOK g h σ m) :
    SubOK ((b,a)::g) ((b,subst σ a)::h) (upSub σ) (extend m) := by
  intro i c t q
  cases q with
  | here =>
    rw [subst_rename]
    have r := Has.var (Slot.here (g := h) (a := subst σ a) (b := b))
    rw [rename_subst] at r
    simp only [charge] at r ⊢
    split at r <;> simp only [*, ite_true, ite_false] <;> exact r
  | there s =>
    have wk : RenOK h ((b,subst σ a)::h) Nat.succ := fun v => .there v
    have r := (p s).ren wk
    rw [rename_subst] at r
    rw [subst_rename]
    simp only [charge] at r ⊢
    split at r <;> simp only [*, ite_true, ite_false, List.flatMap_singleton] at r ⊢ <;> exact r

theorem extend_inside (b : Binder) (d : Bag) (m : Nat → Bag) :
    (inside b d).flatMap (extend m) = inside b (d.flatMap m) := by
  simp only [inside, List.flatMap_append, List.flatMap_map, List.map_flatMap, charge]
  split <;> rfl

theorem Has.sub (q : Has g e a d) (p : SubOK g h σ m) :
    Has h (subst σ e) (subst σ a) (d.flatMap m) := by
  induction q generalizing h σ m with
  | sort => exact .sort
  | nat => exact .nat
  | var s => exact p s
  | pi _ ok _ ia it => exact .pi (ia p) ok.sub (it p.lift)
  | lam _ ok _ _ cap ia it ie =>
    have r := ie p.lift
    rw [extend_inside] at r
    exact .lam (ia p) ok.sub (it p.lift) r (fun l => by simp [cap l])
  | app _ _ arg f x =>
    rw [subst_instantiate, List.flatMap_append]
    exact .app (f p) (x p) (fun l => by simp [arg l])
  | perm _ w ih => exact .perm (ih p) (w.flatMap_right m)

def replace (r : Bag) : Nat → Bag
  | 0 => r
  | i+1 => [i]

variable {x t : Expr} {r : Bag} {k : Usage}

theorem plug (v : Has g x a r) (s : safe b.usage r) :
    SubOK ((b,a)::g) g (single x) (replace r) := by
  intro i c z q
  cases q with
  | here =>
    rw [show subst (single x) (rename Nat.succ a) = a from instantiate_shift a x]
    unfold charge
    split
    · simpa [single, replace] using v
    · have hr := s (by cases hb : b.usage <;> simp_all)
      subst r
      exact v
  | @there _ j c z _ l =>
    rw [show subst (single x) (rename Nat.succ z) = z from instantiate_shift z x]
    have w := Has.var l
    simp only [charge] at w ⊢
    split at w <;> simp only [*, ite_true, ite_false] <;> exact w

theorem beta (body : Has ((b,a)::g) e t (inside b d))
    (v : Has g x a r) (s : safe b.usage r) :
    Has g (instantiate e x) (instantiate t x) (d ++ r) := by
  have w := body.sub (plug v s)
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
  case app s f _ v _ =>
    obtain ⟨rfl,rfl,_,w,body,p⟩ := invertLam f
    exact (beta body v s).perm (p.append_right _)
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

namespace Examples
def lin : Binder := ⟨.exist,.linear,{}⟩
def live : Binder := ⟨.exist,.unrestricted,{}⟩
def ghost : Binder := ⟨.erase,.linear,{}⟩
def idx : Binder := ⟨.erase,.unrestricted,{}⟩
def n := Expr.const "Nat"
def U := Expr.sort (.type 0)
def many := pi .unrestricted live n n
def ident := lam live n (.var 0)

theorem linOK : Allowed lin n (.type 0) :=
  ⟨rfl, by intro h; contradiction, fun _ => ⟨by decide, .nat⟩⟩
theorem liveOK : Allowed live n (.type 0) :=
  ⟨rfl, fun _ _ => .nat, fun _ => ⟨by decide, .nat⟩⟩
theorem manyOK : Allowed live many (.type 0) :=
  ⟨rfl, fun _ _ => .fn, fun _ => ⟨by decide, .fn .nat⟩⟩
theorem manyTy : Has g many U [] := Has.pi .nat liveOK .nat
theorem identity : Has g ident many [] :=
  Has.lam .nat liveOK .nat (Has.var .here) (fun _ => rfl)

-- Closed linear identity used as a type-family argument.
def L := pi .unrestricted lin n n
def idL := lam lin n (.var 0)
def fam := pi .unrestricted idx L U
def env : Ctx := [(idx,fam)]
theorem lTy : Has g L U [] := Has.pi .nat linOK .nat
theorem lOK : Allowed idx L (.type 0) :=
  ⟨rfl, fun _ _ => .fn, by intro h; contradiction⟩
theorem envOK : Well env :=
  .bind .nil (.pi lTy lOK .sort) ⟨rfl, fun _ _ => .fn, by intro h; contradiction⟩
theorem index_before : Accept env (app (lam idx L (app (.var 1) (.var 0))) idL) U := by
  have f : Has ((idx,L)::env) (.var 1) fam [] := Has.var (.there .here)
  have y : Has ((idx,L)::env) (.var 0) L [] := Has.var .here
  have body : Has ((idx,L)::env) (app (.var 1) (.var 0)) U [] :=
    Has.app f y (fun _ => rfl)
  have v : Has env idL L [] := Has.lam .nat linOK .nat (Has.var .here) (fun _ => rfl)
  have fn : Has env (lam idx L (app (.var 1) (.var 0))) fam [] :=
    Has.lam lTy lOK .sort body (fun _ => rfl)
  exact ⟨envOK, [], Has.app fn v (fun _ => rfl), .refl _⟩
theorem index_after : Accept env (app (.var 0) idL) U := accepted_beta index_before

-- A dependent codomain. A and the bound value both disappear at runtime.
def poly := lam idx U (lam ghost (.var 0) (.var 0))
def cod := pi .unrestricted ghost (.var 0) (.var 1)
theorem spec_before : Accept [] (app poly n) (pi .unrestricted ghost n n) := by
  have ok : Allowed idx U (.type 1) :=
    ⟨rfl, fun _ _ => .sort, by intro h; contradiction⟩
  have z : Allowed ghost (.var 0) (.type 0) :=
    ⟨rfl, by intro h; contradiction, by intro h; contradiction⟩
  have A : Has [(idx,U)] (.var 0) U [] := Has.var .here
  have B : Has [(ghost,.var 0),(idx,U)] (.var 1) U [] := Has.var (.there .here)
  have body : Has [(idx,U)] (lam ghost (.var 0) (.var 0)) cod [] :=
    Has.lam A z B (Has.var .here) (fun _ => rfl)
  have fn : Has [] poly (pi .unrestricted idx U cod) [] :=
    Has.lam .sort ok (.pi A z B) body (fun _ => rfl)
  exact ⟨.nil, [], Has.app fn .nat (fun _ => rfl), .refl _⟩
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
  have inner : Has G nested result [0] := Has.app make identity (fun _ => rfl)
  have ok : Allowed lin many (.type 0) :=
    ⟨rfl, by intro h; contradiction, fun _ => ⟨by decide, .fn .nat⟩⟩
  have outer : Has [] (lam lin many nested) (pi .unrestricted lin many result) [] :=
    Has.lam manyTy ok ty inner (fun _ => rfl)
  exact ⟨.nil, [], Has.app outer identity (by intro h; contradiction), .refl _⟩
theorem nested_after :
    Accept [] (app (lam live many (lam live many (lam live many ident))) ident) result :=
  accepted_beta nested_before

def resource : Ctx := [(lin,n)]
theorem use_before : Accept resource (app idL (.var 0)) n := by
  have f : Has resource idL L [] := Has.lam .nat linOK .nat (Has.var .here) (fun _ => rfl)
  have v : Has resource (.var 0) n [0] := Has.var .here
  exact ⟨.bind .nil .nat linOK, [0], Has.app f v (by intro h; contradiction), .refl _⟩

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
  have ok : Allowed idx (.var 0) .prop :=
    ⟨rfl, fun _ h => (h rfl).elim, by intro h; contradiction⟩
  exact ⟨.bind .nil .sort ⟨rfl, fun _ _ => .sort, by intro h; contradiction⟩,
    [], Has.lam p ok q (Has.var .here) (fun _ => rfl), .refl _⟩

end Examples
end Yuta.Pilot
