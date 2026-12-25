import YutaCore.Bounds

/- Closed, non-recursive family introductions. Term is the language of
   field types and arguments. No name for the family being checked exists
   there. A tag has meaning only relative to its sealed table. -/
namespace YutaCore.Family
open YutaUsage

def params : (p : Nat) → Ctx p
  | 0 => .nil
  | p+1 => .bind (params p) .index (.univ 0)

inductive Fields (p : Nat) : Nat → Type where
  | base : Fields p p
  | snoc : Fields p n → Mode → Term n → Fields p (n+1)

variable {p n m k : Nat}

def Fields.ctx : {n : Nat} → Fields p n → Ctx n
  | _, .base => params p
  | _, .snoc f b a => .bind f.ctx b a

def Fields.embedding : {n : Nat} → Fields p n → Ren p n
  | _, .base => id
  | _, .snoc f _ _ => Fin.succ ∘ f.embedding

def Fields.Small : {n : Nat} → Fields p n → Prop
  | _, .base => True
  | _, .snoc f _ a => f.Small ∧ AtType f.ctx a (.univ 0)

structure Constructor (p k : Nat) where
  arity : Nat
  fields : Fields p arity
  result : Fin k → Term arity

structure Decl where
  parameters : Nat
  indices : Nat
  domain : Fin indices → Term parameters
  constructors : List (Constructor parameters indices)

structure Formed (d : Decl) (c : Constructor d.parameters d.indices) : Prop where
  small : c.fields.Small
  context : WellFormed c.fields.ctx
  valid : ValidCtx c.fields.ctx
  result : ∀ i, HasType c.fields.ctx (c.result i) (ren c.fields.embedding (d.domain i))
  permitted : ∀ i, Valid (c.result i)

structure Closed (d : Decl) : Prop where
  inhabitedTags : d.constructors ≠ []
  small : ∀ i, AtType (params d.parameters) (d.domain i) (.univ 0)
  valid : ∀ i, Valid (d.domain i)
  checked : ∀ j : Fin d.constructors.length, Formed d (d.constructors.get j)

structure Table where
  entries : List Decl
  checked : ∀ i : Fin entries.length, Closed (entries.get i)

-- The table is a parameter of every type and introduction.
abbrev Key (t : Table) := Fin t.entries.length
def decl {t : Table} (i : Key t) := t.entries.get i
structure Tag (t : Table) where
  family : Key t
  slot : Fin (decl family).constructors.length

variable {t : Table}
def Tag.ctor (a : Tag t) := (decl a.family).constructors.get a.slot
theorem Tag.formed (a : Tag t) : Formed (decl a.family) a.ctor :=
  (t.checked a.family).checked a.slot

structure Target (t : Table) (m : Nat) where
  family : Key t
  parameter : Sub (decl family).parameters m
  index : Fin (decl family).indices → Term m

def target (a : Tag t) (s : Sub a.ctor.arity m) : Target t m :=
  ⟨a.family,s ∘ a.ctor.fields.embedding,sub s ∘ a.ctor.result⟩

def usage (a : Tag t) (r : Plan.Images a.ctor.arity m) :=
  act (Plan.columns r) (Mode.weight ∘ modes a.ctor.fields.ctx)

structure Admitted (g : Ctx m) (a : Tag t) (s : Sub a.ctor.arity m)
    (r : Plan.Images a.ctor.arity m) : Prop where
  typed : TypedSub a.ctor.fields.ctx g s
  valid : ValidCtx g
  images : ∀ i, Valid (s i)
  use : ∀ i, Uses g (modes a.ctor.fields.ctx i).consumes (s i) (r i)
  budget : (Bounds.point (usage a r)).fits g

theorem Admitted.index {g : Ctx m} {a : Tag t} {s r}
    (h : Admitted g a s r) (i : Fin (decl a.family).indices) :
    HasType g ((target a s).index i) (sub (target a s).parameter ((decl a.family).domain i)) := by
  have w := (a.formed.result i).substitute h.typed
  rw [sub_ren] at w
  exact w

theorem usage_replace (a : Tag t) (r : Plan.Images a.ctor.arity m) (z : Plan.Images m n) :
    usage a (Plan.replace z ∘ r) = act (Plan.columns z) (usage a r) := by
  unfold usage
  rw [Plan.columns_comp,compose]

-- Only the slots that survive erasure carry plans into the next phase.
def live (a : Tag t) (r : Plan.Images a.ctor.arity m) (j : Fin a.ctor.arity) :=
  if (modes a.ctor.fields.ctx j).live then some (r j) else none


private theorem lookupParam (p : Nat) (j : Fin p) : lookup (params p) j = .univ 0 := by
  induction p with
  | zero => exact Fin.elim0 j
  | succ p ih =>
    cases j using Fin.cases with
    | zero => rfl
    | succ j => change wk (lookup (params p) j) = _; rw [ih]; rfl

theorem Fields.lookup (f : Fields p n) (j : Fin p) :
    YutaCore.lookup f.ctx (f.embedding j) = .univ 0 := by
  induction f with
  | base => exact lookupParam _ j
  | snoc f b a ih =>
    change wk (YutaCore.lookup f.ctx (f.embedding j)) = _
    rw [ih]; rfl

theorem Admitted.parameter {g : Ctx m} {a : Tag t} {s r}
    (h : Admitted g a s r) (i : Fin (decl a.family).parameters) :
    HasType g ((target a s).parameter i) (.univ 0) := by
  have w := h.typed.image (a.ctor.fields.embedding i)
  rw [Fields.lookup] at w
  exact w

private theorem zeroEntry (v : Vec Q n) (j : Fin n) (e : total v = 0) : v j = 0 := by
  have h : rank (total (fun i => basis j i * v i)) ≤ rank (total v) := by
    apply sumMono
    intro i
    by_cases w : i = j
    · simp [basis,w,Rig.om]
    · simp [basis,w,Rig.zm]; exact Nat.zero_le _
  rw [select,e] at h
  generalize v j = q at *
  cases q <;> first | rfl | contradiction

theorem Admitted.silent {g : Ctx m} {a : Tag t} {s r}
    (h : Admitted g a s r) (i : Fin m) (off : (modes g i).live = false)
    {j q} (out : live a r j = some q) : q.reads i = false := by
  unfold live at out
  split at out
  next on =>
    cases out
    apply Plan.silent
    have b := h.budget.2 i 1
    change rank ((usage a r i).get 1) ≤ rank ((modes g i).weight.get 1) at b
    have z : (modes g i).weight.get 1 = 0 := by
      generalize modes g i = u at *
      cases u with
      | index => rfl
      | pass u => cases u <;> first | rfl | contradiction
    rw [z] at b
    have e : (usage a r i).get 1 = 0 := by
      generalize (usage a r i).get 1 = v at *
      cases v <;> first | rfl | contradiction
    unfold usage act at e
    rw [total_get] at e
    have y := zeroEntry _ j e
    change ((r j).demand i).get 1 * (modes a.ctor.fields.ctx j).weight.get 1 = 0 at y
    generalize modes a.ctor.fields.ctx j = u at *
    generalize ((r j).demand i).get 1 = v at *
    cases u with
    | index => contradiction
    | pass u => cases u <;> cases v <;> first | rfl | contradiction
  next => contradiction

-- Pull a supply for the joint demand back to each argument. In an
-- index position the argument's plan must already be missing.
private theorem suppliedArg {g : Ctx m} {h : Ctx n} {a : Tag t} {s r}
    (w : Admitted g a s r) {u : YutaCore.Sub m n} {z : Plan.Images m n}
    (all : Supplied h u z (usage a r)) (j : Fin a.ctor.arity) :
    Supplied h u z (r j).demand := by
  intro i nz
  apply all
  intro zero
  unfold usage act at zero
  rw [total_get] at zero
  have e := zeroEntry _ j zero
  change ((r j).demand i).get 0 * (modes a.ctor.fields.ctx j).weight.get 0 = 0 at e
  have use := w.use j
  generalize modes a.ctor.fields.ctx j = b at e use
  cases b with
  | index =>
    change Uses _ false _ _ at use
    generalize r j = q at use nz
    cases use
    exact nz rfl
  | pass b =>
    generalize ((r j).demand i).get 0 = d at e nz
    cases b <;> cases d <;> contradiction

theorem Admitted.substitute {g : Ctx m} {h : Ctx n} {a : Tag t} {s r}
    (w : Admitted g a s r) {u : YutaCore.Sub m n} {z : Plan.Images m n}
    (ty : TypedSub g h u) (v : ValidCtx h) (ok : ∀ i, Valid (u i))
    (safe : Safe g h (Plan.columns z)) (all : Supplied h u z (usage a r)) :
    Admitted h a (sub u ∘ s) (Plan.replace z ∘ r) := by
  refine ⟨w.typed.compose ty,v,fun i => validSub (w.images i) ok,
    fun i => (w.use i).substitute ty.images (endpoints.mp safe).2 (suppliedArg w all i),?_⟩
  rw [usage_replace]
  exact Bounds.safe safe _ w.budget

def Target.subst (x : Target t m) (u : YutaCore.Sub m n) : Target t n :=
  ⟨x.family,sub u ∘ x.parameter,sub u ∘ x.index⟩

theorem target_subst (a : Tag t) (s : YutaCore.Sub a.ctor.arity m) (u : YutaCore.Sub m n) :
    (target a s).subst u = target a (sub u ∘ s) := by
  have e : sub u ∘ (sub s ∘ a.ctor.result) = sub (sub u ∘ s) ∘ a.ctor.result :=
    funext fun i => sub_sub u s (a.ctor.result i)
  unfold Target.subst target
  simp only [e]
  rfl

inductive SameType : Target t m → Target t m → Prop where
  | intro {i : Key t} {x y j k} :
      (∀ a, Join (x a) (y a)) → (∀ a, Join (j a) (k a)) →
      SameType ⟨i,x,j⟩ ⟨i,y,k⟩

theorem SameType.origin {x y : Target t m} (h : SameType x y) : x.family = y.family := by
  cases h; rfl

theorem SameType.substitute {x y : Target t m} (h : SameType x y) (u : YutaCore.Sub m n) :
    SameType (x.subst u) (y.subst u) := by
  cases h with
  | intro p q => exact .intro (fun i => (p i).replace u) (fun i => (q i).replace u)

theorem Admitted.agree {g : Ctx m} {a : Tag t} {s r q}
    (x : Admitted g a s r) (y : Admitted g a s q) : r = q :=
  funext fun i => (x.use i).agree (Maps.identity g) (y.use i)

end YutaCore.Family
