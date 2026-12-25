import YutaCore.Family

/- One open family argument, with a telescope of ordinary captures.
   A dependent motive is tabulated by constructor. Its rows are scoped
   over the declared fields, captures and formal result indices. -/
namespace YutaCore.Case
open YutaUsage
open Family

variable {p m n : Nat} {t : Table}

structure Scope (n m : Nat) where
  size : Nat
  ctx : Ctx size
  input : Sub n size
  outer : Ren m size

-- Insert captures between parameters and fields. Reindex every later
-- field type under its predecessors, including erased fields.
def extend (g : Fields p m) : {n : Nat} → Fields p n → Scope n m
  | _, .base => ⟨m,g.ctx,Term.var ∘ g.embedding,id⟩
  | _, .snoc f b a =>
    let s := extend g f
    ⟨s.size+1,.bind s.ctx b (sub s.input a),under s.input,Fin.succ ∘ s.outer⟩

theorem outer_mode (g : Fields p m) (f : Fields p n) (i : Fin m) :
    modes (extend g f).ctx ((extend g f).outer i) = modes g.ctx i := by
  induction f with
  | base => rfl
  | snoc f b a ih => exact ih

structure Header (t : Table) where
  family : Key t
  count : Nat
  captures : Fields (decl family).parameters count

abbrev Slot (h : Header t) := Fin (decl h.family).constructors.length
variable (h : Header t)
abbrev tag (j : Slot h) : Tag t := ⟨h.family,j⟩
def scope (j : Slot h) := extend h.captures (tag h j).ctor.fields
abbrev Row (j : Slot h) := Term (scope h j).size
abbrev Motive := (j : Slot h) → Term ((decl h.family).indices + (scope h j).size)

def indices (j : Slot h) := sub (scope h j).input ∘ (tag h j).ctor.result

-- Index aliases are determined by the declaration, never by the branch author.
def expected (M : Motive h) (j : Slot h) : Row h j :=
  sub (Fin.addCases (indices h j) Term.var) (M j)

structure Arm (M : Motive h) (j : Slot h) where
  body : Row h j
  plan : Plan (scope h j).size
  checked : Accepted (scope h j).ctx body (expected h M j) plan

structure Elim (M : Motive h) where
  mode : Mode
  executable : mode = .pass .linear
  arm : (j : Slot h) → Arm h M j

variable {h} {M : Motive h}

def demand (e : Elim h M) (j : Slot h) : Demand h.count :=
  (e.arm j).plan.demand ∘ (scope h j).outer

-- Each path uses the tag once; the tag is a separate input and is
-- unavailable inside branches. Only the selected branch uses captures.
theorem pathBudget (e : Elim h M) (j : Slot h) :
    Fits e.mode 1 ∧ Budget h.captures.ctx (demand e j) := by
  constructor
  · rw [e.executable]; decide
  · intro i
    have w := (e.arm j).checked.budget ((scope h j).outer i)
    unfold scope at w
    rw [outer_mode] at w
    exact w

theorem silent (e : Elim h M) (j : Slot h) (i : Fin h.count)
    (off : (modes h.captures.ctx i).live = false) :
    (e.arm j).plan.reads ((scope h j).outer i) = false := by
  apply (e.arm j).checked.silent
  unfold scope
  rw [outer_mode]; exact off

-- Iota only fires on an introduced tag, never on the open argument.
def iota (e : Elim h M) (j : Slot h) (s : Sub (scope h j).size n) :=
  sub s (e.arm j).body

theorem iota_subst (e : Elim h M) (j : Slot h) (s : Sub (scope h j).size n)
    (u : Sub n m) :
    sub u (iota e j s) = iota e j (sub u ∘ s) := sub_sub _ _ _

-- Critical pair for this eliminator: ordinary parallel reduction inside
-- the chosen row and arguments commutes with selecting the row.
theorem iota_join (e : Elim h M) (j : Slot h) {s u : Sub (scope h j).size n}
    {b : Row h j} {v : Term n} (row : Par (e.arm j).body b)
    (args : ∀ i, Par (s i) (u i)) (after : Path (iota e j s) v) :
    Join v (sub u b) := confluence after (row.subst args).path

def pick (hi : Bool) (x y : Q) : Q :=
  if hi then (if rank x ≤ rank y then y else x)
  else (if rank x ≤ rank y then x else y)

theorem pickMono (h : Bool) (a b c d : Q) (x : rank a ≤ rank c) (y : rank b ≤ rank d) :
    rank (pick h a b) ≤ rank (pick h c d) := by
  cases h <;> simp only [pick, Bool.false_eq_true, ↓reduceIte] <;> split <;> split <;> omega

def joinD (hi : Bool) (x y : D) : D :=
  ⟨fun i => pick hi (x.get i) (y.get i),
   fun i j e => pickMono hi _ _ _ _ (x.ordered i j e) (y.ordered i j e)⟩

private theorem low (x y z : Q) :
    rank z ≤ rank (pick false x y) ↔ rank z ≤ rank x ∧ rank z ≤ rank y := by
  simp [pick]; split <;> omega

private theorem high (x y z : Q) :
    rank (pick true x y) ≤ rank z ↔ rank x ≤ rank z ∧ rank y ≤ rank z := by
  simp [pick]; split <;> omega

def merge (a b : Bounds n) : Bounds n where
  lo i := joinD false (a.lo i) (b.lo i)
  hi i := joinD true (a.hi i) (b.hi i)
  ordered := by
    intro i c
    have z := a.ordered i c
    change rank (pick false _ _) ≤ rank (pick true _ _)
    simp only [pick,Bool.false_eq_true,↓reduceIte]
    split <;> split <;> omega

theorem merge_fits (a b : Bounds n) (g : Ctx n) :
    (merge a b).fits g ↔ a.fits g ∧ b.fits g := by
  unfold Bounds.fits Below
  simp only [merge,joinD,low,high,forall_and]
  exact and_and_and_comm

private def hull (e : Elim h M) (first : Slot h) : List (Slot h) → Bounds h.count
  | [] => .point (demand e first)
  | j::js => merge (.point (demand e j)) (hull e first js)

private theorem hull_fits (e : Elim h M) (first : Slot h) (js : List (Slot h)) :
    (hull e first js).fits h.captures.ctx ↔
      Budget h.captures.ctx (demand e first) ∧ ∀ j ∈ js, Budget h.captures.ctx (demand e j) := by
  induction js with
  | nil => simp [hull,Bounds.point_iff]
  | cons j js ih =>
    simp only [hull,merge_fits,Bounds.point_iff,ih,List.forall_mem_cons]
    exact and_left_comm

def firstSlot (h : Header t) : Slot h :=
  ⟨0,List.length_pos_iff.mpr (t.checked h.family).inhabitedTags⟩

def bounds (e : Elim h M) :=
  hull e (firstSlot h) (List.finRange (decl h.family).constructors.length)

theorem bounds_iff (e : Elim h M) :
    (bounds e).fits h.captures.ctx ↔ ∀ j, Budget h.captures.ctx (demand e j) := by
  rw [bounds,hull_fits]
  exact ⟨fun w j => w.2 j (List.mem_finRange j),fun w => ⟨w _,fun j _ => w j⟩⟩

theorem bounds_safe (e : Elim h M) : (bounds e).fits h.captures.ctx :=
  (bounds_iff e).mpr fun j => (pathBudget e j).2

-- Conversion for an exposed case redex and its ordinary reducts.
-- The branch table and the substitution are independent of typing.
-- An unknown tag has no iota step. Branches not selected can reduce too.
inductive Redex (h : Header t) (n : Nat) where
  | ready (j : Slot h) (rows : (i : Slot h) → Row h i) (args : Sub (scope h j).size n)
  | term (v : Term n)

def contract : Redex h n → Term n
  | .ready j rows args => sub args (rows j)
  | .term v => v

inductive Reduce : Redex h n → Redex h n → Prop where
  | refl : Reduce a a
  | trans : Reduce a b → Reduce b c → Reduce a c
  | ordinary : Path a b → Reduce (.term a) (.term b)
  | select : Reduce (.ready j rows args) (.term (sub args (rows j)))
  | congr {j : Slot h} {r s : (i : Slot h) → Row h i} {a b : Sub (scope h j).size n} :
      (∀ i, Par (r i) (s i)) → (∀ i, Par (a i) (b i)) →
      Reduce (.ready j r a) (.ready j s b)

theorem Reduce.project {x y : Redex h n} (p : Reduce x y) :
    Path (contract x) (contract y) := by
  induction p with
  | refl => exact .refl
  | trans _ _ l r => exact .trans l r
  | ordinary w => exact w
  | select => exact .refl
  | congr w u => exact ((w _).subst u).path

theorem contract_step (x : Redex h n) : Reduce x (.term (contract x)) := by
  cases x with
  | term => exact .refl
  | ready => exact .select

theorem confluent {x y z : Redex h n} (a : Reduce x y) (b : Reduce x z) :
    ∃ u, Reduce y u ∧ Reduce z u := by
  obtain ⟨v,l,r⟩ := confluence a.project b.project
  exact ⟨.term v,.trans (contract_step y) (.ordinary l),.trans (contract_step z) (.ordinary r)⟩

end YutaCore.Case
