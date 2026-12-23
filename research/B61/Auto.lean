import research.B61.Replay

/- Experiment only. An equation is observed at the public value boundary.
   Keep real binding modes at leaves. No caller-supplied choice of modes. -/
namespace B61.Auto
open YutaLang YutaLang.Rows YutaLang.Laws B61.Check

inductive Valid (op : Equation.Op) : Goal → Prop where
  | leaf (g : Goal) (fuel rest out mode) :
      (op g.input).run fuel = (.ok (out,mode),rest) →
      (out == g.output) = true → Valid op g
  | split (g : Goal) (fuel rest x k) :
      (op g.input).run fuel = (.error (.need x k),rest) →
      x ∈ g.vars → k.root.ctors.isEmpty = false →
      k.root.decl.shape.rows.all List.isEmpty = true →
      (∀ name ∈ k.root.ctors, Valid op (specialize g x name)) → Valid op g

theorem forget {op b g} (h : Checked op b g) : Valid op g := by
  induction h with
  | leaf g fuel rest out run eq => exact .leaf g fuel rest out b run eq
  | split g fuel rest x k run mem ne enum _ ih =>
    exact .split g fuel rest x k run mem ne enum ih

structure Pending where
  goal : Goal
  reason : String
  actual : Option Node := none

structure Log where
  modes : List Bool := []
  pending : List Pending := []
  splits : Nat := 0

def Log.merge (a b : Log) : Log :=
  ⟨a.modes ++ b.modes, a.pending ++ b.pending, a.splits + b.splits⟩

-- A completed log certifies the value judgment, and if uniform, also
-- the previous judgment with one explicit binding mode.
structure Report (P : Prop) (Q : Bool → Prop) where
  log : Log
  done : log.pending = [] → P
  uniform : ∀ b, log.pending = [] → (∀ m ∈ log.modes, m = b) → Q b

abbrev Part (op : Equation.Op) (g : Goal) := Report (Valid op g) (fun b => Checked op b g)
abbrev Work := StateT (Nat × Nat) YutaLang.E

private def gather (P : String → Prop) (Q : String → Bool → Prop)
    (f : ∀ x, Work (Report (P x) (Q x))) :
    (xs : List String) → Work (Report (∀ x ∈ xs, P x) (fun b => ∀ x ∈ xs, Q x b))
  | [] => pure ⟨{},by simp,by simp⟩
  | x::xs => do
    let a ← f x
    let r ← gather P Q f xs
    return ⟨a.log.merge r.log,by
      intro h
      simp only [Log.merge,List.append_eq_nil_iff] at h
      exact List.forall_mem_cons.mpr ⟨a.done h.1,r.done h.2⟩,by
      intro b h same
      simp only [Log.merge,List.append_eq_nil_iff] at h
      exact List.forall_mem_cons.mpr
        ⟨a.uniform b h.1 (fun m hm => same m (List.mem_append_left _ hm)),
         r.uniform b h.2 (fun m hm => same m (List.mem_append_right _ hm))⟩⟩

def blocked (op : Equation.Op) (g : Goal) (msg : String) (out : Option Node := none) :
    Part op g := ⟨{pending := [⟨g,msg,out⟩]},by simp,by simp⟩

def visit (op : Equation.Op) : Nat → (g : Goal) → Work (Part op g)
  | 0,g => pure (blocked op g "depth")
  | n+1,g => do
    let (fuel,left) ← get
    match h : (op g.input).run fuel with
    | (.ok (out,b),rest) =>
      set (rest,left)
      if eq : (out == g.output) = true then
        return ⟨{modes := [b]},fun _ => .leaf g fuel rest out b h eq,by
          intro m _ same
          have he : b = m := same b (by simp)
          subst m
          exact .leaf g fuel rest out h eq⟩
      return blocked op g (if g.vars.isEmpty then "ground mismatch" else "symbolic mismatch") (some out)
    | (.error (.failed msg),rest) =>
      set (rest,left)
      return blocked op g msg
    | (.error (.need x k),rest) =>
      set (rest,left)
      if mem : x ∈ g.vars then
        if ok : (!k.root.ctors.isEmpty && k.root.decl.shape.rows.all List.isEmpty) = true then
          unless k.root.ctors.length ≤ left do return blocked op g "split budget"
          set (rest,left-k.root.ctors.length)
          let r ← gather (fun c => Valid op (specialize g x c))
            (fun c b => Checked op b (specialize g x c))
            (fun c => visit op n (specialize g x c)) k.root.ctors
          have v : k.root.ctors.isEmpty = false ∧ k.root.decl.shape.rows.all List.isEmpty = true := by
            simpa only [Bool.and_eq_true, Bool.not_eq_true'] using ok
          return ⟨{r.log with splits := r.log.splits+1},
            fun clear => .split g fuel rest x k h mem v.1 v.2 (r.done clear),
            fun b clear same => .split g fuel rest x k h mem v.1 v.2 (r.uniform b clear same)⟩
        return blocked op g s!"need constructor or induction for {x} : {k.label}"
      throw s!"unexpected symbol {x}"

theorem complete {op g} (r : Part op g) (h : r.log.pending = []) : Valid op g :=
  r.done h

theorem legacy {op g} (r : Part op g) (h : r.log.pending = []) (b : Bool)
    (m : ∀ x ∈ r.log.modes, x = b) : Checked op b g :=
  r.uniform b h m

-- Transport the value observation, allowing a different mode and cost at
-- each leaf. More substantial re-partitioning requires fresh replay.
def Matches (p q : Equation.Op) : Prop :=
  (∀ input fuel out b rest, (p input).run fuel = (.ok (out,b),rest) →
    ∃ fuel' b' rest', (q input).run fuel' = (.ok (out,b'),rest')) ∧
  (∀ input fuel x k rest, (p input).run fuel = (.error (.need x k),rest) →
    ∃ fuel' rest', (q input).run fuel' = (.error (.need x k),rest'))

theorem changeBinding {p q g} (sim : Matches p q) (h : Valid p g) : Valid q g := by
  induction h with
  | leaf g fuel rest out b ev eq =>
    obtain ⟨f,b',r,hr⟩ := sim.1 _ _ _ _ _ ev
    exact .leaf g f r out b' hr eq
  | split g fuel rest x k ev mem ne enum _ ih =>
    obtain ⟨f,r,hr⟩ := sim.2 _ _ _ _ _ ev
    exact .split g f r x k hr mem ne enum ih

-- Exactly when forgetting details can retain a requested guarantee on
-- realizable runs. The factoring predicate need not be decidable.
def Stable (seen : X → Y) (req : X → Prop) :=
  ∀ a b, seen a = seen b → (req a ↔ req b)

theorem factors (seen : X → Y) (req : X → Prop) :
    Stable seen req ↔ ∃ law : Y → Prop, ∀ x, req x ↔ law (seen x) := by
  constructor
  · intro ok
    refine ⟨fun y => ∃ x, seen x = y ∧ req x, fun x => ⟨fun hx => ⟨x,rfl,hx⟩,?_⟩⟩
    rintro ⟨z,h,hz⟩
    exact (ok z x h).mp hz
  · rintro ⟨law,h⟩ a b same
    rw [h a,h b,same]

structure Run where
  value : Nat
  whole : Bool
  before : Nat
  after : Nat
  allocations : Nat

theorem identityHidden : ¬ Stable (fun r : Run => (r.value,r.whole))
    (fun r => r.before = r.after) := by
  intro h
  exact Nat.zero_ne_one ((h ⟨7,true,0,0,0⟩ ⟨7,true,0,1,1⟩ rfl).mp rfl)

theorem costHidden : ¬ Stable (fun r : Run => (r.value,r.whole,r.before,r.after))
    (fun r => r.allocations = 0) := by
  intro h
  exact Nat.one_ne_zero ((h ⟨7,true,0,0,0⟩ ⟨7,true,0,0,1⟩ rfl).mp rfl)

end B61.Auto
