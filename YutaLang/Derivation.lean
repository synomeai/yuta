import YutaLang.Equation

namespace YutaLang.Laws
open Rows

structure Goal where
  law : String
  fn : String
  input : Node
  output : Node
  vars : List String

partial def replace (fromTerm toTerm : Node) (t : Node) : Node :=
  if t == fromTerm then toTerm else
  match t with
  | .call x xs => .call x (xs.map (replace fromTerm toTerm))

end YutaLang.Laws

/- One bounded traversal for inferred and explicit constructor equations.
   An explicit step also constrains the binding mode of every reached leaf. -/
namespace YutaLang.Derivation
open Rows Laws

def specialize (g : Goal) (x name : String) : Goal :=
  let sub := replace (.call x []) (.call name [])
  {g with input := sub g.input, output := sub g.output, vars := g.vars.erase x}

-- Evidence about the actual bounded algorithm. A successful visit supplies
-- all children of a requested split, not a single successful path.
inductive Checked (op : Equation.Op) (whole : Bool) : Goal → Prop where
  | leaf (g : Goal) (fuel rest out) :
      (op g.input).run fuel = (.ok (out,whole),rest) →
      (out == g.output) = true → Checked op whole g
  | split (g : Goal) (fuel rest x k) :
      (op g.input).run fuel = (.error (.need x k),rest) →
      x ∈ g.vars → k.root.ctors.isEmpty = false →
      k.root.decl.shape.rows.all List.isEmpty = true →
      (∀ name ∈ k.root.ctors, Checked op whole (specialize g x name)) →
      Checked op whole g

inductive Valid (op : Equation.Op) : Goal → Prop where
  | leaf (g : Goal) (fuel rest out mode) :
      (op g.input).run fuel = (.ok (out,mode),rest) →
      (out == g.output) = true → Valid op g
  | split (g : Goal) (fuel rest x k) :
      (op g.input).run fuel = (.error (.need x k),rest) →
      x ∈ g.vars → k.root.ctors.isEmpty = false →
      k.root.decl.shape.rows.all List.isEmpty = true →
      (∀ name ∈ k.root.ctors, Valid op (specialize g x name)) → Valid op g

inductive Cause where
  | mismatch
  | inspect (variableName : String) (ty : Key)
  | budget (message : String)

structure Pending where
  goal : Goal
  cause : Cause
  actual : Option Node := none

def Pending.reason (h : Pending) : String :=
  match h.cause with
  | .mismatch => if h.goal.vars.isEmpty then "ground mismatch" else "symbolic mismatch"
  | .inspect x k => s!"need constructor or induction for {x} : {k.label}"
  | .budget msg => msg

def Pending.message (h : Pending) : String :=
  match h.cause with
  | .mismatch => "symbolic result violates law"
  | .inspect .. => "unresolved: " ++ h.reason
  | .budget msg => msg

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

def blocked (op : Equation.Op) (g : Goal) (cause : Cause) (out : Option Node := none) :
    Part op g := ⟨{pending := [⟨g,cause,out⟩]},by simp,by simp⟩

def visit (op : Equation.Op) : Nat → (g : Goal) → Work (Part op g)
  | 0,g => pure (blocked op g (.budget "unresolved: no progress in replay"))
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
      return blocked op g .mismatch (some out)
    | (.error (.failed msg),_) => throw msg
    | (.error (.exhausted msg),rest) =>
      set (rest,left)
      return blocked op g (.budget msg)
    | (.error (.need x k),rest) =>
      set (rest,left)
      if mem : x ∈ g.vars then
        if ok : (!k.root.ctors.isEmpty && k.root.decl.shape.rows.all List.isEmpty) = true then
          unless k.root.ctors.length ≤ left do return blocked op g (.budget "unresolved: replay split budget exhausted")
          set (rest,left-k.root.ctors.length)
          let r ← gather (fun c => Valid op (specialize g x c))
            (fun c b => Checked op b (specialize g x c))
            (fun c => visit op n (specialize g x c)) k.root.ctors
          have v : k.root.ctors.isEmpty = false ∧ k.root.decl.shape.rows.all List.isEmpty = true := by
            simpa only [Bool.and_eq_true, Bool.not_eq_true'] using ok
          return ⟨{r.log with splits := r.log.splits+1},
            fun clear => .split g fuel rest x k h mem v.1 v.2 (r.done clear),
            fun b clear same => .split g fuel rest x k h mem v.1 v.2 (r.uniform b clear same)⟩
        return blocked op g (.inspect x k)
      throw s!"unexpected symbol {x}"

def derive (op : Equation.Op) (g : Goal) : E (Part op g) := do
  return (← (visit op (g.vars.length+1) g).run (65536,4096)).1

def requireMode {op g} (r : Part op g) (whole : Bool) : E (PLift (Checked op whole g)) := do
  if h : r.log.pending = [] then
    if same : ∀ m ∈ r.log.modes, m = whole then
      return ⟨r.uniform whole h same⟩
    throw "wrong evidence for linear binding"
  else throw (r.log.pending.head h).message

-- No mode supplied: all leaves still have to justify the public result.
def infer {op g} (r : Part op g) : PLift (Valid op g) ⊕ {xs : List Pending // xs ≠ []} :=
  if h : r.log.pending = [] then .inl ⟨r.done h⟩ else .inr ⟨_,h⟩

end YutaLang.Derivation
