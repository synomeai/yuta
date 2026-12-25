import Std.Data.HashSet
import YutaGen.Prove

namespace YutaGen.Backward
open YutaLang YutaLang.Rows YutaLang.LocalProof YutaLang.Symbolic

-- Pullback along a deterministic, total suffix. The input remains
-- available in the goal, so a relation need not factor through a set.
def wp {X A B : Type} (f : A → B) (goal : X → B → Prop) :=
  fun x y => goal x (f y)

theorem weakest {X A B : Type} (f : A → B) (goal : X → B → Prop) (pre : X → A → Prop) :
    (∀ x y, pre x y → wp f goal x y) ↔
    (∀ x y z, pre x y → f y = z → goal x z) := by
  constructor
  · rintro h x y _ p rfl
    exact h x y p
  · exact fun h x y p => h x y _ p rfl

theorem composeWP {X A B C : Type} (f : A → B) (g : B → C) (goal : X → C → Prop) :
    wp (g ∘ f) goal = wp f (wp g goal) := rfl

-- Join the requested relation with the converse graph. Inverting the
-- graph of a deterministic function may yield many admissible witnesses.
theorem inverseGraph {X A B : Type} (f : A → B) (goal : X → B → Prop) (x : X) (y : A) :
    wp f goal x y ↔ ∃ z, goal x z ∧ f y = z := by
  constructor
  · exact fun h => ⟨_,h,rfl⟩
  · rintro ⟨_,h,rfl⟩
    exact h

theorem uniqueIntermediate {X A B : Type} (f : A → B) (h : Function.Injective f)
    (g : X → B) (x : X) {y z : A}
    (hy : wp f (fun a b => b = g a) x y)
    (hz : wp f (fun a b => b = g a) x z) : y = z := by
  exact h (Eq.trans hy (Eq.symm hz))

-- Pointwise witnesses do not imply a common implementation.
theorem noSharedChoice :
    (∀ x : Bool, ∃ flip : Bool, (if flip then !x else x) = false) ∧
    ¬ (∃ flip : Bool, ∀ x : Bool, (if flip then !x else x) = false) := by
  constructor
  · intro x; exact ⟨x,by cases x <;> rfl⟩
  · rintro ⟨f,h⟩
    cases f with
    | false => have := h true; contradiction
    | true => have := h false; contradiction

-- An atom refers to the values at two positions before the suffix.
inductive Formula where
  | top
  | le (i j : Nat)
  | both (a b : Formula)
  | either (a b : Formula)
  deriving BEq, Inhabited

def Formula.eval (x : Nat → Nat) : Formula → Prop
  | .top => True
  | .le i j => x i ≤ x j
  | .both a b => a.eval x ∧ b.eval x
  | .either a b => a.eval x ∨ b.eval x

def atom (i j : Nat) := if i = j then Formula.top else Formula.le i j

def conj : Formula → Formula → Formula
  | .top,b => b
  | a,.top => a
  | a,b => .both a b

def disj : Formula → Formula → Formula
  | .top,_ | _,.top => .top
  | a,b => .either a b

@[simp] theorem atomEval (x : Nat → Nat) (i j : Nat) :
    (atom i j).eval x ↔ x i ≤ x j := by
  unfold atom
  split <;> simp_all [Formula.eval]

@[simp] theorem conjEval (x : Nat → Nat) (p q : Formula) :
    (conj p q).eval x ↔ p.eval x ∧ q.eval x := by
  cases p <;> cases q <;> simp [conj,Formula.eval]

@[simp] theorem disjEval (x : Nat → Nat) (p q : Formula) :
    (disj p q).eval x ↔ p.eval x ∨ q.eval x := by
  cases p <;> cases q <;> simp [disj,Formula.eval]

def beforeLeft (a b i j : Nat) : Formula :=
  if i == a then disj (atom a j) (atom b j)
  else if i == b then conj (atom a j) (atom b j)
  else atom i j

def beforePair (a b i j : Nat) : Formula :=
  if i == j then .top
  else if j == a then conj (beforeLeft a b i a) (beforeLeft a b i b)
  else if j == b then disj (beforeLeft a b i a) (beforeLeft a b i b)
  else beforeLeft a b i j

def pull (a b : Nat) : Formula → Formula
  | .top => .top
  | .le i j => beforePair a b i j
  | .both p q => conj (pull a b p) (pull a b q)
  | .either p q => disj (pull a b p) (pull a b q)

theorem leftEval (x : Nat → Nat) (a b i j : Nat) :
    (beforeLeft a b i j).eval x ↔ exchange x a b i ≤ x j := by
  unfold beforeLeft exchange
  repeat' split
  all_goals simp only [disjEval,conjEval,atomEval] <;> omega

theorem pairEval (x : Nat → Nat) (a b i j : Nat) :
    (beforePair a b i j).eval x ↔ exchange x a b i ≤ exchange x a b j := by
  by_cases h : i = j
  · subst j; simp [beforePair,Formula.eval]
  simp only [beforePair,beq_iff_eq,h,ite_false]
  conv => rhs; rhs; unfold exchange
  simp only [beq_iff_eq]
  repeat' split
  all_goals simp only [disjEval,conjEval,leftEval] <;> omega

theorem pullExact (x : Nat → Nat) (a b : Nat) (p : Formula) :
    (pull a b p).eval x ↔ p.eval (exchange x a b) := by
  induction p <;> simp [pull,Formula.eval,pairEval, *]

theorem suffixExact (x : Nat → Nat) (ops : List (Nat × Nat)) (p : Formula) :
    (ops.foldr (fun op goal => pull op.1 op.2 goal) p).eval x ↔
      p.eval (ops.foldl (fun v op => exchange v op.1 op.2) x) := by
  induction ops generalizing x with
  | nil => rfl
  | cons op ops ih => rw [List.foldr_cons,List.foldl_cons,pullExact,ih]

def Formula.text : Formula → String
  | .top => "true"
  | .le i j => s!"x{i} <= x{j}"
  | .both p q => "(" ++ p.text ++ " and " ++ q.text ++ ")"
  | .either p q => "(" ++ p.text ++ " or " ++ q.text ++ ")"

def Formula.size : Formula → Nat
  | .top | .le .. => 1
  | .both a b | .either a b => 1 + a.size + b.size

structure Requirement where
  law : String
  relation : Clause
  uses : List (String × Nat)

inductive Need where
  | equations (rs : List Requirement)
  | order (p : Formula) (keep : Bool)

structure State where
  ty : Node
  need : Need
  suffix : List String

def start (t : Task) : State :=
  let need := match t.goal with
    | .equations gs => Need.equations (gs.map fun g =>
        ⟨g.law,⟨g.input,g.output,g.vars⟩,[]⟩)
    | .order _ _ claims =>
      let p := claims.foldr (fun (_,c) q => match c with
        | .le i j => conj (atom i j) q
        | .permutation => q) .top
      .order p (claims.any (·.2 == .permutation))
  ⟨t.sig.output,need,[]⟩

-- Multiple inverse branches are alternatives, NOT simultaneous equations.
-- Joining with the converse preserves the caller's original input.
def back (t : Task) (state : State) (s : Signature) : E State := do
  unless s.output == state.ty do throw s!"{s.fn}: incompatible suffix"
  let rules := rulesFor t s.fn
  let need ← match state.need,t.goal with
    | .equations rs,.equations _ => do
      if rs.length * rules.length > 65536 then throw "unresolved: inverse pair budget"
      let avoid := t.sig.fn :: t.project.source.families.flatMap Rows.Family.names
      let mut out := #[]
      for r in rs do
        for g in rules, i in [:rules.length] do
          if let some c ← join avoid r.relation ⟨g.output,g.input,g.vars⟩ then
            if out.size >= 4096 then throw "unresolved: inverse clause budget"
            out := out.push (⟨r.law,c,(g.law,i)::r.uses⟩ : Requirement)
      pure (Need.equations out.toList)
    | .order p keep,.order n enum _ => do
      unless s.input == s.output && rules.all permutes do
        throw s!"{s.fn}: unresolved local permutation lemma"
      let some (i,j) := Prove.recognize n enum rules
        | throw s!"{s.fn}: missing comparator lemma"
      let q := pull i j p
      if q.size > 2048 then throw "unresolved: formula budget"
      pure (Need.order q keep)
    | _,_ => throw "wrong requirement sort"
  return ⟨s.input,need,s.fn::state.suffix⟩

def describe (t : Task) (s : State) : String := Id.run do
  let header := showNode t.sig.input ++ " -> " ++ showNode s.ty ++ "\n"
  match s.need with
  | .order p keep =>
    return header ++ (if keep then "permutation and " else "") ++ p.text
  | .equations rs =>
    if rs.isEmpty then return header ++ "empty relation"
    return header ++ String.intercalate "\n" (rs.map fun r =>
      r.law ++ ": " ++ showNode r.relation.lhs ++ " -> " ++ showNode r.relation.rhs)

def retreat (t : Task) (chain : List String) : E State := do
  let mut current := start t
  for name in chain.reverse do
    let some sig := t.lib.signatures.find? (·.fn == name) | throw s!"unknown operation {name}"
    current ← back t current sig
  return current

-- An intermediate relation may be a genuine choice. Export equations
-- only if the ENTIRE relation passes the total disjoint partition check.
def intermediate (t : Task) (state : State) : E String := do
  let .equations rs := state.need | throw "order predicates are not constructor equations"
  let avoid := t.project.source.families.flatMap Rows.Family.names ++ t.lib.signatures.map (·.fn)
  let src ← emitSpec ⟨t.owner,t.lib.types,[],[]⟩ t.sig.input state.ty (rs.map (·.relation)) avoid
  let s ← Laws.readSpec src
  let [sig] := s.sigs | throw "missing intermediate operation"
  let gs ← Laws.goals s
  (Laws.coverage s sig gs t.project.source.families).mapError fun e =>
    s!"not a total disjoint equation partition: {e}; inspect alternatives with need"
  return src

private def close (t : Task) (s : State) : E (String × String) := do
  unless s.ty == t.sig.input && !s.suffix.isEmpty do throw "missing prefix"
  match s.need with
  | .order .top _ => Prove.generate t s.suffix
  | .order .. => throw "unresolved inequalities"
  | .equations rs =>
    let paths := rs.filter (fun r => r.relation.lhs == r.relation.rhs)
    if paths.isEmpty then throw "no identity paths"
    let mut proof := "Proof Backward : Spec." ++ t.owner ++ " for Impl.Linked {\n"
    for r in paths do
      proof := proof ++ "  fn " ++ r.law ++ " {\n    on " ++ showNode r.relation.lhs ++ ";\n"
      for (law,i) in r.uses do
        proof := proof ++ s!"    use {law}({i});\n"
      proof := proof ++ "  }\n"
    -- The recipient independently checks total, disjoint coverage. One
    -- good path (or one compatible intermediate) is never enough.
    Prove.issue t s.suffix (proof ++ "}\n")

def discover (t : Task) (fixed : List String) : E (String × String) := do
  let seed ← retreat t fixed
  let mut frontier := [seed]
  let mut seen : Std.HashSet String := {}
  let mut why := "no applicable local law"
  let mut attempts := 0
  for depth in [:11] do
    let mut next := #[]
    for s in frontier do
      if !s.suffix.isEmpty && s.ty == t.sig.input then
        match close t s with
        | .ok result => return result
        | .error e => why := e
      if depth < 10 then
        for sig in t.lib.signatures do
          if sig.output != s.ty then continue
          attempts := attempts+1
          if attempts > 4096 then throw "unresolved: backward search budget"
          match back t s sig with
          | .error e => why := e
          | .ok prev =>
            if let .equations [] := prev.need then continue
            let key := describe t prev
            if !seen.contains key then
              seen := seen.insert key
              next := next.push prev
    if next.isEmpty then break
    frontier := next.toList
  throw s!"unresolved backward search: {why}"

def cli (mode : String) (args : List String) : IO UInt32 := do
  let target::spec::impl::proof::rest := args |
    IO.eprintln "usage: yuta-gen need|need-spec|backward TARGET SPEC IMPL PROOF [OUT for backward] [SUFFIX ...]"; return 2
  try
    let task ← load target spec impl proof
    let t ← match task with
      | .ok t => pure t
      | .error e => IO.eprintln e; return 1
    if mode != "backward" then
      let result := (retreat t rest).bind fun s =>
        if mode == "need-spec" then intermediate t s else .ok (describe t s ++ "\n")
      match result with
      | .ok text => IO.print text; return 0
      | .error e => IO.eprintln e; return 1
    let dir::chain := rest | IO.eprintln "missing output directory"; return 2
    let dst := System.FilePath.mk dir
    if ← dst.pathExists then IO.eprintln "output directory already exists"; return 1
    match discover t chain with
    | .error e => IO.eprintln e; return 1
    | .ok (code,cert) =>
      IO.FS.createDir dst
      IO.FS.writeFile (dst / "Impl.yuta") code
      IO.FS.writeFile (dst / "Proof.yuta") cert
      IO.println s!"backward derivation checked: {dst}"
      return 0
  catch e =>
    IO.eprintln e
    return 1

end YutaGen.Backward
