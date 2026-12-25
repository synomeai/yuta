import research.UKModel.Equations
import research.UKModel.Instances
import YutaLang.Equation
import YutaLang.InductionTerm
import Lean.Data.Json
import YutaLang.Symbolic

/- Structural induction for order-preserving folds and constructor equations. -/
namespace YutaLang.Induction
open Rows Std.Internal.Parsec Std.Internal.Parsec.String

inductive Observation where
  | preserves (payload : Node)
  | equals (target : Node) (binder : String) (index : Node)

structure Law where
  owner : String
  fn : String
  dom : Node
  cod : Node
  observation : Observation
  orders : List (Node × Node)

private def lawP : Parser Law := do
  let owner ← header
  kw "law"
  let fn ← nameP
  sym ":"
  let dom ← nodeP
  sym "=>"
  let cod ← nodeP
  let observation ← (do
    kw "preserves"
    pure (Observation.preserves (← nodeP))) <|> (do
    kw "equals"
    let target ← nodeP
    kw "where"
    let binder ← nameP
    sym ":"
    pure (Observation.equals target binder (← nodeP)))
  sym "{"
  let orders ← many (do
    let pat ← nodeP
    sym "=>"
    let out ← nodeP
    sym ";"
    pure (pat,out))
  sym "}"
  sym "}"
  return ⟨owner,fn,dom,cod,observation,orders.toList⟩

private def proofP (f : File) (law : Law) : Parser (List Node) := do
  kw "Proof"
  let _ ← nameP
  sym ":"
  kw "Spec"
  sym "."
  kw f.spec
  kw "for"
  kw "Impl"
  sym "."
  kw f.impl
  sym "{"
  kw "fn"
  kw law.fn
  sym "{"
  let steps ← many (kw "induct" *> nodeP <* sym ";")
  sym "}"
  sym "}"
  return steps.toList

private abbrev Orders := List (String × List Nat)

private def ordersFor (a b payload : Key) (law : Law) : E Orders := do
  let mut result := []
  let names := a.root.ctors ++ b.root.ctors
  unique "constructor" names
  unless names.length == law.orders.length do throw "incomplete observer"
  for k in [a,b] do
    for j in List.finRange k.root.decl.shape.rows.length do
      let some name := k.root.ctors[j.val]? | throw "missing constructor"
      let some (.call _ xs,.call "word" ys) := law.orders.find? (fun
        | (.call x _,_) => x == name) | throw s!"missing word for {name}"
      let fields ← k.fields j
      unless fields.all (fun t => t == payload || t == a) do
        throw s!"unsupported field in {name}"
      let vars ← xs.mapM fun
        | .call v [] => pure v
        | _ => throw "expected a field name"
      unique "observer variable" vars
      let ids ← ys.mapM fun
        | .call v [] => pure (vars.idxOf v)
        | _ => throw "expected a word of fields"
      unless vars.length == fields.length && ids.mergeSort == List.range fields.length do
        throw s!"{name}: word must use each field exactly once"
      result := (name,ids)::result
  return result

private def word (orders : Orders) : Nat → Node → E (List String)
  | 0,_ => throw "observer depth exhausted"
  | n+1,.call name xs => do
    if name.startsWith "#" && xs.isEmpty then return [name]
    let some ids := orders.lookup name | throw s!"unknown observer constructor {name}"
    unless ids.length == xs.length do throw "word arity"
    return (← ids.mapM fun i => do
      let some x := xs[i]? | throw "field index"
      word orders n x).flatten

open YutaRun.Direct UK25

def marker : YutaRun.Direct.Field → Node
  | .child => .call "ih" []
  | .param => .call "field" []

-- Runtime trees of one declaration. Parameters may satisfy any invariant P.
-- Only direct children participate in the recursive premise.
inductive Built (id : String) (d : Decl) (P : View → Prop) : View → Prop where
  | make (j : Tag d) (xs : List View)
      (arity : xs.length = (row d j).length)
      (payload : ∀ x, (.param,x) ∈ (row d j).zip xs → P x)
      (kids : ∀ x, (.child,x) ∈ (row d j).zip xs → Built id d P x) :
      Built id d P (.node id j xs)

-- The very same marker vector used by the certificate parser justifies
-- structural induction over Built. The motive can depend on the value.
theorem markedInduction {id : String} {d : Decl} {P : View → Prop} (M : View → Prop)
    (step : ∀ (j : Tag d) (xs : List View), Built id d P (.node id j xs) →
      (∀ x, (Node.call "ih" [],x) ∈ ((row d j).map marker).zip xs → M x) →
      M (.node id j xs)) {v : View} (hv : Built id d P v) : M v := by
  induction hv with
  | make j xs len payload kids ih =>
    apply step j xs (.make j xs len payload kids)
    intro x hx
    rw [List.zip_map_left] at hx
    obtain ⟨⟨kind,y⟩,mem,eq⟩ := List.mem_map.mp hx
    cases kind with
    | param => simp [marker] at eq
    | child =>
      have hy : y = x := congrArg Prod.snd eq
      subst y
      exact ih x mem

-- Both observers instantiate this motive. Each IH is restricted to the
-- direct child marked by the declaration, independently of the observations.
theorem observed {id : String} {d : Decl} {P : View → Prop} {W : Type}
    (L R : View → W) (E : W → W → Prop)
    (step : ∀ (j : Tag d) (xs : List View), Built id d P (.node id j xs) →
      (∀ x, (Node.call "ih" [],x) ∈ ((row d j).map marker).zip xs → E (L x) (R x)) →
      E (L (.node id j xs)) (R (.node id j xs))) {v : View} (hv : Built id d P v) :
    E (L v) (R v) :=
  markedInduction (fun x => E (L x) (R x)) step hv

private def checkMarkers (a : Key) (j : YutaRun.Direct.Tag a.root.decl)
    (steps : List Node) : E String := do
  let some name := a.root.ctors[j.val]? | throw "missing input constructor"
  let some (.call _ markers) := steps.find? (fun | .call x _ => x == name)
    | throw s!"missing induction case {name}"
  let fields := YutaRun.Direct.row a.root.decl j
  let expected := fields.map marker
  unless markers == expected do throw s!"{name}: ih required exactly at recursive fields"
  return name

-- For each direct child, its input word equals the word of its fold
-- result by IH. Split that result over every constructor of the codomain.
private def patterns (a b : Key) (j : YutaRun.Direct.Tag a.root.decl)
    (name : String) : E (List Node) := do
  let fields := YutaRun.Direct.row a.root.decl j
  let mut args : List (List Node) := [[]]
  for (field,i) in fields.zipIdx do
    if field == .child then
      let choices ← (List.finRange b.root.decl.shape.rows.length).mapM fun k => do
        let some tag := b.root.ctors[k.val]? | throw "missing result constructor"
        let xs ← b.fields k
        return Node.call tag (xs.zipIdx.map fun (_,r) => .call s!"#{i}.{r}" [])
      if choices.isEmpty || args.length * choices.length > 4096 then throw "induction split budget"
      args := args.flatMap fun xs => choices.map fun t => xs ++ [t]
    else
      args := args.map fun xs => xs ++ [.call s!"#{i}" []]
  return args.map (Node.call name)

-- Keep a proof about the actual open replay. A variable may stand for
-- a word of any length, including the empty word.
private def Valid (op : Equation.Verified) (orders : Orders) (input : Node) : Prop :=
  ∃ out rest lhs rhs,
    (op.val input).run 65536 = (.ok (out,false),rest) ∧
    (∀ σ, (op.val (Equation.instantiate σ input)).run 65536 =
      (.ok (Equation.instantiate σ out,false),rest)) ∧
    word orders 256 input = .ok lhs ∧ word orders 256 out = .ok rhs ∧
    ∀ (α : Type) (σ : String → List α), lhs.flatMap σ = rhs.flatMap σ

-- Preserve local evidence with its operation, independently of the abstract
-- eliminator term. A successful slot check alone cannot close a branch.
inductive Witness where
  | order (op : Equation.Verified) (orders : List (String × List Nat)) (input : Node)
      (proof : Valid op orders input)
  | equality (op : Equation.Verified) (input expected : Node) (rest : Nat)
      (proof : ∀ σ, (op.val (Equation.instantiate σ input)).run 65536 =
        (.ok (Equation.instantiate σ expected,false),rest))

private def checkClause (op : Equation.Verified) (orders : Orders) (input : Node) :
    E (PLift (Valid op orders input)) := do
  match hr : (op.val input).run 65536 with
  | (.ok (out,false),rest) =>
    match hl : word orders 256 input, ho : word orders 256 out with
    | .error e,_ | _,.error e => throw e
    | .ok lhs,.ok rhs =>
      if h : lhs = rhs then
        return ⟨out,rest,lhs,rhs,hr,Equation.replayInstance op hr,hl,ho,fun _ σ => congrArg (List.flatMap σ) h⟩
      else throw s!"order mismatch: expected {lhs}, got {rhs}"
  | (.ok (_,true),_) => throw "whole input unavailable under induction"
  | (.error (.need x k),_) => throw s!"unresolved inspection of {x} : {k.label}"
  | (.error (.failed e),_) | (.error (.exhausted e),_) => throw e

-- A successful comparison provides a propositional equality of open trees.
-- In particular, any simultaneous substitution preserves that equality.
private def equalNodes : (xs ys : List Node) → Option (PLift (xs = ys))
  | [], [] => some ⟨rfl⟩
  | .call x a :: xs, .call y b :: ys => do
    if h : x = y then
      let ⟨p⟩ ← equalNodes a b
      let ⟨q⟩ ← equalNodes xs ys
      return ⟨by rw [h,p,q]⟩
    else none
  | _, _ => none
termination_by xs _ => sizeOf xs
decreasing_by all_goals simp <;> omega

-- The observer maps a closed recursive family to an index. An observer
-- variable denotes the child's index, never the child's runtime value.
private def equalityCase (op : Equation.Verified) (law : Law) (name : String)
    (arity : Nat) (index : Key) (binder : String) (target : Node)
    (ctors : List String) : E Witness := do
  let some (.call _ args,rhs) := law.orders.find? (fun | (.call tag _,_) => tag == name)
    | throw "missing observer case"
  unless args.length == arity do throw "observer arity"
  let vars ← args.mapM fun
    | .call x [] => pure x
    | _ => throw "expected an observer variable"
  unique "observer variable" vars
  unless vars.all (fun x => !ctors.contains x) do throw "observer shadows constructor"
  checkConstructorExpr (vars.map (·,index)) index rhs
  let env := vars.zipIdx.map fun (x,i) => (x,Node.call s!"#child{i}" [])
  let result := fun v => Symbolic.subst [(binder,v)] target
  let input := Node.call name (env.map fun (_,v) => result v)
  let expected := result (Symbolic.subst env rhs)
  match hr : (op.val input).run 65536 with
  | (.ok (out,false),rest) =>
    let some ⟨h⟩ := equalNodes [out] [expected]
      | throw s!"equality mismatch: expected {Symbolic.showNode expected}, got {Symbolic.showNode out}"
    have eq := (List.cons.inj h).1
    return .equality op input expected rest (by rw [← eq]; exact Equation.replayInstance op hr)
  | (.ok (_,true),_) => throw "whole input unavailable under induction"
  | (.error (.need x k),_) => throw s!"unresolved inspection of {x} : {k.label}"
  | (.error (.failed e),_) | (.error (.exhausted e),_) => throw e

structure Pending where
  branch : String
  reason : String
  marks : List Node
  hole : InductionTerm.Hole
  dom : Key
  cod : Key
  resume : Node → E (List Witness)

inductive Outcome where
  | done (message : String) (term : InductionTerm.Certificate) (silent : InductionTerm.Erased term)
      (evidence : List Witness)
  | pending (goals : List Pending)

-- Lower an observer into ordinary folds. A word is represented by
-- prefixing an arbitrary tail, so composition needs no append axiom.
section
open UK2 UK2.Expr UKModel.Lower
open UK2.Bridge (ty)
private def observer (d : UK2.Env) (input : Key) (out : UK2.Expr)
    (branch : Nat → List UK2.Expr → UK2.E UK2.Expr) : UK2.E UK2.Expr := do
  let k := input.label
  let f ← family d k
  let m := lam .many .index (ty input) out
  let arms ← (← obligations d [] k .recurse m).zipIdx.mapM fun (ob,j) => do
    return ob.scope.abstractBody (← branch j ob.scope.slots)
  return lam .once lin (ty input) (elim k (Selection.recurse.routes f) m arms (.var 0))

private def wordObserver (d : UK2.Env) (src payload : Key) (orders : Orders)
    (recFn : Option UK2.Expr) : UK2.E UK2.Expr := do
  let seq := fam "$word" []
  observer d src (pi .once lin seq seq) fun j slots => do
    let some name := src.root.ctors[j]? | throw "constructor"
    let some is := orders.lookup name | throw "order"
    let some tag := (List.finRange src.root.decl.shape.rows.length)[j]? | throw "tag"
    let fields ← src.fields tag
    let mut r := UK2.Expr.var 0
    for i in is.reverse do
      let some (v,k) := (slots.zip fields)[i]? | throw "slot"
      let x := lift 1 v
      r := if k == payload then intro "$word" 1 [x,r]
        else app (if let some read := recFn then app read x else x) r
    return lam .once lin seq r

private def certifyLaw (law : Law) (cs : List Construction) (a b : Key)
    (fs : List Rows.Family) : UK2.E Unit := do
  let (table,_) ← UK2.Bridge.translate cs
  let fn := expanded table.env (.global law.fn)
  let d := table.env
  match law.observation with
  | .equals target binder index =>
    let k ← key law.owner fs index
    let read ← observer d a (ty k) fun j slots => do
      let some tag := a.root.ctors[j]? | throw "tag"
      let some (.call _ args,rhs) := law.orders.find? (fun | (.call n _,_) => tag == n)
        | throw "observer"
      let vs ← args.mapM fun | .call x _ => pure (x,k)
      return subst slots (← UK35.Pipeline.encode vs 256 k rhs)
    let expected ← UK35.Pipeline.encode [(binder,k)] 256 b target
    let w ← World.eqFor {d} (ty b)
    let some (_,eq) := w.equalities.head? | throw "equality"
    let lawTy := pi .once lin (ty a) (fam eq [app fn (.var 0),subst [app read (.var 0)] expected])
    discard <| inductionEq {w with goals := [(law.fn,lawTy)]} law.fn
  | .preserves x =>
    let payload ← key law.owner fs x
    let orders ← ordersFor a b payload law
    let seq := fam "$word" []
    let d ← declare d "$word" ⟨[],[⟨[],[]⟩,⟨[.stored ⟨lin,ty payload⟩,.child lin []],[]⟩]⟩
    let left ← wordObserver d a payload orders none
    let right ← wordObserver d b payload orders (some left)
    let w ← World.eqFor {d} (pi .once lin seq seq)
    let some (_,eq) := w.equalities.head? | throw "equality"
    let f ← family d b.label
    let rows := f.rows.zipIdx.map fun (row,j) =>
      let n := row.fields.length
      let v := intro b.label j ((List.range n).reverse.map UK2.Expr.var)
      let evidence := fam eq [app left (.var n),app right v]
      let fields := row.fields.map fun t => Field.stored (.index (t.binding b.label).ty)
      Row.mk (.stored (.index (ty a))::fields ++ [.stored ⟨lin,evidence⟩]) [.var (n+1),lift 1 v]
    let d ← declare w.d "$graph" ⟨[ty a,ty b],rows⟩
    let lawTy := pi .once lin (ty a) (fam "$graph" [.var 0,app fn (.var 0)])
    discard <| indexedInduction {w with d,goals := [(law.fn,lawTy)]} law.fn
end

def inspect (spec src cert : String) (partialProof : Bool := false) : E Outcome := do
  let law ← (ws *> lawP <* eof).run spec
  let f ← parseRows src
  unless law.owner == f.spec do throw "wrong specification"
  let steps ← (ws *> proofP f law <* eof).run cert
  let project ← elaborate 256 f
  let cs := project.constructions
  let a ← key f.spec project.families law.dom
  let b ← key f.spec project.families law.cod
  unless a.root.envelope.isNone && a.root.decl.shape.rows.any (·.contains .child) do
    throw "expected a recursive family"
  let ctors := project.families.flatMap (·.ctors)
  let check : Equation.Verified → YutaRun.Direct.Tag a.root.decl → String → E (List Witness) ←
    match law.observation with
    | .preserves ty => do
      let payload ← key f.spec project.families ty
      unless a.arg == some payload.root && payload.arg.isNone && a != payload && b != payload do
        throw "wrong payload"
      let orders ← ordersFor a b payload law
      pure fun op j name => do
        let inputs ← patterns a b j name
        inputs.mapM fun t => do
          let p ← checkClause op orders t
          return .order op orders t p.down
    | .equals target binder ty => do
      unless a.arg.isNone && a.root.decl.shape.rows.any List.isEmpty do
        throw "expected a closed recursive family with a base case"
      unless law.orders.length == a.root.ctors.length do throw "wrong observer case count"
      if ctors.contains binder then throw "index shadows constructor"
      let index ← key f.spec project.families ty
      checkConstructorExpr [(binder,index)] b target
      pure fun op j name => do
        let fields := YutaRun.Direct.row a.root.decl j
        unless fields.all (· == .child) do throw "expected recursive fields only"
        return [← equalityCase op law name fields.length index binder target ctors]
  if partialProof then
    let tags := steps.map fun | .call tag _ => tag
    unique "induction case" tags
    unless tags.all a.root.ctors.contains do throw "unknown induction case"
  else
    unless steps.length == a.root.ctors.length do throw "wrong induction case count"
  let mut env : Equation.Library := []
  for c in cs do
    let deps ← c.dependencies.mapM fun name => do
      let some op := env.lookup name | throw "missing checked dependency"
      return (name,op)
    if c.name == law.fn then
      unless c.dom == a && c.cod == b do throw "wrong fold signature"
      let shape := InductionTerm.scheme a.root.decl.shape.rows
      let mut goals := []
      let mut evidence := []
      let mut hypotheses := 0
      for j in List.finRange a.root.decl.shape.rows.length do
        let clause ← Equation.checkedClause c (Equation.forget deps) j.val
        let op : Equation.Verified := ⟨clause.val,clause.property (Equation.readyLib deps)⟩
        let fields := YutaRun.Direct.row a.root.decl j
        let some tag := a.root.ctors[j.val]? | throw "missing input constructor"
        let attemptCase := checkMarkers a j steps >>= check op j
        match attemptCase with
        | .ok proofs =>
          hypotheses := hypotheses + fields.count .child
          evidence := proofs.reverse ++ evidence
        | .error reason =>
          unless partialProof do throw s!"{c.name}/{tag}: {reason}"
          let hole ← InductionTerm.branchHole shape j.val
          let resume := fun candidate => checkMarkers a j [candidate] >>= check op j
          goals := Pending.mk tag reason (fields.map marker) hole a b resume :: goals
      unless goals.isEmpty do return .pending goals.reverse
      certifyLaw law cs a b project.families
      let term ← InductionTerm.certify shape
      let silent ← InductionTerm.erase term
      return .done s!"verified {law.owner}.{law.fn}: recursive fields = {hypotheses}, symbolic cases = {evidence.length}" term silent evidence.reverse
    let dep ← Equation.checkedDerive c (Equation.forget deps)
    env := (c.name,⟨dep.val,dep.property (Equation.readyLib deps)⟩)::env
  throw "unknown fold"

def verify (spec src cert : String) : E String := do
  match ← inspect spec src cert with
  | .done msg _ _ _ => return msg
  | .pending _ => throw "unresolved induction goals"

private def Pending.json (p : Pending) : Lean.Json :=
  Lean.Json.mkObj [("branch",Lean.toJson p.branch),("reason",Lean.toJson p.reason),
    ("domain",Lean.toJson p.dom.label),("codomain",Lean.toJson p.cod.label),
    ("required",Lean.toJson (Symbolic.showNode (.call p.branch p.marks))),
    ("scope",Lean.toJson p.hole.names),("expected",Lean.toJson (reprStr p.hole.request.expected))]

-- Synthesis proposes only constructor markers. A candidate has to solve
-- its scoped request and the complete text goes through ordinary verification.
def generate (spec src : String) : E String := do
  let law ← (ws *> lawP <* eof).run spec
  let f ← parseRows src
  let start := "Proof Generated : Spec." ++ f.spec ++ " for Impl." ++ f.impl ++
    " {\n  fn " ++ law.fn ++ " {\n"
  let stop := "  }\n}"
  let .pending ps ← inspect spec src (start ++ stop) true | throw "expected obligations"
  let lines ← ps.mapM fun p => do
    let node := Node.call p.branch p.marks
    let .ok _ := p.resume node | throw s!"{law.fn}/{p.branch}: automatic replay failed"
    return "    induct " ++ Symbolic.showNode node ++ ";\n"
  let cert := start ++ String.join lines ++ stop
  discard <| verify spec src cert
  return cert

structure Memo where
  spec : String
  src : String
  cert : String
  valid : generate spec src = .ok cert

def cached (s i : String) (old : Option Memo) : E Memo := do
  if let some m := old then
    if s == m.spec && i == m.src then return m
  match h : generate s i with
  | .error e => throw e
  | .ok c => return ⟨s,i,c,h⟩

theorem cached_eq (s i : String) (old : Option Memo) :
    (cached s i old).map Memo.cert = generate s i := by
  cases old with
  | none => simp [cached]; split <;> rename_i h <;> exact h.symm
  | some m =>
    by_cases a : s = m.spec ∧ i = m.src
    · simp [cached,a.1,a.2,m.valid] <;> rfl
    · simp [cached,a]; split <;> rename_i h <;> exact h.symm

def cli (args : List String) : IO UInt32 := do
  if let ["--auto",s,i] := args then
    try
      match generate (← IO.FS.readFile s) (← IO.FS.readFile i) with
      | .ok cert => IO.println cert; return 0
      | .error e => IO.eprintln e; return 1
    catch e =>
      IO.eprintln e
      return 1
  let goals := args.head? == some "--goals"
  let [s,i,p] := if goals then args.drop 1 else args
    | IO.eprintln "usage: yuta induct [--goals] SPEC SOURCE PROOF"; return 2
  try
    match inspect (← IO.FS.readFile s) (← IO.FS.readFile i) (← IO.FS.readFile p) goals with
    | .ok (.done msg _ _ _) =>
      IO.println (if goals then "[]" else msg)
      return 0
    | .ok (.pending ps) =>
      IO.println (Lean.toJson (ps.map Pending.json)).compress
      return 1
    | .error e => IO.eprintln e; return 1
  catch e =>
    IO.eprintln e
    return 1
end YutaLang.Induction
