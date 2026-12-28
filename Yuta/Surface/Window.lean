import Yuta.Window
import Yuta.Surface.Versions
import Yuta.Surface.Print

/-! Proposals only. The window is a list of visible questions with one state slot.
A question about a successor can itself be an old field. -/
namespace Surface

def name (x : String) : Syn := .name {} x []
def call (x : String) (xs : List Syn) : Syn := if xs.isEmpty then name x else .call {} (name x) xs

/-- A term as the pattern that it is the picture of. -/
partial def isPattern : Syn → Option Pat
  | .name p x [] => some (if isUpper x then .ctor p x [] else .var p x)
  | .call p (.name _ x []) xs => if isUpper x then (xs.mapM isPattern).map (.ctor p x) else none
  | .tuple p (.mk _ _ "" (some a)) b => do return .tuple p (← isPattern a) (← isPattern b)
  | _ => none

/-- Replace what `f` answers for, in a term without binders. -/
partial def swap (f : Syn → Option Syn) (e : Syn) : Option Syn :=
  match f e with
  | some t => some t
  | none => match e with
    | .name .. => some e
    | .call p g xs => return .call p g (← xs.mapM (swap f))
    | .cases p x "" arms => do
      guard (arms.all fun (pat,_) => pat.binds.isEmpty)
      return .cases p (← swap f x) "" (← arms.mapM fun (pat,b) => do return (pat,← swap f b))
    | .tuple p (.mk q u "" (some a)) b => return .tuple p (.mk q u "" (some (← swap f a))) (← swap f b)
    | _ => none

/-- The names of parameters where a body is made for them: a parameter without
one gets one that nothing else has. -/
def givenNames (used : List String) (ps : List Param) : List String :=
  let used := used ++ ps.map Param.name
  (ps.foldl (fun (xs,i) p => if p.name != "" then (xs ++ [p.name],i) else
    let i := ((List.range (used.length+1)).find? fun j => !used.contains s!"a{i+j}").getD 0 + i
    (xs ++ [s!"a{i}"],i+1)) ([],0)).1

namespace Window

structure Input where
  spec : Module
  state : String
  data : List DataDecl
  ops : List FnDecl
  laws : List FnDecl

def input (all : List Module) : Option Input := do
  let [s] := all | none
  guard (s.role == .spec)
  let ds := s.items.filterMap fun | .data d => some d | _ => none
  let [x] := ds.filter (·.ctors.isNone) | none
  guard (x.info && x.indices.isEmpty && x.tparams.isEmpty)
  let fs := s.items.filterMap fun | .fn f => if f.body.isNone then some f else none | _ => none
  guard (fs.all fun f => (f.params.filter fun p => p.ty.any (·.text == x.name)).length ≤ 1)
  return ⟨s,x.name,ds,fs.filter (!·.law),fs.filter (·.law)⟩

def ty (p : Param) := (p.ty.map Syn.text).getD ""
def result (d : FnDecl) := (d.out.map Syn.text).getD ""
def app (f : String) (xs : List String) :=
  if xs.isEmpty then f else f ++ "(" ++ ", ".intercalate xs ++ ")"

-- Enumerate a finite constructor tree, bounding intermediate products
-- before allocating them. The fuel rules out recursive types.
private def enumerate (i : Input) : Nat → String → Option (List String)
  | 0, _ => none
  | n+1, t => do
    let d ← i.data.find? (·.name == t)
    guard (d.indices.isEmpty && d.tparams.isEmpty)
    let cs ← d.ctors
    guard (!cs.isEmpty)
    let mut values := []
    for c in cs do
      let mut rows := [[]]
      for q in c.fields.reverse do
        let vs ← enumerate i n (ty q)
        guard (vs.length * rows.length ≤ 256)
        rows := vs.flatMap fun v => rows.map (v::·)
      guard (values.length + rows.length ≤ 256)
      values := values ++ rows.map (app c.name)
    return values

def Input.values (i : Input) := enumerate i i.data.length

def casesOn (x : String) (arms : List (String × String)) :=
  "match " ++ x ++ " { " ++ String.join (arms.map fun (p,b) => p ++ " => " ++ b ++ "; ") ++ "}"

def define (f : FnDecl) (body : String) :=
  (if f.law then "law " else "fn ") ++ app f.name (f.params.map Param.name) ++ " { " ++ body ++ " }\n"

structure Proposal where
  source : String
  notes : List String := []
  fixed : List String := []

def Input.propose (i : Input) (ctors : String) (impl proof : List String) (notes : List String := []) : Proposal :=
  let s := i.spec.name
  let body := "Impl Found" ++ s ++ " : " ++ s ++ " { data " ++ i.state ++ " { " ++ ctors ++ " }\n" ++ String.join impl ++ "}\n"
  let shown := "Proof Shown" ++ s ++ " : " ++ s ++ "(Found" ++ s ++ ") {\n" ++ String.join proof ++ "}"
  ⟨body ++ (if proof.isEmpty then "" else shown),notes,[]⟩

def unpack : Syn → Option (String × List Syn)
  | .name _ x [] => some (x,[])
  | .call _ (.name _ x []) xs => some (x,xs)
  | _ => none

private def slot := ":state"
def put (q : Syn) (s : Syn) := q |>
  swap fun | .name _ x [] => if x == slot then some s else none | _ => none

def head : Syn → String
  | .name _ x _ | .call _ (.name _ x _) _ => x
  | _ => ""

def Input.stateParam (i : Input) (p : Param) := p.ty.any (head · == i.state)

structure Field where
  q : Syn
  out : Syn
  position : Nat

-- From inside to outside, strip the innermost operation. Include the
-- whole path on a closed start, even when two starts have the same tuple.
private partial def path (i : Input) (e : Syn) : List String :=
  match unpack e with
  | some (f,[s]) =>
    if i.ops.any (fun d => d.name == f && result d == i.state && ty (d.params.headD default) == i.state)
    then f :: path i s else []
  | _ => []

private partial def terms : Syn → List Syn
  | .same _ a b => terms a ++ terms b
  | e@(.call _ _ xs) => e :: xs.flatMap terms
  | _ => []

def questions (i : Input) (obs : List FnDecl) : Option (List Field) := do
  let mut fields := []
  for o in obs do
    let pos ← o.params.findIdx? i.stateParam
    let out ← o.out
    let mut rows := [[]]
    for k in (o.params.eraseIdx pos).reverse do
      let vs ← i.values (ty k)
      guard (vs.length * rows.length ≤ 4096)
      rows := vs.flatMap fun x => rows.map (name x::·)
    let mut paths := [[]]
    for l in i.laws do
      for e in (l.out.toList ++ l.params.filterMap Param.ty).flatMap terms do
        let some (f,xs) := unpack e | continue
        let some s := xs[pos]? | continue
        if f != o.name then continue
        let ps := path i s
        let closed := !(s.refs []).any fun x => l.params.any fun p => p.name == x && ty p == i.state
        for n in List.range (ps.length + (if closed then 1 else 0)) do
          unless paths.contains (ps.take n) do paths := paths ++ [ps.take n]
    for ps in paths do
      let s := ps.foldr (fun f x => call f [x]) (name slot)
      for row in rows do fields := fields ++ [Field.mk (call o.name (row.insertIdx pos s)) out pos]
  return fields

private partial def bindArgs (vars : List String) (a b : Syn) : Option (List (String × Syn)) := do
  let (f,xs) ← unpack a
  if vars.contains f && xs.isEmpty then return [(f,b)]
  let (g,ys) ← unpack b
  guard (f == g && xs.length == ys.length)
  return (← (xs.zip ys).mapM fun (x,y) => bindArgs vars x y).flatten

private def readCell (i : Input) (fields : List Field) (f : FnDecl) (w : Field) : Option Syn := do
  let args := f.params.map (name ·.name)
  let target ← put w.q (call f.name args)
  let old := f.params.find? i.stateParam
  let read := fun (e : Syn) => do
    let p ← old
    let j ← fields.findIdx? fun v => (put v.q (name p.name)).any (·.text == e.text)
    return name s!"w{j}"
  if let some v := read target then return v
  i.laws.findSome? fun l => do
    let .same _ lhs rhs ← l.out | none
    [(lhs,rhs),(rhs,lhs)].findSome? fun (a,b) => do
      let env ← bindArgs (l.params.map Param.name) a target
      guard (env.length == l.params.length && (env.map Prod.fst).eraseDups.length == env.length)
      let rhs ← swap (fun | .name _ x [] => env.lookup x | _ => none) b
      let body ← swap read rhs
      guard (!old.any fun p => (body.refs []).contains p.name)
      guard (!(body.refs []).contains f.name)
      return body

/-- Shared by complete tables and partially known implementations. -/
def definition (i : Input) (fields : List Field) (ctor : String) (d : FnDecl) : Option FnDecl := do
  let xs := givenNames (i.spec.items.map Item.name) d.params
  let f := {d with params := List.zipWith (fun (p : Param) x => Param.mk p.pos p.usage x p.ty) d.params xs}
  let body ← if f.out.any (head · == i.state) then do
      pure (call ctor (← WindowModel.readTable (readCell i fields f) fields))
    else do
      let pos ← f.params.findIdx? i.stateParam
      let lookup : List Syn → Option Syn := fun args => do
        let q := call f.name (args.insertIdx pos (name slot))
        let j ← fields.findIdx? (fun (v : Field) => v.q.text == q.text)
        return name s!"w{j}"
      let rec project (ps : List Param) (args : List Syn) : Option Syn := do
        match ps with
        | [] => lookup args.reverse
        | k::ks =>
          let arms ← (← i.values (ty k)).mapM fun c => do
            return (Pat.ctor {} c [],← project ks (name c::args))
          return Syn.cases {} (name k.name) "" arms
      project (f.params.eraseIdx pos) []
  let body : Syn := match f.params.find? i.stateParam with
    | none => body
    | some p => .cases {} (name p.name) "" [(.ctor {} ctor (fields.zipIdx.map fun (_,j) => .var {} s!"w{j}"),body)]
  return {d with params := xs.map (.mk d.pos none · none), out := none, body}

def outside (all : List Module) : String := Id.run do
  let [s] := all | return "requires a single Spec"
  let ds := s.items.filterMap fun | .data d => some d | _ => none
  let hidden := (ds.filter (·.ctors.isNone)).map DataDecl.name
  let fs := s.items.filterMap fun | .fn f => some f | _ => none
  let laws := fs.filter (·.law)
  for l in laws do
    let vars := l.params.filter fun p => hidden.contains (ty p)
    if vars.length > 1 then return s!"{l.name} quantifies over multiple hidden values"
    for e in l.out.toList ++ l.params.filterMap Param.ty do
      let .same _ a b := e | continue
      for t in [a,b] do
        if let some (f,_) := unpack t then
          if vars.any (·.name == f) || fs.any (fun d => d.name == f && hidden.contains (result d)) then
            return s!"{l.name} equates hidden states"
    let used := (Item.fn l).refs
    for f in fs.filter (!·.law) do
      if used.contains f.name && (f.params.filter (fun p => hidden.contains (ty p))).length > 1 then
        return s!"{l.name} uses {f.name}, which takes multiple states"
    for d in ds do
      if d.ctors.isNone && !d.indices.isEmpty && used.contains d.name then
        return s!"{l.name} uses hidden indexed relation {d.name}"
      if (d.ctors.getD []).any (fun c => c.fields.any (ty · == d.name)) &&
          (used.contains d.name || fs.any fun f => used.contains f.name && result f == d.name) then
        return s!"{l.name} uses recursive visible type {d.name}"
  for f in fs.filter (!·.law) do
    if (f.params.filter (fun p => hidden.contains (ty p))).length > 1 then return s!"{f.name} takes multiple states"
  if hidden.length != 1 then return s!"requires one hidden type, found {hidden.length}"
  return "hidden type must be non-indexed data"

end Window
end Surface
