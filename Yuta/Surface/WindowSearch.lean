import Yuta.Surface.Search
import Yuta.Surface.Window
import Yuta.Window

/-! Ground finite machines with unary transitions. A path starts at a law
variable or at a named start. Its operations are stored in execution order. -/
namespace Surface.Window

def check (all : List Module) (p : Proposal) : Err (Filled build all) := do
  let more ← reparse "window" p.source
  let program := (← (all ++ more).mapM fun m => reparse m.name m.text).flatten
  let checked := release (← certify build program)
  if kept : kept all more program then return {more,program,checked,kept}
  throw "window changed the input"

def propose (all : List Module) : Option (Proposal × Filled build all) := do
  let i ← input all
  let p ← direct i <|> relation i
  return (p,← (check all p).toOption)

private abbrev Word := List String
private abbrev Vector := List String
private abbrev Roots := List (String × Vector)

private inductive Atom where
  | value (v : String)
  | ask (root : String) (path : Word)

private abbrev Eqn := Atom × Atom

private structure Rule where
  law : FnDecl
  fixed : List (String × String)
  state : Option String
  premises : List (String × Eqn)
  goal : Eqn

private structure Problem where
  i : Input
  observers : List FnDecl
  actions : List String
  starts : List FnDecl
  values : List String
  rules : List Rule
  window : List Word

-- A grounded operation records the position of its single hidden input.
private def pattern (i : Input) (f : FnDecl) (args : List String) :=
  app f.name (args.insertIdx (f.params.findIdx (ty · == i.state)) "@")

private def applyAt (a s : String) := a.replace "@" s

private def assignments (i : Input) (ps : List Param) : Option (List (List (String × String))) := do
  let mut rows := [[]]
  for p in ps.reverse do
    let vs ← i.values (ty p)
    guard (rows.length * vs.length ≤ 256)
    rows := vs.flatMap fun v => rows.map ((p.name,v)::·)
  return rows

private def columns (i : Input) (f : FnDecl) : Option (List String) := do
  guard ((f.params.filter (ty · == i.state)).length == 1)
  let rows ← assignments i (f.params.filter (ty · != i.state))
  return rows.map fun row => pattern i f (row.map Prod.snd)

private def decompose (i : Input) (e : Syn) : Option (String × Syn) := do
  let (f,args) ← unpack e
  let d ← i.ops.find? (·.name == f)
  let n := d.params.findIdx (ty · == i.state)
  return (pattern i d ((args.eraseIdx n).map Syn.text),← args[n]?)

private partial def chain (i : Input) (actions roots : List String) (e : Syn) : Option (String × Word) := do
  if roots.contains e.text then return (e.text,[])
  let (f,s) ← decompose i e
  guard (actions.contains f)
  let (x,w) ← chain i actions roots s
  return (x,w ++ [f])

private def compile (i : Input) : Option Problem := do
  let obs := i.ops.filter (result · != i.state)
  let get ← obs.head?
  guard (obs.all fun f => result f == result get)
  let values ← i.values (result get)
  let ops := i.ops.filter (result · == i.state)
  let starts := ops.filter (·.params.isEmpty)
  let actions := (← (ops.filter (!·.params.isEmpty)).mapM (columns i)).flatten
  let sensors := (← obs.mapM (columns i)).flatten
  let mut window := sensors.map fun o => [o]
  let mut rules := []
  for l in i.laws do
    let states := l.params.filter (ty · == i.state)
    guard (states.length ≤ 1)
    let var := states.head?.map Param.name
    let roots := var.toList ++ starts.map FnDecl.name
    let params := l.params.filter (ty · != i.state)
    let visible := params.filter fun q => !(q.ty.any (· matches .same ..))
    for fixed in ← assignments i visible do
      let atom := fun (t : Syn) => do
        let e ← swap (fun | .name _ x [] => (fixed.lookup x).map name | _ => none) t
        if values.contains e.text then return Atom.value e.text
        let (o,s) ← decompose i e
        guard (sensors.contains o)
        let (x,w) ← chain i actions roots s
        return Atom.ask x (w ++ [o])
      let eqn := fun (e : Syn) => do
        let .same _ a b := e | none
        return (← atom a,← atom b)
      let ps ← (params.filter fun q => (fixed.lookup q.name).isNone).mapM fun q =>
        do return (q.name,← q.ty.bind eqn)
      let goal ← l.out.bind eqn
      for (a,b) in goal :: ps.map Prod.snd do
        for t in [a,b] do
          if let .ask x w := t then
            let tail := if var == some x then w.drop 1 else w
            for k in List.range tail.length do
              unless window.contains (tail.drop k) do window := window ++ [tail.drop k]
      rules := rules ++ [Rule.mk l fixed var ps goal]
  return ⟨i,obs,actions,starts,values,rules,window⟩

private def field (p : Problem) (v : Vector) (w : Word) : String :=
  v[p.window.idxOf w]?.getD ""

private def satisfied (read : Atom → String) (e : Eqn) := read e.1 == read e.2

private def Rule.proof (r : Rule) (read : Atom → String) : Option String := do
  for (h,e) in r.premises do
    unless satisfied read e do return Window.casesOn h []
  guard (satisfied read r.goal)
  return "refl"

private def atRow (p : Problem) (roots : Roots) (v : Vector) (row : Roots) (r : Rule) : Atom → String
  | .value x => x
  | .ask x w =>
    if r.state == some x then match w with
      | [] | [_] => field p v w
      | a::ws => field p ((row.lookup a).getD []) ws
    else field p ((roots.lookup x).getD []) w

private def valid (p : Problem) (roots : Roots) (v : Vector) (row : Roots) :=
  p.window.all (fun w => match w with
    | [] | [_] => true
    | a::ws => field p v w == field p ((row.lookup a).getD []) ws) &&
  p.rules.all fun r => (r.proof (atRow p roots v row r)).isSome

-- Depth-first product. Stop at the first witness without building the rows.
private def first {α β : Type} (vs : List α) (test : List α → Option β) (n : Nat) (acc : List α) :=
  (WindowModel.first vs test n acc).1

private def witness (p : Problem) (roots : Roots) (live : List Vector) (v : Vector)
    (extra : Roots → Bool := fun _ => true) : Option Roots :=
  first live (fun vs =>
    let row := p.actions.zip vs
    if extra row && valid p roots v row then some row else none) p.actions.length []

private def term (x : String) (w : Word) :=
  w.foldl (fun s a => applyAt a s) x

private def branch (i : Input) (leaf : List String → Option String) :
    List Param → List String → Option String
  | [],xs => leaf xs.reverse
  | q::qs,xs => do
    let vs ← i.values (ty q)
    let arms ← vs.mapM fun v => do return (v,← branch i leaf qs (v::xs))
    return casesOn q.name arms

private def emit (p : Problem) (roots : Roots) (live : List Vector) : Option Proposal := do
  -- A product with no deletions needs only one constructor. Otherwise
  -- only surviving tuples can be exposed as constructors.
  let full := live.length == p.values.length ^ p.window.length
  let tag := fun v => if full then app p.i.state v else "W" ++ toString (live.idxOf v)
  let ctors := if full then app p.i.state (p.window.map fun _ => result (p.observers.headD default)) ++ ";"
    else String.join (live.map fun v => tag v ++ "; ")
  let table ← live.mapM fun v => do return (v,← witness p roots live v)
  let select := fun (x : String) (f : Vector → Roots → String) =>
    casesOn x (table.map fun (v,row) => (tag v,f v row))
  let starts := p.starts.map fun d => define d (tag ((roots.lookup d.name).getD []))
  let ops ← (p.i.ops.filter (!·.params.isEmpty)).mapM fun f => do
    let state ← f.params.find? (ty · == p.i.state)
    let body ← branch p.i (fun args => do
      let a := pattern p.i f args
      return select state.name fun v row =>
        if result f == p.i.state then tag ((row.lookup a).getD []) else field p v [a])
      (f.params.filter (ty · != p.i.state)) []
    return define f body
  let proofs ← p.i.laws.mapM fun l => do
    let ps := l.params.filter fun q => ty q != p.i.state && !(q.ty.any (· matches .same ..))
    let body ← branch p.i (fun args => do
      let r ← p.rules.find? fun r => r.law.name == l.name && r.fixed.map Prod.snd == args
      match r.state with
      | none => r.proof (atRow p roots [] [] r)
      | some x => do
        let arms ← table.mapM fun (v,row) => do return (tag v,← r.proof (atRow p roots v row r))
        pure (casesOn x arms)) ps []
    return define l body
  let mut notes := []
  for (v,row) in table do
    for (a,u) in row do
      if let some alt := witness p roots live v (fun t => t.lookup a != some u) then
        let other := (alt.lookup a).getD []
        notes := notes ++ [s!"{applyAt a (tag v)} may be {tag u} or {tag other}, chose {tag u}"]
  let mut fixed := []
  if notes.isEmpty && !roots.isEmpty then
    -- Closed samples from a unique table, in the same order as choices.
    let samples := roots ++ roots.flatMap fun (x,v) =>
      ((table.lookup v).getD []).map fun (a,u) => (applyAt a x,u)
    for f in p.observers do
      let asks ← columns p.i f
      let answers := samples.flatMap fun (x,v) =>
        asks.map fun a => applyAt a x ++ " == " ++ field p v [a]
      fixed := fixed ++ [p.i.spec.name ++ "." ++ f.name ++ ": " ++ ", ".intercalate (answers.take 4)]
  return {p.i.propose ctors (starts ++ ops) proofs notes with fixed}

-- A refutation tree splits actual observations, so overlapping paths are
-- automatically shared. A leaf uses a violated law or an earlier deletion.
private abbrev Facts := List (String × String)

-- Observations in a deletion hypothesis have explicit equations. Those
-- split by match reduce in the branch, so their evidence is reflexivity.
private def evidence (hyps : Facts) (x : String) : String :=
  ((hyps.findIdx? (·.1 == x)).map fun k => s!"h{k}").getD "refl"

private def refuteRule (r : Rule) (s : String) (hyps known : Facts) : Option String := do
  let expr := fun (a : Atom) => match a with
    | .value x => x
    | .ask x w => term (if r.state == some x then s else x) w
  let read := fun (a : Atom) => match a with
    | .value x => some x
    | .ask .. => known.lookup (expr a)
  let mut env := r.fixed
  for (h,a,b) in r.premises do
    let u ← read a
    guard (u == (← read b))
    let left := evidence hyps (expr a)
    let right := evidence hyps (expr b)
    let proof := if left == "refl" && right == "refl" then "refl"
      else app "sameValue" [expr a,expr b,u,left,right]
    env := (h,proof)::env
  let (a,b) := r.goal
  let u ← read a
  let v ← read b
  guard (u != v)
  let args := r.law.params.map fun q => if some q.name == r.state then s else (env.lookup q.name).getD "refl"
  let law := app r.law.name args
  let left := evidence hyps (expr a)
  let right := evidence hyps (expr b)
  let proof := if left == "refl" && right == "refl" then law
    else app "transportValue" [expr a,expr b,u,v,left,right,law]
  return "let absurdity: " ++ u ++ " == " ++ v ++ " = " ++ proof ++ "; match absurdity { }"

private abbrev Tree := StateT Nat Option

private def splitTree (p : Problem) (leaf : Facts → Option String) :
    List String → Facts → Tree String
  | todo, known => do
    let n ← get
    guard (n > 0)
    set (n-1)
    if let some body := leaf known then return body
    let x::xs := todo | failure
    let arms ← p.values.mapM fun v => do return (v,← splitTree p leaf xs ((x,v)::known))
    return casesOn x arms
termination_by xs _ => xs.length

private def lawQueries (p : Problem) (x : String) : List String :=
  (p.rules.flatMap fun r =>
    (r.goal :: r.premises.map Prod.snd).flatMap fun (a,b) =>
      [a,b].filterMap fun
        | .value _ => none
        | .ask y w => some (term (if some y == r.state then x else y) w)).eraseDups

private def deleted (p : Problem) (extra hyps : Facts) (bans : List (Vector × String)) (x : String) (known : Facts) : Option String := do
  let v ← p.window.mapM fun w => known.lookup (term x w)
  let lemma_ ← bans.lookup v
  let args := extra.map Prod.fst ++ p.window.map (term x)
  return app lemma_ (x :: args.map (evidence hyps))

-- A mixed law can use both a variable and observations on closed
-- starts. Its deletion lemmas are conditional on precisely this root tuple.
private def bansFor (p : Problem) (dead : List Vector) (assumed : Facts) (batch : Nat) :
    Tree (List (String × String) × List (Vector × String)) := do
  let xs := p.window.map (term "z")
  let next := p.actions.map fun a => applyAt a "z"
  let queries := (lawQueries {p with rules := p.rules.filter (·.state.isSome)} "z" ++
    next.flatMap fun x => p.window.map (term x)).eraseDups
  let mut bans := []
  let mut lemmas := []
  for (v,j) in dead.zipIdx do
    let nm := s!"gone{batch}_{j}"
    let needed := assumed ++ xs.zip v
    let args := needed.zipIdx.map fun ((x,b),k) => s!"h{k}: {x} == {b}"
    let leaf := fun (known : Facts) =>
      (p.rules.findSome? fun r => refuteRule r "z" needed known) <|>
        next.findSome? fun x => deleted p assumed needed bans x known
    let todo := queries.filter fun x => (needed.lookup x).isNone
    let body ← splitTree p leaf todo needed
    let text := "law " ++ app nm (("z: " ++ p.i.state)::args) ++ ": Never { " ++ body ++ " }\n"
    lemmas := (nm,text)::lemmas
    bans := (v,nm)::bans
  return (lemmas,bans)

private def deny (p : Problem) (groups : List (Facts × List Vector)) : Tree String := do
  let mut lemmas := []
  let mut tables := []
  for ((assumed,dead),j) in groups.zipIdx do
    let (part,bans) ← bansFor p dead assumed j
    lemmas := part ++ lemmas
    tables := (assumed,bans)::tables
  let starts := p.starts.map FnDecl.name
  let leaf := fun known =>
    (p.rules.findSome? fun r => refuteRule r (starts.headD "") [] known) <|>
      tables.findSome? fun (assumed,bans) => do
        guard (assumed.all fun pair => known.contains pair)
        starts.findSome? fun x => deleted p assumed [] bans x known
  let body ← splitTree p leaf (starts.flatMap fun x => p.window.map (term x)) []
  -- The final contradiction may depend on very few of the deleted rows.
  -- Work backwards through the topologically sorted lemmas.
  let mut proof := "law no: Never { " ++ body ++ " } }"
  for (nm,text) in lemmas do
    if proof.contains (nm ++ "(") then proof := text ++ proof
  let t := result (p.observers.headD default)
  let vars := "index x: " ++ t ++ ", index y: " ++ t ++ ", index u: " ++ t
  if proof.contains "sameValue(" then
    proof := "law sameValue(" ++ vars ++ ", i: x == u, j: y == u): x == y { rewrite i; rewrite j; refl }\n" ++ proof
  if proof.contains "transportValue(" then
    proof := "law transportValue(" ++ vars ++ ", index v: " ++ t ++
      ", i: x == u, j: y == v, e: x == y): u == v { rewrite <- i; rewrite <- j; e }\n" ++ proof
  return "Library Contradiction { use " ++ p.i.spec.name ++ "; data Never { }\n" ++ proof

inductive Answer (all : List Module) where
  | yes (proposal : Proposal) (answer : Filled build all)
  | no (answer : Filled build all) (empty : answer.checked.world.env.kernel.ProvesEmpty)
  | limit
  | outside (reason : String)

private def product {α : Type} (vs : List α) : Nat → List (List α)
  | 0 => [[]]
  | n+1 =>
    let tail := product vs n
    vs.flatMap fun v => tail.map (v::·)

private def solve (all : List Module) (p : Problem) : Err (Answer all) := do
  let k := p.window.length
  let n := p.values.length ^ k
  let c := p.actions.length
  let starts := p.starts.map FnDecl.name
  if c + starts.length > 12 then return .limit
  if n > 128 then
    -- Try a constant successor. Immediate observations at the start
    -- may differ. A small submodel cannot establish uniqueness.
    if p.values.length ^ 2 * 2 ^ c ≤ 4096 then
      for a in p.values do
        let v := List.replicate k a
        for b in p.values do
          let start := p.window.map fun w => if w.length == 1 then b else a
          let roots := starts.map (·,start)
          let live := [start,v].eraseDups
          if live.all (fun u => valid p roots u (p.actions.map (·,v))) then
            let some proposal := emit p roots live | continue
            return .yes {proposal with fixed := []} (← check all proposal)
    return .limit
  let mixed := p.rules.any fun r => r.state.isSome &&
    (r.law.out.toList ++ r.law.params.filterMap Param.ty).any fun t => (t.refs []).any starts.contains
  let count := n ^ starts.length
  let rounds := if mixed then count else 1
  if count > 4096 || rounds * WindowModel.bound n c (p.rules.length + k) 1 > 5000000 then return .limit
  let vs := product p.values k
  let localP := {p with rules := p.rules.filter (·.state.isSome)}
  let eliminate := fun roots => WindowModel.prune (fun live v => (witness localP roots live v).isSome) n vs
  let base := eliminate []
  let attempt := fun (args : List Vector) => do
    let roots := starts.zip args
    guard (p.rules.all fun r => r.state.isSome || (r.proof (atRow p roots [] [] r)).isSome)
    let live := if mixed then (eliminate roots).live else base.live
    guard (!live.isEmpty && args.all live.contains)
    return (roots,live)
  if let some (roots,live) := first vs attempt starts.length [] then
    let some proposal := emit p roots live | throw "table emission failed"
    let mut notes := proposal.notes
    for (x,v) in roots do
      let alt := first vs (fun args => do
        guard ((starts.zip args).lookup x != some v)
        attempt args) starts.length []
      if let some (other,_) := alt then
        notes := notes ++ [s!"{x} may have observations {v} or {(other.lookup x).getD []}, chose {v}"]
    let fixed := if notes.isEmpty then proposal.fixed else []
    return .yes {proposal with notes,fixed} (← check all proposal)
  if starts.isEmpty then return .outside (outside all)
  let groups := if !mixed then [([],base.dead)] else
    (product vs starts.length).filterMap fun args => do
      let roots := starts.zip args
      guard (p.rules.all fun r => r.state.isSome || (r.proof (atRow p roots [] [] r)).isSome)
      let assumed := roots.flatMap fun (x,v) => (p.window.map (term x)).zip v
      return (assumed,(eliminate roots).dead)
  let some (source,_) := (deny p groups).run 4000 | return .limit
  let proof ← check all {source}
  let some ⟨empty⟩ := proof.checked.world.env.kernel.emptyLaw? "Contradiction.no" | throw "no empty law"
  return .no proof empty

def search (all : List Module) : Answer all := Id.run do
  if let some (p,a) := propose all then return .yes p a
  if let some p := (input all).bind compile then
    match solve all p with
    | .ok answer => return answer
    | .error _ => return .outside "window certificate could not be checked"
  return .outside (outside all)

end Surface.Window
