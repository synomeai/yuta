import Yuta.Surface.Window
import Yuta.Window

/-! Ground finite machines with unary transitions. A path starts at a law
variable or at a named start. Its operations are stored in execution order. -/
namespace Surface.Window

private abbrev Word := List String
private abbrev Vector := List String
private abbrev Roots := List (String × Vector)

private inductive Atom where
  | value (v : String)
  | ask (root : String) (path : Word)

private abbrev Eqn := Atom × Atom

private structure Rule where
  law : FnDecl
  state : Option String
  premises : List (String × Eqn)
  goal : Eqn

private structure Problem where
  i : Input
  get : FnDecl
  actions : List FnDecl
  starts : List FnDecl
  values : List String
  rules : List Rule
  window : List Word

private partial def chain (actions : List String) (roots : List String) (e : Syn) : Option (String × Word) := do
  let (f,args) ← unpack e
  if roots.contains f && args.isEmpty then return (f,[])
  let [s] := args | none
  guard (actions.contains f)
  let (x,w) ← chain actions roots s
  return (x,w ++ [f])

private def compile (i : Input) : Option Problem := do
  let [get] := i.ops.filter (result · != i.state) | none
  let values ← i.values (result get)
  let ops := i.ops.filter (result · == i.state)
  let starts := ops.filter (·.params.isEmpty)
  let actions := ops.filter (!·.params.isEmpty)
  guard (!starts.isEmpty && (get::actions).all fun f => f.params.map ty == [i.state])
  let mut window : List Word := [[]]
  let mut rules := []
  for l in i.laws do
    let states := l.params.filter (ty · == i.state)
    guard (states.length ≤ 1)
    let var := states.head?.map Param.name
    let roots := var.toList ++ starts.map FnDecl.name
    let atom := fun (e : Syn) => do
      if values.contains e.text then return Atom.value e.text
      let (o,[s]) ← unpack e | none
      guard (o == get.name)
      let (x,w) ← chain (actions.map FnDecl.name) roots s
      return Atom.ask x w
    let eqn := fun (e : Syn) => do
      let .same _ a b := e | none
      return (← atom a,← atom b)
    let ps ← (l.params.filter (ty · != i.state)).mapM fun p => do return (p.name,← p.ty.bind eqn)
    let goal ← l.out.bind eqn
    for (a,b) in goal :: ps.map Prod.snd do
      for term in [a,b] do
        if let .ask x w := term then
          -- Open chains inspect one successor. Closed chains inspect a root.
          let tail := if var == some x then w.drop 1 else w
          for k in List.range tail.length do
            unless window.contains (tail.drop k) do window := window ++ [tail.drop k]
    rules := rules ++ [Rule.mk l var ps goal]
  return ⟨i,get,actions,starts,values,rules,window⟩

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
      | [] => field p v []
      | a::ws => field p ((row.lookup a).getD []) ws
    else field p ((roots.lookup x).getD []) w

private def valid (p : Problem) (roots : Roots) (v : Vector) (row : Roots) :=
  p.window.all (fun w => match w with
    | [] => true
    | a::ws => field p v w == field p ((row.lookup a).getD []) ws) &&
  p.rules.all fun r => (r.proof (atRow p roots v row r)).isSome

-- Depth-first product. Stop at the first witness without building the rows.
private def first {α β : Type} (vs : List α) (test : List α → Option β) (n : Nat) (acc : List α) :=
  (WindowModel.first vs test n acc).1

private def witness (p : Problem) (roots : Roots) (live : List Vector) (v : Vector)
    (extra : Roots → Bool := fun _ => true) : Option Roots :=
  first live (fun vs =>
    let row := (p.actions.map FnDecl.name).zip vs
    if extra row && valid p roots v row then some row else none) p.actions.length []

private def term (p : Problem) (x : String) (w : Word) :=
  app p.get.name [w.foldl (fun s a => app a [s]) x]

private def emit (p : Problem) (roots : Roots) (live : List Vector) : Option Proposal := do
  let tag := fun v => "W" ++ toString (live.idxOf v)
  let table ← live.mapM fun v => do return (v,← witness p roots live v)
  let select := fun (x : String) (f : Vector → Roots → String) =>
    casesOn x (table.map fun (v,row) => (tag v,f v row))
  let get := define p.get (select (p.get.params.headD default).name fun v _ => field p v [])
  let starts := p.starts.map fun d => define d (tag ((roots.lookup d.name).getD []))
  let ops := p.actions.map fun d => define d (select (d.params.headD default).name fun _ row => tag ((row.lookup d.name).getD []))
  let proofs ← p.rules.mapM fun r => do
    let body ← match r.state with
      | none => r.proof (atRow p roots [] [] r)
      | some x => do
        let arms ← table.mapM fun (v,row) => do return (tag v,← r.proof (atRow p roots v row r))
        pure (casesOn x arms)
    return define r.law body
  let mut notes := []
  for (v,row) in table do
    for (a,u) in row do
      if let some alt := witness p roots live v (fun t => t.lookup a != some u) then
        let other := (alt.lookup a).getD []
        notes := notes ++ [s!"{app a [tag v]} may be {tag u} or {tag other}, chose {tag u}"]
  return p.i.propose (String.join (live.map fun v => tag v ++ "; ")) (get::starts ++ ops) proofs notes

-- A refutation tree splits actual observations, so overlapping paths are
-- automatically shared. A leaf uses a violated law or an earlier deletion.
private abbrev Facts := List (String × String)

private def refuteRule (p : Problem) (r : Rule) (s : String) (known : Facts) : Option String := do
  let read := fun (a : Atom) => match a with
    | .value x => some x
    | .ask x w => known.lookup (term p (if r.state == some x then s else x) w)
  for (_,a,b) in r.premises do guard ((← read a) == (← read b))
  let a ← read r.goal.1
  let b ← read r.goal.2
  guard (a != b)
  let args := r.law.params.map fun q => if some q.name == r.state then s else "refl"
  return "let absurdity: " ++ a ++ " == " ++ b ++ " = " ++ app r.law.name args ++ "; match absurdity { }"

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

private def deleted (p : Problem) (extra : Nat) (bans : List (Vector × String)) (x : String) (known : Facts) : Option String := do
  let v ← p.window.mapM fun w => known.lookup (term p x w)
  let lemma_ ← bans.lookup v
  return app lemma_ (x :: List.replicate (v.length + extra) "refl")

-- A mixed law can use both a variable and observations on closed
-- starts. Its deletion lemmas are conditional on precisely this root tuple.
private def bansFor (p : Problem) (dead : List Vector) (assumed : Facts) (batch : Nat) :
    Tree (String × List (Vector × String)) := do
  let xs := p.window.map (term p "z")
  let next := p.actions.map fun a => app a.name ["z"]
  let queries := ((assumed.map Prod.fst) ++ xs ++ next.flatMap fun x => p.window.map (term p x)).eraseDups
  let mut bans := []
  let mut lemmas := ""
  for (v,j) in dead.zipIdx do
    let nm := s!"gone{batch}_{j}"
    let needed := assumed ++ xs.zip v
    let args := needed.zipIdx.map fun ((x,b),k) => s!"h{k}: {x} == {b}"
    let leaf := fun (known : Facts) => do
      for ((x,b),k) in needed.zipIdx do
        if (known.lookup x).any (· != b) then return casesOn s!"h{k}" []
      (p.rules.findSome? fun r => refuteRule p r "z" known) <|>
        next.findSome? fun x => deleted p assumed.length bans x known
    let body ← splitTree p leaf queries []
    lemmas := lemmas ++ "law " ++ app nm (("z: " ++ p.i.state)::args) ++ ": Never { " ++ body ++ " }\n"
    bans := (v,nm)::bans
  return (lemmas,bans)

private def deny (p : Problem) (groups : List (Facts × List Vector)) : Tree String := do
  let mut lemmas := ""
  let mut tables := []
  for ((assumed,dead),j) in groups.zipIdx do
    let (part,bans) ← bansFor p dead assumed j
    lemmas := lemmas ++ part
    tables := (assumed,bans)::tables
  let starts := p.starts.map FnDecl.name
  let leaf := fun known =>
    (p.rules.findSome? fun r => refuteRule p r (starts.headD "") known) <|>
      tables.findSome? fun (assumed,bans) => do
        guard (assumed.all fun pair => known.contains pair)
        starts.findSome? fun x => deleted p assumed.length bans x known
  let body ← splitTree p leaf (starts.flatMap fun x => p.window.map (term p x)) []
  return "Library Contradiction { use " ++ p.i.spec.name ++ "; data Never { }\n" ++ lemmas ++ "law no: Never { " ++ body ++ " } }"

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
  if n > 128 || c + starts.length > 12 then return .limit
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
    guard (args.all live.contains)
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
    return .yes {proposal with notes} (← check all proposal)
  let groups := if !mixed then [([],base.dead)] else
    (product vs starts.length).filterMap fun args => do
      let roots := starts.zip args
      guard (p.rules.all fun r => r.state.isSome || (r.proof (atRow p roots [] [] r)).isSome)
      let assumed := roots.flatMap fun (x,v) => (p.window.map (term p x)).zip v
      return (assumed,(eliminate roots).dead)
  let some (source,_) := (deny p groups).run 4000 | return .limit
  let proof ← check all ⟨source,[]⟩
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
