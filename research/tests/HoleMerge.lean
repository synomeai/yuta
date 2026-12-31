import research.tests.SignatureSearch
import research.RequestAcceptance

/-! UK-H15 on kernel terms. Each hole is filled by someone who saw only the
common open signature: older holes stay unknown, and the filler is checked
against the type of its own hole. The search then merges all fillers, or
applies them one at a time in a random order, and checks every state. -/
namespace HoleMerge
open Yuta.Term Yuta.Metatheory Yuta.Term.Expr SignatureSearch
open YutaUsage (Grant Calls Fits D Q rank)

inductive Drop where
  /-- Nothing dropped: the statement itself. -/
  | none
  /-- A filler was checked while an older hole already had other contents. -/
  | saw
  /-- A filler may mention newer holes, so two of them can form a circle. -/
  | circle
  /-- Contents are not put into the fillers that are still to be applied. -/
  | noPropagation
  /-- A reusable hole may capture a single-use global. -/
  | capture
  /-- A filler may overuse the holes it mentions. -/
  | overuse
  /-- A type hole may be taken apart. -/
  | openType
  deriving BEq, Repr

structure Tally where
  made : Nat := 0
  accepted : Nat := 0
  /-- At least two holes that occur in the term were filled. -/
  several : Nat := 0
  /-- The type of a filled hole, or a filler, mentions another filled hole. -/
  dependent : Nat := 0
  steps : Nat := 0
  fuel : Nat := 0
  orderTerm : Nat := 0
  halfway : Nat := 0
  merged : Nat := 0
  usage : Nat := 0
  deriving Repr

def single (k : String) (x : Expr) : SigMap := {glob := fun j => if j == k then x else .global j}
def mentions (k : String) (t : Expr) : Bool := (single k (.univ 7)).act t != t

def atMost (m : Grant) (u : D) : Bool :=
  rank (u.get 0) ≤ rank (m.weight.get 0) && rank (u.get 1) ≤ rank (m.weight.get 1)

def shuffle : List α → G (List α)
  | [] => return []
  | x::xs => do
    let ys ← shuffle xs
    let i ← pick (ys.length+1)
    return ys.take i ++ x :: ys.drop i

structure Patch where
  name : String
  term : Expr

/-- Put one filler into an open signature: the entry goes, later types change. -/
def close (d : Env) (p : Patch) : Env :=
  {d with globals := (d.globals.filter (·.name != p.name)).map fun e =>
    {e with binding := ⟨e.binding.mode,(single p.name p.term).act e.binding.ty⟩}}

def attempt (drop : Drop) : G (Tally × Option String) := do
  let .ok base := families | failure
  let c ← genGlobals base (← pick 3) "c" false
  let d ← genGlobals c (2+(← pick 3)) "h" false
  let holes := (d.globals.take (d.globals.length-c.globals.length)).reverse
  let abs := fun k => k == "S" || k == "D"
  -- The fillers, oldest first. About one hole in six stays open.
  let mut patches : List Patch := []
  let mut older := c
  for h in holes do
    if ← chance 85 then
      let mut world := if drop == .circle then {d with globals := d.globals.filter (·.name != h.name)} else older
      let mut goal := h.binding.ty
      if drop == .saw then
        -- Someone else's proposal for an older hole, not the one merged later.
        for p in patches do
          if let some o := world.globals.find? (·.name == p.name) then
            let y ← gen {c with globals := c.globals} [] o.binding.ty 2 <|> pure p.term
            if (infer world 512 false [] y).toOption.any fun i => (same i.ty o.binding.ty).isOk then
              world := close world ⟨p.name,y⟩
              goal := (single p.name y).act goal
      let live := h.binding.mode.consumes
      let r ← (some <$> tries 6 (do
        let x ← gen world [] goal 3
        let .ok p := infer world 512 live [] x | failure
        let .ok _ := same p.ty goal | failure
        unless drop == .openType || avoids abs x do failure
        unless drop == .overuse || world.globals.zipIdx.all fun (b,i) => atMost b.binding.mode (p.use i) do failure
        if h.binding.mode.weight.get 0 == .many && drop != .capture then
          for (b,i) in world.globals.zipIdx do
            unless b.binding.mode.weight.get 0 == .many || (p.use i).get 0 == 0 do failure
        return x)) <|> pure none
      if let some x := r then patches := patches ++ [⟨h.name,x⟩]
    older := {older with globals := h::older.globals}
  if patches.length < 2 then failure
  let g ← genCtx d (← pick 3)
  -- The unfinished program.
  let mut found := none
  for _ in List.range 20 do
    let r ← (some <$> (do
      let goal ← (do let (_,a) ← oneOf (entryTypes d g); nm a) <|> genTy d g 1
      let t ← gen d g goal 4
      let .ok p := infer d 512 true g t | failure
      let .ok _ := same p.ty goal | failure
      unless avoids abs t || drop == .openType do failure
      -- An unfinished program may leave values unused, but not overuse them.
      unless (resources d g).zipIdx.all fun (b,i) => atMost b.mode (p.use i) do failure
      return (goal,t,p) : G _)) <|> pure none
    if let some (goal,t,p) := r then
      found := some (goal,t,p)
      if (patches.filter fun q => mentions q.name t).length ≥ 2 then break
  let some (goal,t,p) := found | return ({made := 1},none)
  let used := patches.filter fun q => mentions q.name t
  let depends := patches.any fun a => patches.any fun b => a.name != b.name &&
    (mentions a.name b.term || holes.any fun h => h.name == b.name && mentions a.name h.binding.ty)
  let mut st : Tally := {made := 1, accepted := 1, several := if used.length ≥ 2 then 1 else 0, dependent := if depends then 1 else 0}
  -- A type hole becomes a real type at the very end.
  let f1 ← oneOf ["T","N","B","S"]
  let f2 ← oneOf ["N","D"]
  let φ : SigMap := {fam := holeFams f1 f2}
  let .ok ebase := families [.stored ⟨lin,fam f1 []⟩] | failure
  -- One at a time, in some order. Every state in between is checked.
  let walk := fun (order : List Patch) (watch : Bool) => Id.run do
    let mut d := d
    let mut g := g
    let mut t := t
    let mut goal := goal
    let mut todo := order
    let mut fuel := 0
    let mut steps := 0
    let mut bad : Option String := none
    for _ in List.range order.length do
      let q::rest := todo | break
      let θ := single q.name q.term
      d := close d q
      g := g.map θ.binder
      t := θ.act t
      goal := θ.act goal
      todo := if drop == .noPropagation then rest else rest.map fun r => ⟨r.name,θ.act r.term⟩
      if watch then
        steps := steps+1
        match infer d 512 true g t with
        | .ok i => match same i.ty goal with
          | .ok _ => pure ()
          | .error m => if isFuel m then fuel := fuel+1 else bad := bad <|> some s!"after {q.name}: type"
        | .error m => if isFuel m then fuel := fuel+1 else bad := bad <|> some s!"after {q.name}: {m}"
    return (d,g,t,goal,fuel,steps,bad)
  let first ← shuffle patches
  let (_,_,t1,_,fuel,steps,bad) := walk first true
  -- Oldest first is the simultaneous substitution of the theorem.
  let (d2,g2,t2,goal2,_,_,_) := walk patches false
  st := {st with fuel := st.fuel+fuel, steps := st.steps+steps}
  let say := fun (why : String) => s!"[{why}] order {first.map (·.name)}\n holes {holes.map fun h => (h.name,repr h.binding)}\n fillers {patches.map fun q => (q.name,repr q.term)}\n t = {repr t}\n goal = {repr goal}"
  if t1 != t2 then return ({st with orderTerm := 1},some (say "the order changes the term"))
  if let some m := bad then return ({st with halfway := 1},some (say m))
  let e := {ebase with globals := d2.globals.map fun e => {e with binding := φ.binder e.binding}}
  match infer e 512 true (g2.map φ.binder) (φ.act t2) with
  | .error m =>
    if isFuel m then return ({st with fuel := st.fuel+1},none)
    return ({st with merged := 1},some (say m))
  | .ok i =>
    match same i.ty (φ.act goal2) with
    | .error m =>
      if isFuel m then return ({st with fuel := st.fuel+1},none)
      return ({st with merged := 1},some (say "type of the merged term"))
    | .ok _ =>
      -- Local demands are kept, whatever the fillers do.
      let kept := (List.range g.length).all fun j => smallD (i.use j) (p.use j)
      if kept then return (st,none) else return ({st with usage := 1},some (say "local usage"))

def Tally.add (a b : Tally) : Tally := {
  made := a.made+b.made, accepted := a.accepted+b.accepted, several := a.several+b.several
  dependent := a.dependent+b.dependent, steps := a.steps+b.steps, fuel := a.fuel+b.fuel
  orderTerm := a.orderTerm+b.orderTerm, halfway := a.halfway+b.halfway, merged := a.merged+b.merged, usage := a.usage+b.usage}

def campaign (drop : Drop) (seed rounds loud : Nat) : IO Unit := do
  let mut st : Tally := {}
  let mut g := mkStdGen seed
  let mut shown := 0
  for _ in List.range rounds do
    let (r,g') := (attempt drop).run g |>.run
    g := g'
    if let some (s,why) := r then
      st := st.add s
      if let some w := why then if shown < loud then
        shown := shown+1
        IO.println s!"--- {repr drop}\n{w}"
  IO.println s!"{repr drop} seed {seed}: {repr st}"

/-! Cases that the search reaches rarely. -/
namespace Directed
/-- Two fillers, checked apart, both take one single-use global. Each is
accepted when the other hole is unknown; together they use it twice. -/
def shared : E Bool := do
  let d ← families
  let d ← d.extend ⟨"c",⟨lin,N⟩,.external⟩
  let d ← d.extend ⟨"h",⟨lin,N⟩,.external⟩
  let d ← d.extend ⟨"k",⟨lin,N⟩,.external⟩
  let t := Expr.pack (.sigma lin lin N N) (.global "h") (.global "k")
  let one := (single "h" (s (.global "c"))).act t
  let two := (single "k" (s (.global "c"))).act t
  let both := (single "k" (s (.global "c"))).act one
  let fits := fun (t : Expr) => return (← infer d 512 true [] t).use 2 |> atMost lin
  return (← fits one) && (← fits two) && !(← fits both)

/-- A reusable hole under a reusable function takes the single-use global. -/
def capture : E Bool := do
  let d ← families
  let d ← d.extend ⟨"c",⟨lin,N⟩,.external⟩
  let d ← d.extend ⟨"h",⟨reuse,N⟩,.external⟩
  let t := lam .many .index N (.global "h")
  discard <| infer d 512 true [] t
  return match infer d 512 true [] ((single "h" (s (.global "c"))).act t) with
    | .error m => m == "capture" | _ => false

/-- A hole that is only mentioned in a type may be filled freely, even with a
term that would overuse its variables. The mode of the hole must say so. -/
def quietHole : E Bool := do
  let d ← families
  let twice := lam .many .index N (vec (.var 0))
  let used := lam .many .index N (.var 0)
  let ty := pi .many .index N N
  let live := match infer d 512 true [] used with | .error _ => true | _ => false
  let dead := (← infer d 512 false [] used).ty
  same dead ty
  let e ← d.extend ⟨"h",⟨.index,ty⟩,.external⟩
  let goal := vec (.app (.global "h") z)
  discard <| infer e 512 true [] goal
  discard <| infer d 512 true [] ((single "h" used).act goal)
  discard <| infer d 512 false [] twice
  return live

#guard [shared,capture,quietHole].all (·.toOption == some true)
end Directed
end HoleMerge

def main (args : List String) : IO Unit := do
  let drop := match args[0]? with
    | some "saw" => HoleMerge.Drop.saw | some "circle" => .circle | some "noPropagation" => .noPropagation
    | some "capture" => .capture | some "overuse" => .overuse | some "openType" => .openType | _ => .none
  let num := fun i (x : Nat) => ((args[i]? : Option String).bind String.toNat?).getD x
  HoleMerge.campaign drop (num 1 1) (num 2 1000) (num 3 1)
