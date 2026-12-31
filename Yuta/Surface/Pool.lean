import Yuta.Surface.Cells

namespace Surface.Wasm.Pool

/-- A root occupies one word. Other words (including opaque shared data)
can be passed through, but never opened as owned cells. -/
abbrev Row := List (Option String)
abbrev Shapes := List (String × List Row)
structure Signature where
  args : Row
  result : Row
  deriving Inhabited, Repr

structure Types where
  defs : Shapes := []
  fns : Array (Option Signature) := #[]
  captures : Array (Option Row) := #[]
  info : IR.Info := {}
  deriving Inhabited

inductive Root where
  | cell (key : String)
  | closure (fields : Row)
  deriving BEq

/-- The certificate keeps the name of every transferred root. The same
checker runs on every terminal path, including the prefixes before calls. -/
inductive Event where
  | put (v : Nat)
  | take (v : Nat)
  | openCell (site : ParkSite)
  /-- This tag was read from a value that is not owned here. -/
  | lookAt (tag : Nat)
  deriving DecidableEq, Repr

def step (live : List Nat) : Event → Option (List Nat)
  | .put v => if live.contains v then none else some (v::live)
  | .take v => if live.contains v then some (live.erase v) else none
  | .openCell s => if live.contains s.root then some (live.erase s.root) else none
  | .lookAt _ => some live

def check (live : List Nat) (es : List Event) := es.foldlM step live

inductive Reason where
  | use | layout | late | indirect | join | call | certificate
  deriving BEq, Repr, Inhabited

abbrev Test := Except Reason

structure Facts where
  roots : List (Nat × Root) := []
  retired : List Nat := []
  -- A tag licenses only the declared arm, and only until the next allocation.
  opened : List (Nat × Nat × List Row) := []
  fields : List (Nat × Nat × Nat × Option String) := []
  log : List Event := []

def Facts.barrier (s : Facts) := {s with opened := [], fields := []}

def Facts.scalar (s : Facts) : Operand → Bool
  | .const _ => true
  | .var i => (s.roots.lookup i).isNone && !s.retired.contains i

def Facts.bind (s : Facts) (v : Nat) (k : Root) : Test Facts := do
  unless s.scalar (.var v) do throw .use
  return {s with roots := (v,k)::s.roots, log := .put v::s.log}

def Facts.bindRow (s : Facts) (ds : List Nat) (r : Row) : Test Facts := do
  unless decide ds.Nodup && ds.length == r.length do throw .layout
  let mut t := s
  for (v,k) in ds.zip r do
    unless t.scalar (.var v) do throw .use
    if let some name := k then t ← t.bind v (.cell name)
  return t

def Facts.retire (s : Facts) (i : Nat) (e : Event) : Facts :=
  {s with roots := s.roots.filter (·.1 != i), retired := i::s.retired, log := e::s.log}

def immediate (defs : Shapes) (k : String) (j : Nat) :=
  ((defs.lookup k).bind (·[j]?)) == some []

def move (defs : Shapes) (s : Facts) (r : Row) (xs : List Operand) : Test Facts := do
  unless r.length == xs.length do throw .layout
  let mut t := s
  for (k,x) in r.zip xs do
    match k,x with
    | none,_ => unless t.scalar x do throw .use
    | some name,.const j => unless immediate defs name j do throw .layout
    | some name,.var i =>
      unless t.roots.lookup i == some (.cell name) do throw .use
      t := t.retire i (.take i)
  return t

def scan (ts : Types) (s : Facts) : Ins → Test Facts
  | .set v (.tag (.var i)) => do
    if s.scalar (.var i) then return {s with log := .lookAt v::s.log}
    let some (.cell key) := s.roots.lookup i | throw .use
    unless ts.info.matchesData.lookup v == some key do throw .layout
    let some rows := ts.defs.lookup key | throw .layout
    let site := ParkSite.mk v i (rows.map fun r => if r.isEmpty then 0 else r.length+1)
    return {(s.retire i (.openCell site)) with opened := (v,i,rows)::s.opened}
  | .set v (.load (.var i) off) => do
    let some (root,offset,k) := s.fields.lookup v | throw .late
    unless root == i && offset == off do throw .layout
    match k with
    | none => return s
    | some key => s.bind v (.cell key)
  | .set _ (.bin _ x y) => do
    unless s.scalar x && s.scalar y do throw .use
    return s
  | .set v (.make (.const j :: xs) (some key)) => do
    unless ts.info.cells.lookup v == some (key,j,xs.length+1) do throw .layout
    let some row := (ts.defs.lookup key).bind (·[j]?) | throw .layout
    if row.isEmpty then throw .layout
    let t ← move ts.defs s row xs
    t.barrier.bind v (.cell key)
  | .set v (.make (.const j :: xs) none) => do
    unless ts.info.closures.lookup v == some j do throw .layout
    let some fields := ts.captures[j]?.join | throw .indirect
    let t ← move ts.defs s fields xs
    t.barrier.bind v (.closure fields)
  | .call ds j xs => do
    let some a := ts.fns[j]?.join | throw .call
    let t ← move ts.defs s a.args xs
    t.barrier.bindRow ds a.result
  | .callPtr ds (.var i) [x] => do
    let some (.closure fields) := s.roots.lookup i | throw .indirect
    let d::_ := ds | throw .indirect
    unless s.scalar x && !ds.contains i do throw .use
    let t := s.retire i (.openCell ⟨d,i,[fields.length+1]⟩)
    t.barrier.bindRow ds fields
  | .callPtr .. => throw .indirect
  | .switch .. => throw .join
  | _ => throw .layout

def arm (ts : Types) (s : Facts) (w : Operand) (count j : Nat) : Test Facts := do
  let .var tag := w | return s
  let some (root,rows) := s.opened.lookup tag | return s
  unless count == rows.length do throw .layout
  let some row := rows[j]? | throw .layout
  let mut fields := s.fields
  let mut seen := []
  for (v,t,a,i) in ts.info.fields do
    unless t == tag && a == j do continue
    if seen.contains i then throw .use
    let some k := row[i]? | throw .layout
    fields := (v,root,8*(i+1),k)::fields
    seen := i::seen
  return {s with opened := s.opened.filter (·.1 != tag), fields}

def rename (ts : Types) (s : Facts) (ds : List Nat) (xs : List Operand) : Test Facts := do
  unless decide ds.Nodup && ds.length == xs.length do throw .join
  let mut t := s
  for (d,x) in ds.zip xs do
    match x with
    | .const n =>
      if let some k := (ts.info.joins.lookup d).bind IR.Kind.root then
        unless immediate ts.defs k n do throw .layout
        t ← t.bind d (.cell k)
    | .var i =>
      if let some k := t.roots.lookup i then t ← (t.retire i (.take i)).bind d k
      else unless t.scalar x do throw .use
  return t

def finish (ts : Types) (s : Facts) (result : Row) (id : Nat) (xs : List Operand) : Test Facts := do
  let some f := ts.fns[id]?.join | throw .call
  unless f.result == result do throw .layout
  move ts.defs s f.args xs

structure Certificate where
  logs : List (List Event)
  plan : PoolPlan
  checked : ∀ es ∈ logs, check [] es = some []
  covered : ∀ a ∈ plan.sites, ∃ es ∈ logs, Event.openCell a ∈ es
  /-- A site is one instruction for all paths. After a join the same variable can
  be an owned cell on one path and a shared one on another. -/
  owned : ∀ a ∈ plan.sites, ∀ es ∈ logs, Event.lookAt a.tag ∉ es

def validate (logs : List (List Event)) : Test Certificate := do
  let mut sites : List ParkSite := []
  for es in logs do
    for e in es do
      if let .openCell a := e then
        if let some b := sites.find? (fun b => b.tag == a.tag && b.root == a.root) then
          unless a.widths == b.widths do throw .layout
        else sites := a::sites
  if h : logs.all (fun es => check [] es == some []) then
    let raw := logs.flatten.filterMap fun | .openCell a => some a | _ => none
    if h' : sites.all raw.contains then
      let looked := logs.flatten.filterMap fun | .lookAt v => some v | _ => none
      if shared : sites.any (fun a => looked.contains a.tag) then throw .join
      else return ⟨logs,⟨sites⟩,fun es he => eq_of_beq (List.all_eq_true.mp h es he),by
        intro a ha
        have mem := List.contains_iff_mem.mp (List.all_eq_true.mp h' a ha)
        obtain ⟨e,he,eq⟩ := List.mem_filterMap.mp mem
        obtain ⟨es,hes,inList⟩ := List.mem_flatten.mp he
        cases e <;> simp at eq
        subst a
        exact ⟨es,hes,inList⟩,by
        intro a ha es hes inList
        exact shared (List.any_eq_true.mpr ⟨a,ha,List.contains_iff_mem.mpr
          (List.mem_filterMap.mpr ⟨_,List.mem_flatten.mpr ⟨es,hes,inList⟩,rfl⟩)⟩)⟩
  throw .certificate

namespace Budget

/-- A local refusal keeps its remaining balance. Only exhaustion returns none. -/
abbrev Job := ExceptT Reason (StateT Nat Option)

def pay (n : Nat := 1) : Job Unit := fun left =>
  if n ≤ left then some (.ok (),left-n) else none

def test (x : Test α) : Job α := fun left => some (x,left)

def blocks (ts : Types) : Nat → List Facts → List Ins → Job (List Facts)
  | _,ss,[] => pure ss
  | 0,_,_ => throw .join
  | n+1,ss,i::is => do
    let mut out := []
    for s in ss do
      pay 1
      match i with
      | .switch w cs ds =>
        unless s.scalar w do throw .use
        for ((c,ys),j) in cs.zipIdx do
          pay 1
          let next ← test (arm ts s w cs.length j)
          for t in ← blocks ts n [next] c do
            pay 1
            out := (← test (rename ts t ds ys))::out
      | _ => out := (← test (scan ts s i))::out
      if out.length > 512 then throw .join
    blocks ts n out is

def paths (ts : Types) (id : Nat) (result : Row) :
    Nat → Facts → List Ins → Last → Job (List (List Event))
  | 0,_,_,_ => throw .join
  | n+1,s,c,e => do
    let mut logs := []
    for t in ← blocks ts 4096 [s] c do
      pay 1
      if let .switch w cs := e then
        unless t.scalar w do throw .use
        for ((a,b),j) in cs.zipIdx do
          pay 1
          let next ← test (arm ts t w cs.length j)
          logs := (← paths ts id result n next a b) ++ logs
      else
        let u ← test <| match e with
          | .give xs => move ts.defs t result xs
          | .again xs => finish ts t result id xs
          | .call j xs => finish ts t result j xs
          | _ => throw .indirect
        unless u.roots.isEmpty do throw .use
        pay u.log.length
        logs := u.log.reverse :: logs
    return logs

def plan (ts : Types) (id : Nat) (f : Body) (a : Signature) : Job Certificate := do
  let s ← test (Facts.bindRow {} (List.range f.params) a.args)
  let logs ← paths ts id a.result 1000 s f.code f.last
  test (validate logs)

def run (n : Nat) (job : Job α) : Test α :=
  match job.run.run n with
  | some (x,_) => x
  | none => .error .join


mutual
def nodes : List Ins → Nat
  | [] => 0
  | i::is => one i + nodes is
def one : Ins → Nat
  | .switch _ cs _ => 1 + branches cs
  | _ => 1
def branches : (List (List Ins × List Operand)) → Nat
  | [] => 0
  | (c,_)::cs => 1 + nodes c + branches cs
end

mutual
def tailNodes : Last → Nat
  | .switch _ cs => 1 + endNodes cs
  | _ => 1
def endNodes : (List (List Ins × Last)) → Nat
  | [] => 0
  | (c,e)::cs => 1 + nodes c + tailNodes e + endNodes cs
end

def size (f : Body) := nodes f.code + tailNodes f.last

def atRate (k : Nat) (ts : Types) (id : Nat) (f : Body) (a : Signature) : Test Certificate :=
  run (k * size f) (plan ts id f a)

end Budget

/-- The optional owned version may be refused without dropping the ordinary one. -/
def localPlan := Budget.atRate 512

/-- Checked closures that return their captures in order. The declaration is
made while translating the body. A hand-written flag alone has no authority. -/
def checkUnpack (f : Body) (sig : IR.Sig) : Bool :=
  f.params == 2 && sig.captures == sig.result && !sig.captures.isEmpty &&
  f.results == sig.captures.length && f.code.length == f.results &&
  (match f.last with
   | .give ys => ys.length == f.results && (f.code.zip ys).zipIdx.all fun
      | ((.set v (.load (.var 0) off),.var w),i) => v == w && off == 8*(i+1)
      | _ => false
   | _ => false)

structure Report where
  bodies : Array Body
  plans : Array (Option PoolPlan)
  originals : Array Nat
  candidates : Nat
  rejected : Nat
  blocked : Nat
  guarded : Nat
  reasons : List Reason

def Report.origin (r : Report) (i : Nat) := r.originals.getD i i

/-- Intern a direct specialization at the point where its arguments are
transferred. Closures always carry the ordinary index. -/
structure Copies where
  ids : Array (Option Nat) := #[]
  queue : Array Nat := #[]
  guarded : Nat := 0
  deriving Inhabited

structure Context where
  ts : Types
  mode : IR.Mode
  entryParams : Option Nat

def target (ctx : Context) (j : Nat) (xs : List Operand) (tail : Bool) : StateM Copies Nat := do
  let some sig := ctx.ts.fns[j]?.join | return j
  if ctx.mode == .borrow then
    unless xs.length == sig.args.length do return j
    let mut guarded := false
    for (k,x) in sig.args.zip xs do
      let some key := k | continue
      match x with
      | .const v => unless immediate ctx.ts.defs key v do return j
      | .var v =>
        unless tail && ctx.entryParams.any (v < ·) do return j
        guarded := true
    if guarded then modify fun s => {s with guarded := s.guarded+1}
  if let some k := (← getThe Copies).ids[j]?.join then return k
  let k := ctx.ts.fns.size + (← getThe Copies).queue.size
  modify fun s =>
    let ids := if s.ids.isEmpty then Array.replicate ctx.ts.fns.size none else s.ids
    {s with ids := ids.setIfInBounds j (some k), queue := s.queue.push j}
  return k

mutual
def direct (ctx : Context) : List Ins → StateM Copies (List Ins)
  | [] => pure []
  | i::is => do
    let a ← match i with
      | .call ds j xs => do pure (Ins.call ds (← target ctx j xs false) xs)
      | .switch w cs ds => do pure (Ins.switch w (← directCases ctx cs) ds)
      | _ => pure i
    return a::(← direct ctx is)
def directCases (ctx : Context) : List (List Ins × List Operand) → StateM Copies (List (List Ins × List Operand))
  | [] => pure []
  | (c,xs)::cs => do return (← direct ctx c,xs)::(← directCases ctx cs)
end

mutual
def exit (ctx : Context) : Last → StateM Copies Last
  | .call j xs => do return .call (← target ctx j xs true) xs
  | .switch w cs => do return .switch w (← exits ctx cs)
  | e => pure e
def exits (ctx : Context) : List (List Ins × Last) → StateM Copies (List (List Ins × Last))
  | [] => pure []
  | (c,e)::cs => do return (← direct ctx c,← exit ctx e)::(← exits ctx cs)
end

def version (ctx : Context) (f : Body) : StateM Copies Body := do
  return {f with code := ← direct ctx f.code, last := ← exit ctx f.last}

def ownership (info : IR.Info) : Option Signature := do
  let sig := info.sig
  guard (sig.role == .internal || sig.role == .recursive)
  let args := sig.args.map IR.Kind.root
  let result := sig.result.map IR.Kind.root
  guard ((args ++ result).any Option.isSome)
  return ⟨args,result⟩

-- Reverse dependencies serve both version selection and entry diagnostics.
-- The extra vertex joins all indirect calls to potential closure entries.
mutual
def uses (hub : Nat) : List Ins → List Nat → List Nat
  | [], acc => acc
  | .call _ j _::l, acc => uses hub l (j::acc)
  | .callPtr ..::l, acc => uses hub l (hub::acc)
  | .switch _ cs _::l, acc => uses hub l (armUses hub cs acc)
  | _::l, acc => uses hub l acc
def armUses (hub : Nat) : List (List Ins × List Operand) → List Nat → List Nat
  | [], acc => acc
  | (code,_)::l, acc => armUses hub l (uses hub code acc)
end

mutual
def exitsTo (hub : Nat) : Last → List Nat → List Nat
  | .call j _, acc => j::acc
  | .callPtr .., acc => hub::acc
  | .switch _ cs, acc => endUses hub cs acc
  | _, acc => acc
def endUses (hub : Nat) : List (List Ins × Last) → List Nat → List Nat
  | [], acc => acc
  | (code,e)::l, acc => endUses hub l (exitsTo hub e (uses hub code acc))
end

def users (fs : Array Body) (closure : Nat → Bool) : Array (List Nat) := Id.run do
  let hub := fs.size
  let mut edges := Array.replicate (hub+1) []
  for (b,i) in fs.toList.zipIdx do
    for j in exitsTo hub b.last (uses hub b.code []) do
      edges := edges.modify j (i :: ·)
    if closure i then edges := edges.modify i (hub :: ·)
  return edges

/-- Ordinary signatures are always available. Check each proposed linear
signature against the others, without inspecting any caller or guessing
the target of an indirect call. Materialize only requested versions. -/
def specialize (fs : Array Body) (exports : List (String × Nat)) (infos : Array IR.Info)
    (layouts : List (String × List (List IR.Kind))) (skip : Array Bool := #[]) : Except String Report := do
  unless infos.size == fs.size && decide (layouts.map Prod.fst).Nodup do throw "Check: invalid declarations"
  let defs := layouts.map fun (k,rs) => (k,rs.map fun r => r.map IR.Kind.root)
  let mut captures := #[]
  for (f,i) in fs.toList.zipIdx do
    let info := infos[i]!
    unless (f.params,f.results) == (info.sig.args.length,info.sig.result.length) do
      throw s!"Check: signature {i}"
    if info.unpack then
      unless info.sig.role == .closure && checkUnpack f info.sig do throw s!"Check: capture {i}"
    captures := captures.push (if info.unpack then some (info.sig.captures.map IR.Kind.root) else none)
  let mut ts : Types := {defs, fns := infos.map ownership, captures}
  let n := (ts.fns.filter Option.isSome).size
  ts := {ts with fns := ts.fns.mapIdx fun i sg => if skip[i]?.getD false then none else sg}
  let mut reasons := []
  let mut plans := Array.replicate fs.size none
  -- Only direct callers can lose a previously valid local plan. Each
  -- removed signature schedules its reverse edges once.
  let edges := users fs (fun _ => false)
  let mut todo := (List.range fs.size).toArray
  let mut queued := Array.replicate fs.size true
  let mut live := ts.fns
  for k in [:fs.size + edges.foldl (fun n xs => n+xs.length) 0] do
    let some i := todo[k]? | break
    queued := queued.setIfInBounds i false
    let some a := live[i]?.join | continue
    match localPlan {ts with info := infos[i]!, fns := live} i fs[i]! a with
    | .ok p => plans := plans.setIfInBounds i (some p.plan)
    | .error e =>
      reasons := e::reasons
      live := live.setIfInBounds i none
      for j in edges[i]?.getD [] do
        if !queued[j]?.getD true && live[j]?.join.isSome then
          queued := queued.setIfInBounds j true
          todo := todo.push j
  ts := {ts with fns := live}
  let mut state : Copies := {}
  let mut bodies := #[]
  let mut active := Array.replicate fs.size none
  let mut originals := (List.range fs.size).toArray
  let publicIds := exports.foldl (fun a e => a.setIfInBounds e.2 true) (Array.replicate fs.size false)
  for (f,i) in fs.toList.zipIdx do
    let entry := infos[i]!.sig.role == .entry && publicIds[i]?.getD false && f.code.isEmpty
    let (b,s) := (version ⟨ts,.borrow,if entry then some f.params else none⟩ f).run state
    bodies := bodies.push b
    state := s
  for k in [:n] do
    let some j := state.queue[k]? | break
    let (b,s) := (version ⟨ts,.own,none⟩ fs[j]!).run state
    bodies := bodies.push b
    originals := originals.push j
    active := active.push plans[j]!
    state := s
  let left := (ts.fns.filter Option.isSome).size
  return ⟨bodies,active,originals,n,n-left,left-state.queue.size,state.guarded,reasons⟩

end Surface.Wasm.Pool
