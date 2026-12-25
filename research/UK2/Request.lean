import research.UK2.Derive
namespace UK2

-- The context is newest first; each type is checked in its older suffix.
structure Request where
  ctx : Ctx
  expected : Expr
  deriving BEq

def Request.form (q : Request) (d : Env) (closed : Bool := true) : E Unit := do
  d.audit closed
  let mut g : Ctx := []
  for b in q.ctx.reverse do
    discard <| sortLevel (← infer d 512 false g b.ty).ty
    b.validate d.data
    g := b::g
  discard <| sortLevel (← infer d 512 false g q.expected).ty

-- Concurrent obligations share a context. Charge the whole batch before
-- discharging any of its slots. Branches of one elim remain alternatives.
structure Part where
  expected : Expr
  term : Expr

def Request.measureAt (limit : Nat) (q : Request) (d : Env) (t : Expr) (closed : Bool) : E Uses := do
  q.form d closed
  let p ← infer d limit true q.ctx t
  same p.ty q.expected
  return p.use

abbrev Request.measure := Request.measureAt 512

def resources (d : Env) (g : Ctx) := g ++ d.globals.map Entry.binding

abbrev Budgeted (frame : Ctx) :=
  {u : Uses // ∀ i : Fin frame.length, YutaUsage.Fits (frame.get i).mode (u i.val)}

def measureParts (limit : Nat) (d : Env) (g : Ctx) (closed : Bool) :
    Uses → List Part → E Uses
  | total,[] => .ok total
  | total,p::ps => do
    let next ← Request.measureAt limit ⟨g,p.expected⟩ d p.term closed
    measureParts limit d g closed (fun i => total i + next i) ps

def batchAt (limit : Nat) (d : Env) (g : Ctx) (parts : List Part) (closed : Bool := true) :
    E (Budgeted (resources d g)) := do
  if parts.isEmpty then throw "empty batch"
  let total ← measureParts limit d g closed (fun _ => 0) parts
  let frame := resources d g
  if ok : ∀ i : Fin frame.length, YutaUsage.Fits (frame.get i).mode (total i.val) then
    return ⟨total,ok⟩
  throw "binder usage"

abbrev checkBatch (d : Env) (g : Ctx) (parts : List Part) (closed := true) :=
  batchAt 512 d g parts closed

def Request.inspect (q : Request) (d : Env) (t : Expr) (closed : Bool) : E Unit := do
  discard <| checkBatch d q.ctx [⟨q.expected,t⟩] closed

def Request.check (q : Request) (d : Env) (t : Expr) := q.inspect d t true

-- A timeout proves neither acceptance nor rejection. Keep legacy E APIs
-- at the boundary and issue a witness only for a successful batch.
inductive Verdict (α : Type) where
  | accepted (value : α)
  | rejected (reason : String)
  | unknown (reason : String)

def classify {α : Type} : E α → Verdict α
  | .ok x => .accepted x
  | .error msg =>
    if msg == checkingExhausted || msg == conversionExhausted then
      .unknown msg
    else .rejected msg

def Request.assess (q : Request) (d : Env) (t : Expr) (limit := 512) :
    Verdict {v // batchAt limit d q.ctx [⟨q.expected,t⟩] true = .ok v} :=
  match batchAt limit d q.ctx [⟨q.expected,t⟩] true with
  | .ok v => .accepted ⟨v,rfl⟩
  | .error msg => classify (.error msg)

-- Conditional only. This path cannot issue a Solution.
def Request.checkOpen (q : Request) (d : Env) (t : Expr) := q.inspect d t false

structure Reduction (d : Env) (q : Request) (source : Expr) where
  term : Expr
  computed : step source = some term ∨ ∃ n, norm n source = .ok term
  before : Budgeted (resources d q.ctx)
  after : Budgeted (resources d q.ctx)
  original : checkBatch d q.ctx [⟨q.expected,source⟩] = .ok before
  result : checkBatch d q.ctx [⟨q.expected,term⟩] = .ok after
  bound : ∀ i : Fin (resources d q.ctx).length, ∀ c : Fin 2,
    YutaUsage.rank ((after.val i.val).get c) ≤ YutaUsage.rank ((before.val i.val).get c)

-- Rejecting a source is final. Normalizing it first would let a dead
-- argument hide a duplicated linear input.
def Request.reduction (q : Request) (d : Env) (t : Expr) (fuel : Nat) (single := false) :
    E (Reduction d q t) := do
  match src : checkBatch d q.ctx [⟨q.expected,t⟩] with
  | .error e => throw e
  | .ok pre =>
    let value ← (show E {u // step t = some u ∨ ∃ n, norm n t = .ok u} from do
      if single then
        match h : step t with
        | none => throw "no head reduction"
        | some v => return ⟨v,Or.inl h⟩
      else
        match h : norm fuel t with
        | .error e => throw e
        | .ok v => return ⟨v,Or.inr ⟨fuel,h⟩⟩)
    let u := value.val
    match dst : checkBatch d q.ctx [⟨q.expected,u⟩] with
    | .error e => throw e
    | .ok post =>
      if bound : ∀ i : Fin (resources d q.ctx).length, ∀ c : Fin 2,
          YutaUsage.rank ((post.val i.val).get c) ≤ YutaUsage.rank ((pre.val i.val).get c) then
        return ⟨u,value.property,pre,post,src,dst,bound⟩
      throw "increased demand"

def Request.reduce (q : Request) (d : Env) (t : Expr) (fuel : Nat) (single := false) :
    E Expr := (q.reduction d t fuel single).map Reduction.term

-- Typed substitution through beta. The argument and body are checked
-- together so their individual context slices need not be guessed.
def Request.cut (q : Request) (d : Env) (b : Binder) (body arg : Expr) : E Expr :=
  q.reduce d (.app (.lam .once b.mode b.ty body) arg) 1 true

-- The proof of acceptance is indexed by both the environment and the goal.
abbrev Solution (d : Env) (q : Request) := {t : Expr // q.check d t = .ok ()}

def Request.fill (q : Request) (d : Env) (t : Expr) : E (Solution d q) :=
  match h : q.check d t with
  | .ok _ => .ok ⟨t,h⟩
  | .error e => .error e

-- Opaque definitions can change without a type change. Compare full ordered
-- declarations and bodies; even a hit is rechecked in the receiving context.
structure Receipt where
  env : Env
  goal : Request
  proof : Solution env goal

def Receipt.replay (r : Receipt) (d : Env) (q : Request) : E (Solution d q) := do
  unless r.env == d && r.goal == q do throw "stale dependency or goal"
  q.fill d r.proof.val

-- A continuation can reject an otherwise well-typed prefix when a later
-- dependent field or the final resource check fails.
private abbrev Search := StateM Nat (Option Expr)
private abbrev TryTerm := Expr → Search

private def tryNext (accept : TryTerm) (x : Expr) : Search := do
  let n+1 ← get | return none
  set n
  accept x

private def fields (go : Expr → TryTerm → Search) (make : List Expr → Option Expr)
    (accept : TryTerm) : List Binder → List Expr → Search
  | [],seen => do
    let some t := make seen.reverse | return none
    tryNext accept t
  | b::bs,seen => go (subst seen b.ty) fun x =>
      fields go make accept bs (x::seen)

private def propose (d : Env) : Nat → Ctx → Expr → List Expr → TryTerm → Search
  | depth,g,a,seeds,accept => do
    let n+1 ← get | return none
    set n
    let typed := fun x => do
      let p ← infer d 512 false g x
      same p.ty a
    let candidates := seeds ++ (List.range g.length).map Expr.var ++
      d.globals.map (fun e => Expr.global e.name)
    for x in candidates do
      if (typed x).isOk then
        if let some t ← tryNext accept x then return some t
    let fuel+1 := depth | return none
    let .ok ty := norm 96 a | return none
    match ty with
    | .pi k b x y =>
      propose d fuel (⟨b,x⟩::g) y [] (fun body => tryNext accept (.lam k b x body))
    | .sigma b c x y =>
      fields (fun field => propose d fuel g field []) (fun xs =>
        match xs with
        | [u,v] => some (.pack ty u v)
        | _ => none) accept [⟨b,x⟩,⟨c,y⟩] []
    | .fam id ix =>
      let .ok f := family d id | return none
      for (row,j) in f.rows.zipIdx do
        let next := fun field => propose d fuel g field ix
        let candidate ← fields next (fun xs => some (.intro id j xs)) (fun t => do
          if (typed t).isOk then accept t else return none)
          (row.fields.map (Field.binding id)) []
        if candidate.isSome then return candidate
      return none
    | _ => return none

def Request.solve (q : Request) (d : Env) (depth : Nat) (hints : List Expr := [])
    (budget : Nat := 4096) : E (Option (Solution d q)) := do
  q.form d
  for t in hints do
    if let .ok cert := q.fill d t then return some cert
  if depth == 0 then return none
  let search := propose d depth q.ctx q.expected [] fun t => do
    if (q.check d t).isOk then return some t
    return none
  let (some t,_) := search.run budget | return none
  return some (← q.fill d t)

theorem checked {d : Env} {q : Request} (s : Solution d q) :
    q.check d s.val = .ok () := s.property
end UK2
