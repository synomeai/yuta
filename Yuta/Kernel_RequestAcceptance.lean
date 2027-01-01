import Yuta.Kernel_Environment
namespace Yuta.Term

-- The context is newest first; each type is checked in its older suffix.
structure Request where
  ctx : Ctx
  expected : Expr
  deriving BEq

def Request.form (q : Request) (d : Env) (closed : Bool := true) : E Unit := do
  d.audit closed
  let mut g : Ctx := []
  for b in q.ctx.reverse do
    discard <| sortLevel (← infer d limit false g b.ty).ty
    b.validate d.data
    g := b::g
  discard <| sortLevel (← infer d limit false g q.expected).ty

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

abbrev Request.measure := Request.measureAt limit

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
  batchAt limit d g parts closed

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

def Request.assess (q : Request) (d : Env) (t : Expr) (limit := Yuta.Term.limit) :
    Verdict {v // batchAt limit d q.ctx [⟨q.expected,t⟩] true = .ok v} :=
  match batchAt limit d q.ctx [⟨q.expected,t⟩] true with
  | .ok v => .accepted ⟨v,rfl⟩
  | .error msg => classify (.error msg)

-- Conditional only. This path cannot issue a Solution.
def Request.checkOpen (q : Request) (d : Env) (t : Expr) := q.inspect d t false

-- The proof of acceptance is indexed by both the environment and the goal.
abbrev Solution (d : Env) (q : Request) := {t : Expr // q.check d t = .ok ()}

def Request.fill (q : Request) (d : Env) (t : Expr) : E (Solution d q) :=
  match h : q.check d t with
  | .ok _ => .ok ⟨t,h⟩
  | .error e => .error e

end Yuta.Term
