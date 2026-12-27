import Yuta.Surface.Certify

/-! A local, untrusted kernel witness. The reader is a parameter so that the
rule is independent of how nested occurrences get their own witnesses. -/
namespace Right.Recorded
open Surface Surface.Reread UK2

abbrev ReadBody := Syn → Expr → R Expr

/-- The occurrence is requested in its current lexical environment, before
introducing the argument. A producer must instantiate its telescope here.
The producer gets no state-writing capability. -/
abbrev Offer := Pos → List Surface.Param → Syn → Expr → View → Case → E Expr

/-- Experiments only. The actual rule below always uses all arguments. -/
inductive Test where
  | all | first
  deriving BEq, Repr

/-- Same binder order as enter. The source reader sees the arguments but
never the candidate. The candidate is only on the left of the comparison.
In particular, reading a case again does not choose another witness for this
lambda. The result of a nested check cannot export its local equations. -/
def verify (test : Test) (readBody : ReadBody) (body : Syn) :
    List Surface.Param → Expr → Expr → R Unit
  | [],a,t => inAll do
    let r ← readBody body a
    unless ← equalAt deep a t r do wrong body.pos "recorded body differs"
  | x::xs,a,t => do
    let .pi _ _ d b ← settle a | wrong x.pos "missing binder"
    let c ← fresh d
    if test == .first then
      -- Negative control, used only for N with Z as its first constructor.
      let .fam k [] ← settle d | wrong x.pos "control expects N"
      learn c (.intro k 0 [])
    within [(nameOf x,c,d)] (verify test readBody body xs (subst [c] b) (.app t c))

/-- Run a private check. Only success is exported, no counters, facts or
local variables. In particular a stop cannot skip a check in the caller. -/
def localCheck (x : R Unit) : R Unit := fun v c =>
  match x v c with
  | .ok _ => .ok ((),c)
  | .error (.wrong msg) => .error (.wrong msg)
  | .error _ => .error (.wrong "unfinished local check")

/-- Check the scope and kernel type BEFORE allocating any new name. Comparing
only applications misses a wrong domain, even for constant functions. -/
def typed (p : Pos) (a t : Expr) : R Unit := do
  let i ← ofE (UK2.infer (← get).env UK2.limit false [] t)
  unless ← equal deep (← settle i.ty) (← settle a) do wrong p "wrong recorded type"

/-- The only publication point. The returned term may replace this occurrence
in the caller. It is never installed as a definition in the world. -/
def recorded (offer : Offer) (readBody : ReadBody) (p : Pos) (ps : List Surface.Param)
    (body : Syn) (a : Expr) : R Expr := do
  let v ← read
  let c ← get
  unless c.waiting.isEmpty do wrong p "unexpected waiting name"
  let t ← ofE (offer p ps body a v c)
  typed p a t
  localCheck (verify .all readBody body ps a t)
  return t

end Right.Recorded
