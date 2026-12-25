import research.UK2.Normalization
import research.UK3.Action
import research.UK25.Projection

/-! A call-by-value evaluator for closed terms. `UK2.norm` also normalizes
under binders, and it does so before it knows the arguments. That is what
comparing open types needs, but on a closed call it can take exponential time.
Here a function body runs only once its arguments are known, and the variables
live in an environment, so nothing is copied.

The result is a kernel term again (`quote`). `ClosedLaws` proves that the
kernel's own reduction reaches it. -/
namespace UK3.Closed
open UK2 UK2.Expr
open YutaUsage (Mode Calls)

inductive Val where
  | node (key : String) (tag : Nat) (args : List Val)
  | pair (s x y : Val)
  | fn (env : List Val) (k : Calls) (b : Mode) (a t : Expr)
  /-- Not computed: a type, or something that does not exist at run time. -/
  | later (env : List Val) (t : Expr)
  deriving Inhabited

mutual
def quote : Val → Expr
  | .node k j xs => .intro k j (quotes xs)
  | .pair s x y => .pack (quote s) (quote x) (quote y)
  | .fn g k b a t => run (scope g) (.lam k b a t)
  | .later g t => run (scope g) t
def quotes : List Val → List Expr
  | [] => []
  | v::vs => quote v :: quotes vs
/-- The environment as a substitution. -/
def scope : List Val → Sub
  | [] => .var
  | v::g => fun | 0 => quote v | i+1 => scope g i
end

/-- Which fields of a constructor exist at run time. -/
def lives (d : Env) (key : String) (tag : Nat) : List Bool :=
  match d.families.lookup key with
  | some (_,f) => ((f.rows[tag]?).map fun r => r.fields.map fun x => (x.binding key).mode.live).getD []
  | none => []

def argument (go : Expr → E Val) (g : List Val) (live : Bool) (x : Expr) : E Val :=
  if live then go x else .ok (.later g x)

def arguments (go : Expr → E Val) (g : List Val) : List Expr → List Bool → E (List Val)
  | [],_ => .ok []
  | x::xs,bits => do
    let v ← argument go g (bits.headD true) x
    let vs ← arguments go g xs bits.tail
    return v::vs

/-- Give an arm its fields, each recursive one followed by its result. -/
def feed (call : Val → Val → E Val) (again : Val → E Val) : Val → List (Val × Bool) → E Val
  | f,[] => .ok f
  | f,(x,r)::xs => do
    let f ← call f x
    if r then
      let y ← again x
      let f ← call f y
      feed call again f xs
    else feed call again f xs

/-- `ev` runs a body in an environment. -/
def call (ev : List Val → Expr → E Val) (f x : Val) : E Val :=
  match f with
  | .fn g _ _ _ t => ev (x::g) t
  | _ => throw "expected a function"

mutual
def eval (d : Env) : Nat → List Val → Expr → E Val
  | 0,_,_ => throw conversionExhausted
  | n+1,g,t => match t with
    | .var i => match g[i]? with
      | some (.later h u) => eval d n h u
      | some v => .ok v
      | none => throw "not a closed term"
    | .lam k b a t => .ok (.fn g k b a t)
    | .univ _ | .pi .. | .sigma .. | .fam .. => .ok (.later g t)
    | .global k => throw s!"{k} is still a name"
    | .app f x => do
      let f ← eval d n g f
      let live := match f with | .fn _ _ b _ _ => b.live | _ => true
      let x ← argument (eval d n g) g live x
      call (eval d n) f x
    | .pack s x y => do
      let (l,r) := match s with | .sigma b c _ _ => (b.live,c.live) | _ => (true,true)
      let x ← argument (eval d n g) g l x
      let y ← argument (eval d n g) g r y
      return .pair (.later g s) x y
    | .split x _ t => do
      match ← eval d n g x with
      | .pair _ x y => eval d n (y::x::g) t
      | _ => throw "expected a pair"
    | .intro k j xs => do return .node k j (← arguments (eval d n g) g xs (lives d k j))
    | .elim k p m bs x => do dispatch d n g k p m bs (← eval d n g x)

/-- Case analysis on a value, with its recursive calls. -/
def dispatch (d : Env) : Nat → List Val → String → List (List Bool) → Expr → List Expr → Val → E Val
  | 0,_,_,_,_,_,_ => throw conversionExhausted
  | n+1,g,k,p,m,bs,v => match v with
    | .later h u => do
      match ← eval d n h u with
      | .later .. => throw "expected a constructor"
      | v => dispatch d n g k p m bs v
    | .node l j xs =>
      if k = l then
        match bs[j]?,p[j]? with
        | some b,some bits =>
          if bits.length = xs.length then do
            feed (call (eval d n)) (dispatch d n g k p m bs) (← eval d n g b) (xs.zip bits)
          else throw "route length"
        | _,_ => throw "coverage"
      else throw "wrong subject"
    | _ => throw "expected a constructor"
end

/-- Neither limit is ever met by a checked term that fits in memory: checked
terms terminate (`UK3.checkedStrong`), and the result does not depend on it. -/
def enough : Nat := 1 <<< 40

/-- The kernel's normal form of a closed term. The last step is for what was
left alone: types, and fields that do not exist at run time. -/
def normalize (d : Env) (t : Expr) : E Expr := do
  let u := quote (← eval d enough [] t)
  if normal u then return u else norm enough u

end UK3.Closed
