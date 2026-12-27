import research.Right.Recorded

/-! Driver for the rule in Recorded.lean. Only forms containing a lambda
need a new dispatch. Lambda-free subtrees use the original reader. The test
language uses monomorphic functions, explicit let types and ordinary matches.
Unsupported forms fail closed. No use of later, called or a waiting name. -/
namespace Right.Recorded
open Surface Surface.Reread UK2

/-- Stand-in for the producer while the compiler has no recording API.
Compile the occurrence in the current environment, not its use site.
The value returned by this procedure receives exactly the same checks as
a corrupted record from the tests. -/
def propose : Offer := fun p ps b a v c => do
  let scope : Scope := {
    mods := v.mods, tps := v.tps, law := v.law
    vars := v.vars.map fun (k,x,_) => (k,x)}
  let w := {v.w with env := {v.w.env with toEnv := c.env}}
  let g ← settleIn w.defs c.facts a
  let (t,_) ← (Surface.lambda scope p ps b g).run w
  return t

inductive Mode where
  | strict | first | early | untyped
  deriving Repr, BEq

/-- Controls differ from the real rule only in the indicated step. The
early variant exposes a let name in its own RHS, shadowing an outer name. -/
def useRecord (mode : Mode) (offer : Offer) (readBody : ReadBody) (binder : Option String)
    (p : Pos) (ps : List Surface.Param) (body : Syn) (a : Expr) : R Expr := do
  if mode == .strict then return ← recorded offer readBody p ps body a
  let t ← ofE (offer p ps body a (← read) (← get))
  unless mode == .untyped do typed p a t
  let action := verify (if mode == .first then .first else .all) readBody body ps a t
  match mode,binder with
  | .early,some x => localCheck (within [(x,t,a)] action)
  | _,_ => localCheck action
  return t

abbrev Walk := Syn → Option Expr → Option String → R (Expr × Expr)

def require (go : Walk) (x : Syn) (a : Expr) (binder : Option String := none) : R Expr := do
  let (t,b) ← go x (some a) binder
  unless b == a do
    unless (← settle b) == (← settle a) do wrong x.pos "wrong type"
  return t

def walk (mode : Mode) (offer : Offer) : Nat → Walk
  | 0 => fun _ _ _ => tooDeep
  | n+1 => fun e want binder => do
    if noFn e then return ← term deep e want
    let go := walk mode offer n
    match e with
    | .lam p ps b =>
      let some a := want | wrong p "missing expected type"
      let t ← useRecord mode offer (fun x g => require go x g) binder p ps b a
      return (t,a)
    | .call p f args =>
      if let .name _ x [] := f then
        if isUpper x then
          let some a := want | wrong p "constructor needs expected type in driver"
          let .fam k ix ← settle a | wrong p "not a family"
          let some inst := (← read).w.instOf k ix | wrong p "no instance"
          let some (_,j) := inst.ctors.find? (·.1 == x) | wrong p "wrong constructor"
          let some row := (← ofE (family (← get).env k)).rows[j]? | wrong p "no row"
          unless row.fields.length == args.length do wrong p "arity"
          let mut seen := []
          for (field,arg) in row.fields.zip args do
            seen := (← require go arg (subst seen (field.binding k).ty)) :: seen
          return (.intro k j seen.reverse,.fam k (row.result.map (subst seen)))
      let (f,a) ← go f none none
      let mut t := f
      let mut ty := a
      for x in args do
        let .pi _ _ d b ← settle ty | wrong p "not a function"
        let y ← require go x d
        t := .app t y
        ty := subst [y] b
      return (t,ty)
    | .bind p _ pat ann x b =>
      let bound := match pat with | .var _ k => some k | _ => none
      let (t,a) ← match ann with
        | none => go x none bound
        | some ty => do
          unless noFn ty do wrong p "lambda in annotation"
          let a ← Reread.type deep ty
          pure (← require go x a bound,a)
      let some vars ← bindPat deep pat t a | wrong p "pattern"
      within vars (go b want none)
    | .cases p x eq arms =>
      unless eq.isEmpty do wrong p "named match equation"
      let (t,a) ← go x none none
      let split := arms.any (·.1 matches .ctor ..)
      for (pat,b) in arms do
        if let some vars ← bindPat deep pat t a then
          if split && (pat matches .var .. | .wild _) then
            if let .fam k ix ← settle a then
              let u ← settle t
              unless u matches .intro .. do openUp u (.fam k ix)
          return ← within vars (go b want none)
      wrong p "no matching arm"
    | .tuple p x y =>
      let some a := want | wrong p "pair needs expected type"
      let .sigma m k d b ← settle a | wrong p "not a pair"
      let some e := x.ty | wrong p "missing field"
      let u ← require go e d
      return (.pack (.sigma m k d b) u (← require go y (subst [u] b)),a)
    | _ => wrong e.pos "unsupported form containing lambda"

def readWith (mode : Mode) (offer : Offer) : ReadBody :=
  fun e a => require (walk mode offer deep) e a

/-- Compare one declaration against a kernel already built, possibly from
different text. The outer check always covers every argument. -/
def compareOne (mode : Mode) (offer : Offer) (ms : List Module) (w : World)
    (name : String := "test") : Err Unit := do
  let some mod := ms.find? (·.name == "M") | throw "missing M"
  let some (_,decl) := Meaning.body ms "M" name | throw "missing declaration"
  let some b := decl.body | throw "missing body"
  let some (e : FnEntry) := w.fns.lookup ("M." ++ name) | throw "missing entry"
  let .done f := e.state | throw "not done"
  let some t := w.defs.lookup f.key | throw "no kernel term"
  let v := viewOf ms w mod e.tps f.law
  match verify .all (readWith mode offer) b decl.params f.ty t v (startOf w) with
  | .ok _ => return ()
  | .error (.wrong msg) => throw msg
  | .error _ => throw "unexpected stop"

def load (src : String) : Err (List Module × World) := do
  let ms ← parse "example" src
  let b ← Surface.build ms
  return (← b.world.written ms,{b.world with defs := running b.world})

end Right.Recorded
