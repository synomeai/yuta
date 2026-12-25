import research.UKModel.Coverage

namespace UKModel.Lower
open UK2 UK2.Expr

def target (w : World) (name : String) : E Expr := do
  let some a := w.goals.lookup name | throw s!"unknown goal {name}"
  return a

def specialize (a : Expr) (args : List Expr) : E Expr :=
  args.foldlM (fun t x => do
    let .pi _ _ _ b := t | throw "too many arguments"
    return subst [x] b) a

-- Recheck only against the receiver's goal. The producer never chooses the
-- type under which its output is recorded.
def certify (w : World) (name : String) (t : Expr) : E Part := do
  let r ← receipt w name t
  return ⟨r.ty,r.solution.val⟩

-- Structural replacement beneath binders, with the pattern and its
-- replacement both relative to the outer context.
partial def replaceAt (x y : Expr) (depth : Nat) (e : Expr) : Expr :=
  if e == lift depth x then lift depth y else
  let go := replaceAt x y depth
  let under := replaceAt x y (depth+1)
  match e with
  | .pi k b a t => .pi k b (go a) (under t)
  | .lam k b a t => .lam k b (go a) (under t)
  | .sigma b c a t => .sigma b c (go a) (under t)
  | .app f v => .app (go f) (go v)
  | .pack a u v => .pack (go a) (go u) (go v)
  | .split v m b => .split (go v) (under m) (replaceAt x y (depth+2) b)
  | .fam i vs => .fam i (vs.map go)
  | .intro i j vs => .intro i j (vs.map go)
  | .elim i r m bs v => .elim i r (go m) (bs.map go) (go v)
  | t => t

def abstractAt (x goal : Expr) := replaceAt (lift 1 x) (.var 0) 0 (lift 1 goal)

-- Transport a proof of C[y] back to C[x] along e : x = y.
def backward (key : String) (a ctx e body : Expr) : Expr :=
  let c := lam .many .index a ctx
  let m := lam .many .index a (lam .many .index a
    (lam .many .index (fam key [.var 1,.var 0])
      (pi .once lin (app (lift 3 c) (.var 1)) (app (lift 4 c) (.var 3)))))
  let base := lam .once .index a (lam .once lin (app (lift 1 c) (.var 0)) (.var 0))
  app (elim key [[false]] m [base] e) body

partial def byConversion (w : World) (a : Expr) : E Expr := do
  match ← norm 96 a with
  | .fam key [x,y] =>
    unless w.equalities.any (·.2 == key) do throw "not an equality"
    same x y
    return reflAt key x
  | .sigma b c x y =>
    let left ← byConversion w x
    return pack (.sigma b c x y) left (← byConversion w (subst [left] y))
  | _ => throw "open goal"

def useEquality (w : World) (goal proof eq : Expr) : E Expr := do
  let .fam k [x,y] := eq | throw "expected equality"
  let some (a,_) := w.equalities.find? (·.2 == k) | throw "not equality"
  let ctx := abstractAt x goal
  let body ← byConversion w (subst [y] ctx)
  return backward k a ctx proof body

def unary (w : World) (name : String) : E Part := do
  let .pi _ _ (.fam key []) (.fam eq [.app fn (.var 0),rhs]) ← target w name
    | throw "expected equality of unary fold"
  let some (a,_) := w.equalities.find? (·.2 == eq) | throw "not equality"
  let spec := lam .once lin (.fam key []) rhs
  let part ← foldAgreement w.d key eq a fn spec
  certify w name part.term

def simplify (w : World) (name : String) (lemmaPart : Part) : E Part := do
  let .pi _ b a body ← target w name | throw "expected function"
  let .pi _ _ _ eq := lemmaPart.expected | throw "expected unary lemma"
  let t ← useEquality w body (app lemmaPart.term (.var 0)) eq
  certify w name (lam .once b a t)


def openPi : Expr → Ctx × Expr
  | .pi _ b a u =>
    let (g,t) := openPi u
    (g ++ [⟨b,a⟩],t)
  | t => ([],t)

def closeLam (g : Ctx) (body : Expr) :=
  g.foldl (fun t b => lam .once b.mode b.ty t) body

-- Project a nested conjunction by splitting its witness. Any weakening
-- is still charged by UK2. At a leaf, try transport followed by conversion.
partial def projectEvidence (w : World) (a goal : Expr) : E Expr := do
  match a with
  | .sigma _ _ l r =>
    let next := lift 2 goal
    match projectEvidence w (lift 1 r) next with
    | .ok p => return .split (.var 0) (lift 1 goal) p
    | .error _ =>
      let p ← useEquality w next (.var 1) (lift 2 l)
      return .split (.var 0) (lift 1 goal) p
  | _ => useEquality w goal (.var 0) a

def projectInvariant (w : World) (name : String) : E Part := do
  let (g,body) := openPi (← target w name)
  let ⟨_,.fam k ix⟩::rest := g | throw "expected predicate"
  let f ← family w.d k
  unless ix == (List.range rest.length).reverse.map Expr.var do throw "index order"
  let m := g.foldl (fun t b => lam .many .index b.ty t) body
  let goals ← obligations w.d [] k .inspect m
  let bs ← (goals.zip f.rows.zipIdx).mapM fun (goal,row,j) => do
    let b::_ := goal.scope.ctx | throw "empty evidence"
    let want ← norm 96 (goal.scope.goal k j row m)
    projectEvidence w (← norm 96 (lift 1 b.ty)) want
  let arms := (goals.zip bs).map fun (goal,p) => goal.scope.abstractBody p
  certify w name (closeLam g (elim k (Selection.inspect.routes f) m arms (.var 0)))

-- Search for a constructor witness. Case split at the first non-recursive
-- inspection of a computed value, not on the input history producing it.
def blocker : Expr → Option Expr
  | .elim _ bits _ _ v =>
    match v with
    | .elim _ route _ _ _ =>
      if route.any (·.contains true) then some v else blocker v
    | .var _ => if bits.any (·.contains true) then none else some v
    | _ => none
  | _ => none

def witnessByCases (w : World) : Nat → Ctx → Expr → E Expr
  | 0,_,_ => throw "case depth exhausted"
  | fuel+1,g,t => do
    let goal ← norm 96 t
    let .sigma _ _ _ (.fam eq [lhs,.intro _ tag [.var 0]]) := goal
      | throw "expected constructor witness"
    let v := subst [.univ 0] lhs
    unless lift 1 v == lhs do throw "dependent lhs"
    if let .intro _ j [x] := v then
      unless j == tag do throw "constructor mismatch"
      return pack goal x (reflAt eq v)
    let some subject := blocker v | throw "no structural split"
    let .fam key [] ← norm 96 (← infer w.d 512 true g subject).ty | throw "expected data"
    let ty := fam key []
    let m := lam .many .index ty (abstractAt subject goal)
    let f ← family w.d key
    let goals ← obligations w.d g key .inspect m
    let arms ← (goals.zip f.rows.zipIdx).mapM fun (ob,row,j) => do
      let body ← witnessByCases w fuel (ob.scope.ctx ++ g) (ob.scope.goal key j row m)
      return ob.scope.abstractBody body
    return elim key (Selection.inspect.routes f) m arms subject

def witness (w : World) (name : String) : E Part := do
  let (g,b) := openPi (← target w name)
  certify w name (closeLam g (← witnessByCases w 16 g b))


-- A conditional result is deliberately a different object from a closed
-- certificate. It cannot enter certify without the missing arguments.
structure Conditional where
  premises : List Expr
  part : Part

abbrev Facts := List (Expr × Expr)

partial def conclude (w : World) (facts : Facts) (a : Expr) : E Expr := do
  if let some (_,t) := facts.find? (·.1 == a) then return t
  if let .sigma _ _ l r := a then
    let p ← conclude w facts l
    return pack a p (← conclude w facts (subst [p] r))
  if let .ok p := byConversion w a then return p
  for (f,p) in facts do
    if let .fam k [x,y] := f then
      if let some (ty,_) := w.equalities.find? (·.2 == k) then
        let c := abstractAt x a
        let b := subst [y] c
        if b != a then
          let rest := facts.filter (·.1 != f)
          if let .ok q := conclude w rest (← norm 96 b) then return backward k ty c p q
  throw "missing consequence"

-- Eliminate an indexed simulation witness, retain the actual linear
-- state once, and derive the requested observations via checked projections.
def consequence (w : World) (fromName toName : String) (rules : List Part)
    (extra : List Expr := []) : E Conditional := do
  let (g,src) := openPi (← target w fromName)
  let (h,dst) := openPi (← target w toName)
  unless g == h do throw "different parameters"
  let .fam k ix := src | throw "expected indexed hypothesis"
  let f ← family w.d k
  unless ix == (List.range g.length).reverse.map Expr.var do throw "expected simple indices"
  let [row] := f.rows | throw "expected one introduction rule"
  let some (.stored ⟨_,.sigma _ _ _ (.sigma _ _ hs rel)⟩) := row.fields.getLast?
    | throw "expected witness and invariant"
  let .fam _ args := rel | throw "expected invariant"
  let n := extra.length
  let es : Ctx := (extra.zipIdx.map fun (e,j) => Binder.mk shared (lift j e)).reverse
  let claim := quantify es (lift n dst)
  let m := closeIndex g (lam .many .index src (lift 1 claim))
  let [ob] ← obligations w.d [] k .inspect m | throw "coverage"
  let extras := es.map fun b => {b with ty := lift 1 b.ty}
  let bodyGoal ← norm 96 (ob.scope.goal k 0 row m)
  let (_,result) := openPi bodyGoal
  let .sigma _ _ _ post := result | throw "expected existential"
  -- In the inner split the binders are evidence, equation, pair, witness.
  let mut facts : Facts := [(← norm 96 (mapVars (fun d j => .var (d + if j == 0 then 3 else j+n+4)) 0 hs),.var 1)]
  let indices := args.map (mapVars (fun d j => .var (d + if j == 0 then 1 else if j == 1 then 3 else j+n+3)) 0)
  for rule in rules do
    let t := apps rule.term (indices ++ [.var 0])
    let (_,b) := openPi rule.expected
    facts := (← norm 96 (subst (.var 0::indices.reverse) b),t)::facts
  for (e,j) in extra.zipIdx do
    facts := (← norm 96 (lift (n+5) e),.var (4+n-1-j))::facts
  let want ← norm 96 (subst [.var 3] (mapVars (fun d j => .var (d+j+4)) 1 post))
  let answer ← conclude w facts want
  let pair := pack (lift 4 result) (.var 3) answer
  let inner := Expr.split (.var 0) (lift 3 result) pair
  let arm := ob.scope.abstractBody (closeLam extras (.split (.var n) (lift 1 result) inner))
  let ctx := Binder.mk lin src :: g.map (fun b => Binder.index b.ty)
  let ty := quantify ctx (lift 1 claim)
  let t := closeLam ctx (elim k (Selection.inspect.routes f) m [arm] (.var 0))
  discard <| Request.fill ⟨[],ty⟩ w.d t
  discard <| replay w.d ty t 512
  return ⟨src::extra,⟨ty,t⟩⟩
where
  closeIndex (ctx : Ctx) (term : Expr) :=
    ctx.foldl (fun t b => lam .many .index b.ty t) term

-- Structural induction with arbitrarily many recursive positions and
-- single enumeration payloads. All branch goals come from the motive.
def inductionEq (w : World) (name : String) : E Part := do
  let .pi _ b a@(.fam k []) claim ← target w name | throw "expected unary goal"
  let m := lam .many .index a claim
  let goals ← obligations w.d [] k .recurse m
  let f ← family w.d k
  let bs ← (goals.zip f.rows.zipIdx).mapM fun (goal,row,j) => do
    let want ← norm 96 (goal.scope.goal k j row m)
    if let [⟨_,.fam key []⟩] := goal.scope.ctx then
      let enum ← family w.d key
      unless enum.rows.all (·.fields.isEmpty) do throw "expected enumeration"
      let motive := lam .many .index (fam key []) want
      let cases ← enum.rows.zipIdx.mapM fun (_,i) =>
        byConversion w (subst [intro key i []] want)
      return elim key (Selection.inspect.routes enum) motive cases (.var 0)
    let mut facts : Facts := []
    for (binder,i) in goal.scope.ctx.zipIdx do
      if binder.mode != .index then
        facts := (← norm 96 (lift (i+1) binder.ty),.var i)::facts
    conclude w facts want
  let arms := (goals.zip bs).map fun (goal,p) => goal.scope.abstractBody p
  certify w name (lam .once b a (elim k (Selection.recurse.routes f) m arms (.var 0)))


end UKModel.Lower
