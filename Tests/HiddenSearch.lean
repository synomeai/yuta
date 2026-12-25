import research.UK2.Request

/-! Can a client tell two implementations of a hidden type apart? The client is
a random term, checked while `S` is a family without constructors. It gets the
operations as arguments. Two implementations related by one relation on their
values must then give the same number. Each control breaks one condition. -/
namespace Tests.HiddenSearch
open UK2 UK2.Expr YutaUsage

abbrev many : Mode := .pass .reuse
def N := fam "N" []
def B := fam "B" []
def S := fam "S" []
def Q := fam "Q" []
def L := fam "L" []
def H := fam "H" []
def Eq (a b : Expr) := fam "E" [a,b]
def fn (a b : Expr) := Expr.pi .many many a (lift 1 b)
def once (a b : Expr) := Expr.pi .many lin a (lift 1 b)
def lm (a e : Expr) := Expr.lam .many many a e
def pairTy (a b : Expr) := sigma many many a (lift 1 b)
/-- An arm takes its fields, and is called once. -/
def arm (a e : Expr) := Expr.lam .once many a e
def tag (k : String) (j : Nat) := intro k j []

/-- `L` stores hidden values, `H` a function on them, `E` compares them. -/
def env : E Env := do
  let d ← declareData {} "N" ⟨[],[⟨[],[]⟩,⟨[.child many []],[]⟩]⟩
  let d ← declareData d "B" ⟨[],[⟨[],[]⟩,⟨[],[]⟩]⟩
  let d ← declareData d "Q" ⟨[],[⟨[],[]⟩,⟨[],[]⟩,⟨[],[]⟩,⟨[],[]⟩]⟩
  let d ← declareData d "S" ⟨[],[]⟩
  let d ← declareData d "L" ⟨[],[⟨[],[]⟩,⟨[.stored ⟨many,S⟩,.child many []],[]⟩]⟩
  let d ← declareData d "H" ⟨[],[⟨[.stored ⟨many,fn S S⟩],[]⟩]⟩
  declareData d "E" ⟨[S,S],[⟨[.stored ⟨.index,S⟩],[.var 0,.var 0]⟩]⟩

/-- The operations: a value, a step, a test, a pair, a walk, a higher-order
one, a polymorphic choice, and the law that two steps give the value back. -/
def ops : List Expr := [S,fn S S,fn S B,fn S (pairTy S S),fn N S,fn (fn S S) (fn S S),
  pi .many .index (univ 0) (fn (fn N (.var 0)) (fn (fn N (.var 0)) (fn S (.var 0)))),
  pi .many many S (Eq (app (.var 2) (app (.var 2) (.var 0))) (.var 0))]

def lawType (n : Nat) : Expr := pi .many many S (Eq (app (.var (n+1)) (app (.var (n+1)) (.var 0))) (.var 0))
def context : Ctx := ((ops.dropLast ++ [lawType 5]).map (Binder.mk many)).reverse

def one (k : String) (n : Nat) (ty : Expr) (arms : List Expr) (x : Expr) : Expr :=
  elim k (List.replicate n []) (.lam .many .index (fam k []) (lift 1 ty)) arms x

structure Impl where
  ty : Expr
  size : Nat
  first : Nat
  step : List Nat
  test : List Nat

def Impl.key (i : Impl) := match i.ty with | .fam k _ => k | _ => ""
def Impl.terms (i : Impl) : List Expr :=
  let a := i.ty
  let v := tag i.key
  let up := lm a (one i.key i.size a (i.step.map v) (.var 0))
  [v i.first,up,lm a (one i.key i.size B (i.test.map (tag "B")) (.var 0)),
   -- The annotation is the implementation's own type.
   lm a (pack (pairTy a a) (.var 0) (app up (.var 0))),
   lm N (elim "N" [[],[true]] (.lam .many .index N a) [v i.first,arm N (arm a (app up (.var 0)))] (.var 0)),
   lm (fn a a) (lm a (app (.var 1) (app (.var 1) (.var 0)))),
   .lam .many .index (univ 0) (lm (fn N (.var 0)) (lm (fn N (.var 1)) (lm a (one i.key i.size (.var 3)
     (i.test.map fun t => app (.var (if t == 0 then 2 else 1)) (tag "N" 0)) (.var 0))))),
   lm a (elim i.key (List.replicate i.size []) (.lam .many .index a (Eq (app up (app up (.var 0))) (.var 0)))
     ((List.range i.size).map fun j => intro "E" 0 [v j]) (.var 0))]

def small : Impl := ⟨B,2,0,[1,0],[0,1]⟩
/-- Related to `small` by "same parity". -/
def large : Impl := ⟨Q,4,2,[1,0,3,2],[0,1,0,1]⟩
/-- A step that leaves the relation. -/
def wrong : Impl := {large with step := [1,0,2,3]}

abbrev Gen := StateM StdGen
def pick (n : Nat) : Gen Nat := do
  let (x,g) := randNat (← get) 0 (n-1)
  set g
  return x
def choose (xs : List (Gen (Option Expr))) : Gen (Option Expr) := do
  for _ in List.range 4 do
    if let some x := xs[← pick xs.length]? then if let some t ← x then return some t
  return none

def eval (t : Expr) : Expr := (compute t).toOption.getD t

/-- Where the context has the law. -/
def laws (g : Ctx) : Option Nat := (List.range g.length).find? fun i =>
  match (g[i]?.map (·.ty) : Option Expr) with
  | some (.pi _ _ _ (.fam "E" _)) => true
  | _ => false

/-- A random term of type `t`, or nothing. -/
partial def term (cut : Bool) (g : Ctx) (t : Expr) (fuel : Nat) : Gen (Option Expr) := do
  let go := fun (h : Ctx) u => term cut h u (fuel-1)
  let bind := fun a (h : Ctx) => (⟨many,a⟩ :: h : Ctx)
  let t := eval t
  let exact := (List.range g.length).filterMap fun i => do
    let b ← g[i]?
    guard (eval (lift (i+1) b.ty) == t)
    return pure (some (.var i))
  let base : List (Gen (Option Expr)) := match t with
    | .fam "N" _ => [pure (some (tag "N" 0))]
    | .fam "B" _ => [return some (tag "B" (← pick 2))]
    | .fam "L" _ => [pure (some (tag "L" 0))]
    | .fam "E" [a,b] => if a == b then [pure (some (intro "E" 0 [a]))] else []
    | _ => []
  if fuel == 0 then return ← choose (exact ++ base)
  -- A function of the context, applied to all it takes.
  let call := (List.range g.length).filterMap fun i => do
    let b ← g[i]?
    let .pi _ _ a u := eval (lift (i+1) b.ty) | none
    let first : Gen (Option Expr) := do
      let some x ← go g a | return none
      let r := eval (subst [x] u)
      if r == t then return some (app (.var i) x)
      let .pi _ _ a u := r | return none
      let some y ← go g a | return none
      return if eval (subst [y] u) == t then some (app (app (.var i) x) y) else none
    match a with
    | .univ _ => some do
      let some x ← go g (fn N t) | return none
      let some y ← go g (fn N t) | return none
      let some s ← go g S | return none
      return some (apps (.var i) [t,x,y,s])
    | _ => some first
  let make : List (Gen (Option Expr)) := match t with
    | .fam "N" _ => [return (← go g N).map fun x => intro "N" 1 [x]]
    | .fam "L" _ => [do
      let some x ← go g S | return none
      return (← go g L).map fun y => intro "L" 1 [x,y]]
    | .fam "H" _ => [return (← go g (fn S S)).map fun x => intro "H" 0 [x]]
    | .pi k b a u => [return (← go (⟨b,a⟩::g) u).map (.lam k b a)]
    | .sigma b c a u => [do
      let some x ← go g a | return none
      return (← go g (subst [x] u)).map (.pack (.sigma b c a u) x)]
    | _ => []
  let cases : List (Gen (Option Expr)) := [
    do
      let some x ← go g B | return none
      let some a ← go g t | return none
      return (← go g t).map fun b => one "B" 2 t [a,b] x,
    do
      let some x ← go g N | return none
      let some a ← go g t | return none
      return (← go (bind t (bind N g)) (lift 2 t)).map fun b =>
        elim "N" [[],[true]] (.lam .many .index N (lift 1 t)) [a,arm N (arm (lift 1 t) b)] x,
    do
      let some x ← go g L | return none
      let some a ← go g t | return none
      return (← go (bind t (bind L (bind S g))) (lift 3 t)).map fun b =>
        elim "L" [[],[false,true]] (.lam .many .index L (lift 1 t)) [a,arm S (arm L (arm (lift 2 t) b))] x,
    do
      let some x ← go g H | return none
      return (← go (bind (fn S S) g) (lift 1 t)).map fun b => elim "H" [[false]] (.lam .many .index H (lift 1 t)) [arm (fn S S) b] x,
    do
      let some x ← go g (pairTy S S) | return none
      return (← go (bind S (bind S g)) (lift 2 t)).map fun b => split x (lift 1 t) b,
    -- The identity and a double call, at a type that is passed.
    return (← go g t).map fun x => app (app (.lam .many .index (univ 0) (.lam .many lin (.var 0) (.var 0))) t) x,
    do
      let some f ← go g (once t t) | return none
      return (← go g t).map fun x => apps (.lam .many .index (univ 0) (lm (once (.var 0) (.var 0))
        (.lam .many lin (.var 1) (app (.var 1) (app (.var 1) (.var 0)))))) [t,f,x],
    -- A type chosen by a number: `t` itself, or a function from `S` to it.
    do
      let some x ← go g B | return none
      let some y ← go g (fn S t) | return none
      let some z ← go g t | return none
      let some v ← go g S | return none
      let u := elim "B" [[],[]] (.lam .many .index B (univ 0)) [lift 1 t,fn S (lift 1 t)] (.var 0)
      return some (app (elim "B" [[],[]] (.lam .many .index B (once u (lift 1 t)))
        [.lam .many lin t (.var 0),.lam .many lin (fn S t) (app (.var 0) (lift 1 v))] x)
        (elim "B" [[],[]] (.lam .many .index B u) [z,y] x)),
    -- A value moved along the law, then observed.
    do
      let some s ← go g S | return none
      let some law := laws g | return none
      return (← go g t).map fun b => elim "E" [[false]]
        (.lam .many .index S (.lam .many .index S (.lam .many .index (Eq (.var 1) (.var 0)) (lift 3 t))))
        [.lam .once .index S (lift 1 b)] (app (.var law) s)]
  let broken := if cut then [return (← go g S).map fun s => elim "S" [] (.lam .many .index S (lift 1 t)) [] s] else []
  choose (exact ++ base ++ call ++ call ++ make ++ make ++ cases ++ broken)

inductive Result | rejected (e : String) | equal | stuck | differ (t : Expr)

def judge (d : Env) (a b : Impl) (t : Expr) (ty : Expr) : Result :=
  match infer d limit true context t with
  | .error e => .rejected (e.take 700).toString
  | .ok p =>
    if !(same p.ty ty matches .ok _) then .rejected "result type" else
    let on := fun (i : Impl) => compute (subst i.terms.reverse t)
    match on a,on b with
    | .ok x,.ok y =>
      let shown : Expr → Bool | .intro .. => true | _ => false
      if !(shown x && shown y) then .stuck else if x == y then .equal else .differ t
    | _,_ => .stuck

partial def size : Expr → Nat
  | .pi _ _ a t | .lam _ _ a t | .sigma _ _ a t | .app a t => size a + size t + 1
  | .pack a b c | .split a b c => size a + size b + size c + 1
  | .fam _ xs | .intro _ _ xs => (xs.map size).sum + 1
  | .elim _ _ m bs x => size m + (bs.map size).sum + size x + 1
  | _ => 1

def search (n : Nat) (a b : Impl) (cut := false) : IO (Nat × Nat × Nat) := do
  let d ← IO.ofExcept env
  let mut g := mkStdGen 25
  let mut (equal,stuck,differ,rejected,seen) := (0,0,0,0,0)
  let mut why : List (String × Nat) := []
  for i in List.range n do
    let ty := if i % 2 == 0 then N else B
    let (t,g') := (term cut context ty 4).run g
    g := g'
    let some t := t | continue
    if size t < 8 then continue
    seen := seen + 1
    match judge d a b t ty with
    | .rejected e => rejected := rejected + 1; why := (e,(why.lookup e).getD 0 + 1) :: why.filter (·.1 != e)
    | .equal => equal := equal + 1
    | .stuck => stuck := stuck + 1
    | .differ _ => differ := differ + 1
  IO.println s!"{seen} terms, {rejected} rejected, {equal} equal, {stuck} stuck, {differ} differ; {why}"
  return (equal,stuck,differ)

def main (args : List String) : IO Unit := do
  let n := (args.head?.bind String.toNat?).getD 3000
  IO.println "related implementations"
  let (_,stuck,differ) ← search n small large
  unless stuck == 0 && differ == 0 do throw (IO.userError "a client tells related implementations apart")
  IO.println "an unrelated step"
  let (_,_,differ) ← search n small wrong
  unless differ > 0 do throw (IO.userError "the search does not notice an unrelated step")
  IO.println "a case on the hidden type"
  let (_,stuck,_) ← search n small large true
  unless stuck > 0 do throw (IO.userError "the search does not notice a case on the hidden type")

end Tests.HiddenSearch

def main := Tests.HiddenSearch.main
