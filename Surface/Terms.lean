import Surface.Types

/-! Terms, proofs and case analysis. Laws are functions whose result is a
proposition, so `match` is also case analysis and a self call is also an
induction hypothesis. -/
namespace Surface
open UK2 UK2.Expr
open YutaUsage (Mode Calls)

def lams (bs : List Binder) (body : Expr) : Expr :=
  go false bs body
where
  go (once : Bool) : List Binder → Expr → Expr
    | [],t => t
    | b::bs,t => .lam (if once then .once else .many) b.mode b.ty
        (go (once || !YutaUsage.unrestricted b.mode) bs t)

def nothing : Expr := .intro "nothing" 0 []

/-- Delay a resource that has no parameters. -/
def delay (names : List String) (ty term : Expr) : M (Bool × Expr × Expr) := do
  let w ← get
  if !names.isEmpty || shareShape w.env.data ty && (← isInfo [] ty) then return (false,ty,term)
  if (w.env.families.lookup "nothing").isNone then
    let env ← declareData w.env "nothing" ⟨[],[⟨[],[]⟩]⟩
    set {w with env}
  let unit := Expr.fam "nothing" []
  return (true,.pi .many .index unit (lift 1 ty),.lam .many .index unit (lift 1 term))

/-- Only a type whose constructors are known here can be taken apart. -/
def public_ (s : Scope) (k : String) (ix : List Expr) (p : Pos) : M Unit := do
  let some inst := (← get).instOf k ix | failAt p "cannot match a value of this type"
  if inst.opaque_ || !s.mods.contains inst.owner then
    failAt p s!"the contents of {inst.ref.show false} are not public here"

/-- Some value of the type, for cases that cannot happen. -/
partial def filler (s : Scope) (a : Expr) : M Expr := do
  go 8 [] (← normal a)
where
  go (n : Nat) (seen : List String) (a : Expr) : M Expr := do
    let m+1 := n | throw "no value"
    match a with
    | .pi k b x t =>
      -- In a function, a resource may not be dropped.
      unless s.law || YutaUsage.unrestricted b do throw "no value"
      return .lam k b x (← go m seen t)
    | .sigma b c x t =>
      let u ← go m seen x
      return .pack (.sigma b c x t) u (← go m seen (← normal (subst [u] t)))
    | .fam k ix =>
      if isEq k then
        let some y := ix.getLast? | throw "no value"
        same (ix[ix.length-2]?.getD y) y
        return .intro k 0 (ix.dropLast)
      if seen.contains k && ix.isEmpty then throw "no value"
      let f ← family (← get).env k
      for (row,j) in f.rows.zipIdx do
        let r ← try some <$> build m (k::seen) row.fields k [] catch _ => pure none
        if let some xs := r then
          if (← (row.result.zip ix).allM fun (u,v) => do return (← normal (subst xs u)) == v) then
            return .intro k j xs.reverse
      throw "no value"
    | _ => throw "no value"
  build (n : Nat) (seen : List String) : List Field → String → List Expr → M (List Expr)
    | [],_,xs => return xs
    | f::fs,k,xs => do
      let x ← go n seen (← normal (subst xs (f.binding k).ty))
      build n seen fs k (x::xs)

/-- Evidence that an index of the subject is the one its type says. A law gets
it in every branch, so a branch for another index can be closed by it. -/
structure Guard where
  at_ : Nat
  key : String
  value : Expr
  deriving Inhabited

def Guard.proof (g : Guard) : Expr := .intro g.key 0 [g.value]

/-- Given `proof : x == y` and `t : P x`, a term of `P y`. The predicate is
given as `at_ z n`, under `n` more binders. -/
def along (eq proof t : Expr) (at_ : Expr → Nat → Expr) : M Expr := do
  let .fam q all := eq | throw "expected an equation"
  let f ← family (← get).env q
  let n := all.length
  let motive := f.indices.foldr (.lam .many .index) (.lam .many .index
    (.fam q ((List.range n).reverse.map .var))
    (.pi .once lin (at_ (.var 2) (n+1)) (lift 1 (at_ (.var 1) (n+1)))))
  let some row := f.rows.head? | throw "expected an equation"
  let bits := row.fields.map fun _ => false
  let b ← branchScope q row bits motive
  let .pi _ _ a _ ← normal (b.goal q 0 row motive) | throw "expected an equation"
  return .app (.elim q [bits] motive [b.abstractBody (.lam .once lin a (.var 0))] proof) t

/-- The sorts of types that refer to each other are such an index: a
constructor without fields, of a type that has only those. -/
def plainIndex (g : Guard) : M Bool := do
  let .intro k _ [] := g.value | return false
  return (← family (← get).env k).rows.all (·.fields.isEmpty)

/-- Quantify over guards. `slot` says which variable the index of a guard is,
and values come from `up` binders further out. -/
def overGuards (gs : List Guard) (up : Nat) (slot : Nat → Nat) (body : Expr)
    (use : YutaUsage.Calls := .many) : Expr :=
  gs.zipIdx.reverse.foldl (fun t (g,i) =>
    .pi use reuse (.fam g.key [.var (slot g.at_+i),lift (up+i) g.value]) t) body

/-- Under such guards, `x` of family `k` moved to the indices that they name. -/
def moveAlong (k : String) (gs : List Guard) (up n : Nat) (slot : Nat → Nat) (x : Expr) : M Expr := do
  let m := gs.length
  let mut at_ := (List.range n).map fun j => Expr.var (slot j+m)
  let mut x := x
  for (g,i) in gs.zipIdx do
    unless ← plainIndex g do continue
    let value := lift (up+m) g.value
    let now := at_
    x ← along (.fam g.key [now[g.at_]?.getD default,value]) (.var (m-1-i)) x fun z d =>
      .fam k ((now.map (lift d)).set g.at_ z)
    at_ := now.set g.at_ value
  return x

/-- Given `e : x == y` and a proof of the goal about `y`, prove the goal about
`x`. The goal about `z` is `at_ z n`, under `n` more binders. The two sides are
generalized together with their indices, so a side is moved back to its fixed
index wherever the goal speaks of it. -/
def transport (e eqTy : Expr) (at_ : Expr → Nat → Expr) (body : Expr) : M Expr := do
  let .fam k all := eqTy | throw "rewrite needs an equation"
  let n := all.length-2
  let ix := all.take n
  let f ← family (← get).env k
  let gs ← (ix.zipIdx.zip f.indices).filterMapM fun ((i,j),t) => do
    let .fam _ [] := t | return none
    unless i matches .intro .. do return none
    let g : Guard := ⟨j,(← eqFamily t).1,i⟩
    return if ← plainIndex g then some g else none
  let m := gs.length
  -- Under the motive the last binders are the equation and the guards.
  let slot := fun j => n+2-j
  let up := n+3+m
  let side := fun (i : Nat) => do
    let v ← match f.indices[n]? with
      | some (.fam d _) => moveAlong d gs (n+3) n slot (.var (i+m))
      | _ => pure (.var (i+m))
    return ix.zipIdx.foldl (fun g (i,j) => match i with
      | .var _ => replace (lift up i) (.var (slot j+m)) 0 g
      | _ => g) (at_ v up)
  let vars := (List.range (n+2)).reverse.map Expr.var
  let motive := f.indices.foldr (.lam .many .index) (.lam .many .index (.fam k vars)
    (overGuards gs (n+3) slot (.pi .once lin (← side 1) (lift 1 (← side 2)))))
  let some row := f.rows.head? | throw "rewrite needs an equation"
  let bits := row.fields.map fun _ => false
  let scope ← branchScope k row bits motive
  let rec same : Expr → M Expr
    | .pi .once _ a _ => return .lam .once lin a (.var 0)
    | .pi u b a t => return .lam u b a (← same t)
    | _ => throw "rewrite"
  let arm := scope.abstractBody (← same (← normal (scope.goal k 0 row motive)))
  return .app (apps (.elim k [bits] motive [arm] e) (gs.map Guard.proof)) body

/-- The same, where the goal is written with `x`. -/
def rewriteGoal (e eqTy goal body : Expr) : M Expr := do
  let .fam _ all := eqTy | throw "rewrite needs an equation"
  let x := all[all.length-2]?.getD default
  transport e eqTy (fun z n => replace (lift n x) z 0 (lift n goal)) body

/-- `b == a` from `a == b`. -/
def flip (s : Scope) (e eqTy : Expr) : M (Expr × Expr) := do
  let .fam k all := eqTy | throw "rewrite needs an equation"
  let n := all.length-2
  let (ix,x,y) := (all.take n,all[n]?.getD default,all[n+1]?.getD default)
  let f ← family (← get).env k
  let vars := (List.range (n+2)).reverse.map Expr.var
  let up := (List.range (n+3)).reverse.map Expr.var
  let motive := f.indices.foldr (.lam .many .index) (.lam .many .index (.fam k vars)
    (.fam k (up.take n ++ [.var 1,.var 2])))
  let some row := f.rows.head? | throw "rewrite needs an equation"
  let bits := row.fields.map fun _ => false
  let scope ← branchScope k row bits motive
  let arm := scope.abstractBody (.intro k 0 scope.originals.reverse)
  let _ := s
  return (.elim k [bits] motive [arm] e,.fam k (ix ++ [y,x]))

structure Rule where
  pats : List Pat
  vars : List (String × Expr) := []
  body : Syn
  pos : Pos
  deriving Inhabited

def Rule.col (r : Rule) (c : Nat) : Option Pat := r.pats[c]?

def Rule.map (r : Rule) (f : Expr → Expr) : Rule := {r with vars := r.vars.map fun (x,t) => (x,f t)}

private def plain : Pat → Bool | .wild _ | .var .. => true | _ => false

/-- One guard for each index that is not a variable. A law needs them in every
match, a function only if a branch that cannot happen has no value otherwise. -/
def guards (s : Scope) (ix : List Expr) : M (List Guard) := do
  if !s.law && !s.keep then return []
  ix.zipIdx.filterMapM fun (i,j) => do
    unless i matches .intro .. do return none
    let a ← typeOf s i
    let .fam _ [] := a | return none
    return some ⟨j,(← eqFamily a).1,i⟩

/-- Whether `x` occurs other than as the subject of an elimination. Such a use
asks for the type that `x` has, with its fixed indices. -/
partial def occursBare (x : Expr) (t : Expr) : Bool :=
  if t == x then true else
  let go := occursBare x
  let up := fun n => occursBare (lift n x)
  match t with
  | .pi _ _ a t | .lam _ _ a t | .sigma _ _ a t => go a || up 1 t
  | .app f y => go f || go y
  | .pack a y z => go a || go y || go z
  | .split y m b => (y != x && go y) || up 1 m || up 2 b
  | .fam _ ys | .intro _ _ ys => ys.any go
  | .elim _ _ m bs y => (y != x && go y) || go m || bs.any go
  | _ => false

/-- Put guards in front of a goal that lives under the `n` indices of family
`k` and its subject. A goal that needs the subject at its fixed index gets it
moved there along the guard. -/
def guarded (k : String) (n : Nat) (gs : List Guard) (g : Expr)
    (use : YutaUsage.Calls := .many) : M Expr := do
  let m := gs.length
  let slot := (n - ·)
  let body := lift m g
  let body ← if occursBare (.var 0) g then do
      pure (replace (.var m) (← moveAlong k gs (n+1) n slot (.var m)) 0 body)
    else pure body
  return overGuards gs (n+1) slot body use

/-- The motive of an elimination, as a function of the family indices and the
subject. Indices that are variables vary with the subject. -/
def motiveOf (k : String) (ix : List Expr) (x goal : Expr) (gs : List Guard := [])
    (use : YutaUsage.Calls := .many) : M Expr := do
  let f ← family (← get).env k
  let n := ix.length
  let up := lift (n+1)
  let mut g := replace (up x) (.var 0) 0 (up goal)
  -- A variable may occur inside another index, so variables come last.
  let (vars,calls) := ix.zipIdx.partition (·.1 matches .var _)
  for (i,j) in calls ++ vars do
    unless i matches .intro .. do g := replace (up i) (.var (n-j)) 0 g
  return f.indices.foldr (.lam .many .index)
    (.lam .many .index (.fam k ((List.range n).reverse.map .var)) (← guarded k n gs g use))

/-- The two sides of an equation, if both are constructors. -/
def clashing (a : Expr) : Option ((String × Nat × List Expr) × (String × Nat × List Expr)) :=
  match a with
  | .fam k all => match isEq k,all.drop (all.length-2) with
    | true,[.intro d i us,.intro c j vs] => some ((d,i,us),(c,j,vs))
    | _,_ => none
  | _ => none

/-- From `e : u == v`, prove `g u == g v`, where `g` looks at the outer
constructor of its argument. -/
def underEquation (s : Scope) (e : Expr) (q : String) (qix : List Expr) (a : Expr)
    (arm : Nat → Branch → Expr) : M Expr := do
  let ty ← normal (← typeOf s e)
  let (.fam p _,some ((d,_),_)) := (ty,clashing ty) | throw "expected an equation between constructors"
  let f ← family (← get).env d
  let n := f.indices.length
  let whole := Expr.fam d ((List.range n).reverse.map .var)
  let bits := f.rows.map fun r => r.fields.map fun _ => false
  let target := f.indices.foldr (.lam .many .index) (.lam .many .index whole (lift (n+1) a))
  let arms ← (f.rows.zipIdx.zip bits).mapM fun ((row,j),mask) => do
    let b ← branchScope d row mask target
    return b.abstractBody (arm j b)
  let look := fun (m : Nat) (z : Expr) => Expr.elim d bits (lift m target) (arms.map (lift m)) z
  let eqs ← family (← get).env p
  let sides := qix.map (lift (n+3)) ++ [look (n+3) (.var 2),look (n+3) (.var 1)]
  let motive := eqs.indices.foldr (.lam .many .index)
    (.lam .many .index (.fam p ((List.range (n+2)).reverse.map .var)) (.fam q sides))
  let some row := eqs.rows.head? | throw "expected an equation"
  let mask := row.fields.map fun _ => false
  let b ← branchScope p row mask motive
  let m := b.ctx.length
  let step := b.abstractBody (.intro q 0 (qix.map (lift m) ++ [look m (b.originals.headD default)]))
  return .elim p [mask] motive [step] e

/-- Close a goal from an equation between two different constructors. A value
that can be written down needs no equation. Otherwise a match computes a type:
`goal -> goal` at the left constructor and `goal` at every other one. Moving
the identity along the equation gives the goal. -/
def absurd (s : Scope) (goal e : Expr) : M Expr := do
  let goal ← normal goal
  try return ← filler s goal catch _ => pure ()
  let ty ← normal (← typeOf s e)
  let (.fam p _,some ((d,i,_),_)) := (ty,clashing ty) | throw "expected an equation between constructors"
  let f ← family (← get).env d
  let n := f.indices.length
  let bits := f.rows.map fun r => r.fields.map fun _ => false
  let large := f.indices.foldr (.lam .many .index)
    (.lam .many .index (.fam d ((List.range n).reverse.map .var)) (← typeOf s goal))
  let arms ← (f.rows.zipIdx.zip bits).mapM fun ((row,j),mask) => do
    let b ← branchScope d row mask large
    return b.abstractBody (lift b.ctx.length (if j == i then .pi .once lin goal (lift 1 goal) else goal))
  let look := fun (m : Nat) (z : Expr) => Expr.elim d bits (lift m large) (arms.map (lift m)) z
  let eqs ← family (← get).env p
  let motive := eqs.indices.foldr (.lam .many .index)
    (.lam .many .index (.fam p ((List.range (n+2)).reverse.map .var))
      (.pi .once lin (look (n+3) (.var 2)) (look (n+4) (.var 2))))
  let some row := eqs.rows.head? | throw "expected an equation"
  let mask := row.fields.map fun _ => false
  let b ← branchScope p row mask motive
  let step := b.abstractBody (.lam .once lin (look b.ctx.length (b.originals.headD default)) (.var 0))
  return .app (.elim p [mask] motive [step] e) (.lam .once lin goal (.var 0))

/-- The variables among the `n` newest that a function has to use once. -/
def Scope.single (s : Scope) (n : Nat) : List Nat :=
  if s.law then [] else (List.range n).filter fun i =>
    (s.ctx[i]?).any fun b => !YutaUsage.unrestricted b.mode

def noValue := "an impossible case could not be closed"

/-- Try a match of a function as it is. If a branch that cannot happen has no
value, build it again with guards, which close every such branch. -/
def orGuarded (s : Scope) (go : Scope → M α) : M α := do
  if s.law || s.keep then return ← go s
  let before ← get
  try go s
  catch e =>
    if (e.splitOn noValue).length < 2 then throw e
    set before
    go {s with keep := true}

/-- An equation `e : c == c` at a type of plain constructors is `refl`: a goal
about `e` follows from the goal about `refl`. The motive has to make sense for
every `i == j`, so it speaks of `first i j e : c == c`, which is `e` if both sides
are `c` and `refl` if they are not. Returns the new goal and the way back. -/
def onlyRefl (s : Scope) (e goal : Expr) : M (Expr × (Expr → M Expr)) := do
  let .fam q [c@(.intro k tag []),_] ← normal (← typeOf s e) | throw "expected an equation"
  let rows := (← family (← get).env k).rows
  let ty := Expr.fam k []
  let refl := fun x => Expr.intro q 0 [x]
  let same := Expr.fam q [c,c]
  let bits := rows.map fun _ => []
  let second := Expr.elim k bits
    (.lam .many .index ty (.pi .many reuse (.fam q [c,.var 0]) same))
    (rows.zipIdx.map fun (_,b) => .lam .many reuse (.fam q [c,.intro k b []])
      (if b == tag then .var 0 else refl c))
    (.var 0)
  let first := Expr.elim k bits
    (.lam .many .index ty (.pi .many .index ty (.pi .many reuse (.fam q [.var 1,.var 0]) same)))
    (rows.zipIdx.map fun (_,a) => .lam .many .index ty
      (if a == tag then second else .lam .many reuse (.fam q [.intro k a [],.var 0]) (refl c)))
  let about := fun n x y z => replace (lift n e) (apps (first x) [y,z]) 0 (lift n goal)
  let motive := .lam .many .index ty (.lam .many .index ty (.lam .many .index (.fam q [.var 1,.var 0])
    (.pi .once lin (about 3 (.var 2) (.var 2) (refl (.var 2))) (about 4 (.var 3) (.var 2) (.var 1)))))
  let some row := (← family (← get).env q).rows.head? | throw "expected an equation"
  let b ← branchScope q row [false] motive
  let .pi _ _ a _ ← normal (b.goal q 0 row motive) | throw "expected an equation"
  let step := Expr.elim q [[false]] motive [b.abstractBody (.lam .once lin a (.var 0))] e
  return (← normal (replace e (refl c) 0 goal),fun t => return .app step t)

/-- Enter the guards of a branch. `ok` tells whether the branch can happen; if
not, the clashing guard closes it, and takes the resources `held` with it. -/
partial def enterGuards (s : Scope) (held : List Nat) (gs : List Guard) (clash : Option Nat) (goal : Expr)
    (go : Scope → Expr → M Expr) : M Expr :=
  loop gs.length s gs none goal
where
  settle (s : Scope) (n : Nat) (goal : Expr) : M Expr := do
    let goal ← normal goal
    let m+1 := n | go s goal
    unless uses m goal do return ← settle s m goal
    let (goal,back) ← onlyRefl s (.var m) goal
    back (← settle s m goal)
  loop (total : Nat) (s : Scope) (gs : List Guard) (bad : Option Expr) (goal : Expr) : M Expr := do
    match gs with
    | [] =>
      match bad with
      | some e =>
        let held := held.map (· + total)
        let wide := held.foldr (fun i g => match s.ctx[i]? with
          | some b => .pi .once b.mode (lift (i+1) b.ty) (abstractAt (.var i) g)
          | none => g) goal
        return apps (← absurd s wide e) (held.map .var)
      | none => settle s total goal
    | g::gs =>
      let .pi k m a t ← normal goal | throw "lost guard"
      let bad := if clash == some g.at_ then some (.var 0) else bad.map (lift 1)
      return .lam k m a (← loop total (s.push ⟨m,a⟩ "") gs bad t)

/-- The first index on which a constructor's result differs from the subject. -/
def clashOf (row : Row) (ix : List Expr) : Option Nat :=
  (row.result.zip ix).findIdx? fun
    | (.intro _ i _,.intro _ j _) => i != j
    | _ => false

/-- Recurse into the children of the matched sorts only. A child of another
sort is a plain part of the value. -/
def routesTo (f : Family) (to : List Expr → Bool) : List (List Bool) :=
  f.rows.map fun row => row.fields.map fun
    | .child _ ix => to ix
    | .stored .. => false

/-- The goal of one branch after entering its fields. -/
def branchGoal (b : Branch) (k : String) (j : Nat) (row : Row) (motive : Expr) : M Expr :=
  normal (b.goal k j row motive)

/-- The calls in `t` that wait for a variable, apart from those that wait for
one of `soon`. Small ones are not worth a name. -/
partial def waitingCalls (soon : List Nat) (t : Expr) : List Expr :=
  (go 0 t []).eraseDups
where
  go (d : Nat) (t : Expr) (out : List Expr) : List Expr :=
    match t with
    | .pi _ _ a t | .lam _ _ a t | .sigma _ _ a t => go d a (go (d+1) t out)
    | .app f x => go d f (go d x out)
    | .pack a x y => go d a (go d x (go d y out))
    | .split x m b => go d x (go (d+1) m (go (d+2) b out))
    | .fam _ xs | .intro _ _ xs => xs.foldr (go d) out
    | .elim _ r m bs x =>
      let own := match x with
        | .var i => i ≥ d && !soon.contains (i-d) && r.any (·.any id) && !anyVar (· != i) t
        | _ => false
      if own then
        let call := lower d 0 t
        if out.contains call then out else call :: out
      else go d m (go d x (bs.foldr (go d) out))
    | _ => out

/-- Names for waiting calls in a value, and calls for names that can go on. -/
def Scope.speak (s : Scope) (t : Expr) : M Expr := do
  let mut t := t
  for (_,_,x,y) in s.sayings do
    let next := replace x y 0 t
    unless next == t do t ← normal next
  return t

/-- The same for a value whose type stays as it is. Evidence may stop making
sense when a call inside it gets a name, and then it is left alone. -/
def Scope.speakValue (s : Scope) (t a : Expr) : M Expr := do
  let u ← s.speak t
  if u == t then return t
  let ok ← (return (← typeOf s u) == (← normal a)) <|> pure false
  return if ok then u else t

/-- `x == y` for one of those replacements. -/
def Waiting.reason (w : Waiting) (named : Bool) (s : Scope) : M (Expr × Expr) := do
  let same ← eqType w.type w.name w.call
  if named then flip s w.proof same else return (w.proof,same)

/-- The same for a proof, which is moved along the equations of the names. -/
def Scope.speakProof (s : Scope) (h a : Expr) : M (Expr × Expr) := do
  if !s.law || s.waiting.isEmpty then return (h,a)
  let mut (h,a) := (h,← normal a)
  for (w,named,x,y) in s.sayings do
    let next := replace x y 0 a
    if next == a then continue
    let (proof,same) ← w.reason (!named) s
    let now := a
    h ← transport proof same (fun z n => replace (lift n x) z 0 (lift n now)) h
    a ← normal next
  return (h,a)

/-- Say a goal in the same way, and prove that instead. -/
def Scope.resume (s : Scope) (goal : Expr) (k : Expr → M Expr) : M Expr := do
  if !s.law || s.waiting.isEmpty then return ← k goal
  let mut goal := goal
  let mut back : List (Expr × Expr × Expr) := []
  for (w,named,x,y) in s.sayings do
    let next := replace x y 0 goal
    if next == goal then continue
    let (proof,same) ← w.reason named s
    back := (proof,same,goal) :: back
    goal ← normal next
  let mut t ← k goal
  for (proof,same,before) in back do t ← rewriteGoal proof same before t
  return t

/-- In a law, give each waiting call a name, so that the proof does not carry
copies of its text. The continuation learns how many binders were added. -/
partial def nameCalls (s : Scope) (soon : List Nat) (goal : Expr) (k : Scope → Expr → Nat → M Expr) : M Expr := do
  if !s.proving then return ← k s goal 0
  -- A call that has a name already keeps it.
  s.resume goal fun goal => go s goal 0 (waitingCalls soon goal)
where
  go (s : Scope) (goal : Expr) (n : Nat) : List Expr → M Expr
    | [] => k s goal n
    | call::rest => do
      unless waits call do return ← go s goal n rest
      let ty ← typeOf s call
      if anyVar (fun _ => true) ty then return ← go s goal n rest
      -- The name may be used in the proof as often as what it is made of.
      let free := fun (i : Nat) => ((s.ctx[i]?).map (·.mode)) == some reuse
      let known : Bool := match call with
        | .elim _ _ _ _ (.var i) => free i
        | _ => (List.range s.ctx.length).all fun i => free i || !uses i call
      let mode := if known then reuse else .index
      let same ← eqType ty (.var 0) (lift 1 call)
      let .fam q all := same | throw "expected an equation"
      let s' := (s.push ⟨mode,ty⟩ "").push ⟨reuse,same⟩ ""
      let w : Waiting := ⟨.var 1,lift 2 call,.var 0,ty⟩
      let body ← go {s' with waiting := w :: s'.waiting} (replace w.call w.name 0 (lift 2 goal)) (n+2) (rest.map (lift 2))
      return apps (.lam .once mode ty (.lam .once reuse same body)) [call,.intro q 0 (all.dropLast.dropLast ++ [call])]

/-- A proof of `goal` from a proof of the goal without names for calls. -/
def Scope.spelled (s : Scope) (goal : Expr) (proof : M Expr) : M Expr := do
  let mut goals : List (Expr × Expr × Expr) := []
  let mut now := goal
  for w in s.waiting do
    unless w.unknown do continue
    goals := (w.proof,← eqType w.type w.name w.call,now) :: goals
    now := replace w.name w.call 0 now
  let mut t ← proof
  for (e,same,before) in goals do t ← rewriteGoal e same before t
  return t

/-- The rows that survive once column `c` is known to be constructor `name`,
with its fields as new columns. `move` carries older terms into the branch. -/
def openRows (inst : Inst) (rows : List Rule) (c : Nat) (name : String) (n : Nat) (move : Expr → Expr) :
    M (List Rule) :=
  rows.filterMapM fun r => do
    let put := fun ps => some {r.map move with pats := r.pats.eraseIdx c ++ ps}
    match r.col c with
    | some (.ctor q d args) =>
      unless inst.ctors.any (·.1 == d) do
        failAt q s!"{d} is not a constructor of {inst.ref.show false}"
      unless d == name do return none
      unless args.length == n do failAt q s!"{d} has {n} fields, but the pattern has {args.length}"
      return put args
    | some (.tuple q ..) => failAt q s!"a pair pattern cannot match {inst.ref.show false}"
    | some q => return put (List.replicate n (.wild q.pos))
    | none => throw "pattern"

/-- The two patterns of a row whose column `c` holds a pair. -/
def sidesOf (r : Rule) (c : Nat) (p : Pos) : M (List Pat) := do
  match r.col c with
  | some (.tuple _ a b) => return [a,b]
  | some (.ctor q c _) => failAt q s!"{c} cannot match a pair"
  | some q => return [.wild q.pos,.wild q.pos]
  | none => failAt p "pattern"

/-- Names for a branch context, newest first, taken from the pattern. -/
def branchNames (depth : Nat) (rows : List Rule) (c : Nat) (name : String) (bits : List Bool) : List String :=
  let pats := (rows.findSome? fun r => match r.col c with
    | some (.ctor _ d args) => if d == name then some args else none
    | _ => none).getD []
  (bits.zipIdx.flatMap fun (r,i) =>
    let x := match pats[i]? with | some (.var _ x) => x | _ => s!"x{depth+i}"
    if r then [x,x ++ "'"] else [x]).reverse

/-- One function of a recursive group. `scope` starts with its parameters. -/
structure Task where
  name : String
  law : Bool
  names : List String
  scope : Scope
  /-- Position of the parameter matched first. -/
  at_ : Nat
  open_ : List Nat
  out : Expr
  arms : List Rule
  pos : Pos
  /-- Whether other functions are defined at the same time. Then no parameter
  is in scope around the recursion. -/
  grouped : Bool := false
  deriving Inhabited

/-- What the recursion returned for one field of the matched value. -/
structure Result where
  task : Task
  field : Nat
  part : Expr
  value : Expr
  deriving Inhabited

def Result.map (r : Result) (f : Expr → Expr) : Result := {r with part := f r.part, value := f r.value}

def Task.slot (t : Task) (q : Nat) : Nat := t.scope.ctx.length-1-q
def Task.subject (t : Task) : Expr := .var (t.slot t.at_)

def Task.site (t : Task) (part result : Expr) : RecSite :=
  ⟨t.name,t.at_,t.names.length,t.open_,part,result⟩

def Result.site (r : Result) : RecSite := r.task.site r.part r.value

/-- Parameters that change between calls, by name, as seen in a deeper scope. -/
def Task.changing (t : Task) (s : Scope) : List (String × Expr) :=
  t.open_.map fun q => (t.names[q]?.getD "",
    if t.grouped then .var 1000000 else lift (s.ctx.length - t.scope.ctx.length) (.var (t.slot q)))

/-- What the recursion returns: the result, as a function of the parameters
that change between calls. With `part`, a function also takes the matched
value again, and a law returns it with a proof that it is the same value.
Both make the parts of the value usable beside their recursive results. -/
def Task.motive (t : Task) (part : Bool) : M Expr := do
  let s := t.scope
  let binder := fun q => s.ctx[t.slot q]?.getD ⟨lin,.univ 0⟩
  let mut chain : List (Nat × Bool) := []
  -- After a resource, the function that waits for the rest is used once.
  let mut once := !YutaUsage.unrestricted (binder t.at_).mode
  for q in t.open_ do
    chain := chain ++ [(q,once)]
    once := once || !YutaUsage.unrestricted (binder q).mode
  let body := chain.foldr (fun (q,once) g =>
    .pi (if once then .once else .many) (binder q).mode (lift (t.slot q+1) (binder q).ty)
      (abstractAt (.var (t.slot q)) g)) t.out
  unless part do return body
  let a ← typeOf s t.subject
  if t.law then
    let same ← eqType (lift 1 a) (lift 1 t.subject) (.var 0)
    return .sigma reuse reuse a (.sigma reuse reuse same (lift 2 body))
  return .pi .many reuse a (lift 1 body)

/-- Usage is counted by the kernel, over the whole definition. -/
def explain (d : FnDecl) (m : String) : String :=
  if m == "binder usage" || m == "capture" then
    s!"{d.name} does not use every value as declared. A 'once' value must be used exactly once, " ++
    "and an 'index' value only in types and laws"
  else s!"{d.name} was rejected by the kernel: {m.take 400}"

/-- Whether this law fills a law of a Spec that functions may use. -/
def countedHole (key : String) : M Bool := do
  let w ← get
  let base := (key.splitOn "[").head!
  let [owner,x] := base.splitOn "." | return false
  return w.fillers.any fun (hole,by_) => by_ == owner &&
    (w.fns.lookup (hole ++ "." ++ x)).any fun (e : FnEntry) => e.decl.body.isNone &&
      !e.decl.params.any fun p => p.usage == some lin

/-- Compare a declared type with an actual one, to learn its parameters. -/
partial def learn (w : World) (ps : List String) (t : Syn) (a : Expr) (acc : List (String × TRef)) :
    List (String × TRef) :=
  match t,a with
  | .name _ x ts,a =>
    if ps.contains x && ts.isEmpty then
      if (acc.lookup x).isSome then acc else
      match closed a with | some r => (x,r)::acc | none => acc
    else match a with
      | .fam k ix => match w.instOf k ix with
        | some i => refs ts i.ref.args acc
        | none => acc
      | _ => acc
  | .arrow _ _ bs t,_ => arrow bs t a acc
  | .tuple _ x t,.sigma _ _ a b =>
    learn w ps t b (match x.ty with | some x => learn w ps x a acc | none => acc)
  | _,_ => acc
where
  closed (a : Expr) : Option TRef :=
    let under := fun (t : Expr) => if uses 0 t then none else closed (lower 1 0 t)
    match a with
    | .fam k ix => (w.instOf k ix).bind fun i => if i.sort == ix then some i.ref else none
    | .sigma b c x y => return .pair b c (← closed x) (← under y)
    | .pi k m x y => return .fn (k == .once) m (← closed x) (← under y)
    | _ => none
  refs : List Syn → List TRef → List (String × TRef) → List (String × TRef)
    | t::ts,r::rs,acc => refs ts rs (one t r acc)
    | _,_,acc => acc
  one (t : Syn) (r : TRef) (acc : List (String × TRef)) : List (String × TRef) :=
    match t,r with
    | .name _ x [],r => if ps.contains x && (acc.lookup x).isNone then (x,r)::acc else acc
    | .name _ _ us,.mk _ rs => refs us rs acc
    | .tuple _ x t,.pair _ _ a b => one t b (match x.ty with | some x => one x a acc | none => acc)
    | .arrow p _ (x::xs) t,.fn _ _ a b =>
      one (if xs.isEmpty then t else .arrow p false xs t) b (match x.ty with | some x => one x a acc | none => acc)
    | _,_ => acc
  arrow : List Param → Syn → Expr → List (String × TRef) → List (String × TRef)
    | [],t,a,acc => learn w ps t a acc
    | b::bs,t,.pi _ _ x a,acc =>
      arrow bs t a (match b.ty with | some b => learn w ps b x acc | none => acc)
    | _,_,_,acc => acc

/-- The names that a hole may use, as its author sees them. -/
def inScope (s : Scope) : M (List String) := do
  let mut seen : List String := []
  let mut out : List String := []
  for (x,t) in s.vars do
    if seen.contains x || x == "" then continue
    seen := x::seen
    let some a ← (some <$> typeOf s t) <|> pure none | continue
    let value ← if t matches .var _ then pure "" else pure s!" = {← pretty s t}"
    out := s!"{x}{value}: {← pretty s a}" :: out
  for r in s.sites do
    let some a ← (some <$> typeOf s r.result) <|> pure none | continue
    let part ← pretty s r.part
    let args := ", ".intercalate ((List.range r.arity).map fun q => if q == r.at_ then part else "_")
    out := out ++ [s!"{r.fn}({args}): {← pretty s a}"]
  return out

def Hole.type (h : Hole) (takes : List Nat) : Expr :=
  let seen := h.ctx.zipIdx.map fun (b,i) =>
    if b.mode == lin && !takes.contains i then {b with mode := .index} else b
  pis false seen.reverse h.goal

/-- Leave `Γ ⊢ ?x : goal`. The single-use values of `Γ` are only shown to it
here; `finish` decides which holes use them. -/
def leave (s : Scope) (p : Pos) (x : String) (goal : Expr) (kind : Missing) : M Expr := do
  let w ← get
  let goal ← full goal
  let owner := s.mods.head?.getD ""
  let vars := (List.range s.ctx.length).reverse.map Expr.var
  let mine := w.holes.filter fun h => !(h.kind matches .assumed)
  if let some h := mine.find? fun h => h.pos == p && h.ctx == s.ctx && h.goal == goal then
    return apps (.global h.key) vars
  if x != "" && mine.any fun h => h.pos != p && (short h.key).takeWhile (· != '#') == "?" ++ x then
    failAt p s!"?{x} is written twice; give each hole its own name"
  let copies := (mine.filter (·.pos == p)).length
  let label := (if x != "" then x else s!"{p.line}_{p.col}") ++ (if copies == 0 then "" else s!"#{copies+1}")
  let budget := s.ctx.zipIdx.filterMap fun (b,i) => if b.mode == lin then some (i,"") else none
  let h : Hole := {
    key := s!"{owner}.?{label}", pos := p, kind, names := s.titles, ctx := s.ctx, goal
    asks := ← pretty s goal, known := ← inScope s, mine := s.vars.map (·.1), budget := if s.live then budget else []
    calls := s.waiting.filterMap fun w => if w.unknown then some (w.name,w.call) else none}
  let env ← w.env.extend ⟨h.key,⟨reuse,h.type []⟩,.external⟩
  modify fun w => {w with env, holes := w.holes ++ [h]}
  return apps (.global h.key) vars

/-- A step failed. If the goal still depends on a hole, the step waits for it. -/
def undecided (s : Scope) (p : Pos) (goal : Expr) (also : List Expr) (why : String) : M Expr := do
  let w ← get
  if (goal::also).any (unsettled w) then leave s p "" goal (.waiting why) else failAt p why

/-- The name of a function at some types, registered on first use. -/
def instanceKey (base : String) (targs : List TRef) : M String := do
  if targs.isEmpty then return base
  let key := base ++ "[" ++ ", ".intercalate (targs.map (TRef.show true)) ++ "]"
  let w ← get
  if (w.fns.lookup key).isNone then
    let some (generic : FnEntry) := w.fns.lookup base | throw s!"unknown name {short base}"
    set {w with fns := w.fns ++ [(key,{generic with tps := generic.decl.tparams.zip targs, state := .pending})]}
  return key

/-- Give one case of a law a name of its own in the kernel. A proof is then a
list of small ones, and the kernel counts uses in each of them once: counted
through nested cases, the work doubles at every level. -/
def ownEntry (s : Scope) (goal t : Expr) : M Expr := do
  let w ← get
  let t ← full t
  if !s.proving || unsettled {w with holes := w.holes.map ({· with kind := .wanted})} t then return t
  -- A proof that nothing counted may only be used where nothing is counted.
  if namesAny w.lawOnly t || namesAny w.lawOnly goal then return t
  let types := s.ctx.map (·.ty)
  let mut used : List Nat := []
  for i in List.range types.length do
    let inTypes := used.any fun j => (types[j]?.map (uses (i-j-1))).getD false
    if inTypes || uses i t || uses i goal then used := used ++ [i]
  if used.any fun i => !((s.ctx[i]?.map (·.mode)) == some .index || (s.ctx[i]?.map (·.mode)) == some reuse) then return t
  -- Variable `i`, counted without the ones that are left out.
  let new := fun (above : Nat) (e : Expr) => mapVars (fun d i =>
    .var ((used.filter fun j => above ≤ j && j < above+i).length+d)) 0 e
  let bind := fun (f : YutaUsage.Calls → Mode → Expr → Expr → Expr) (e : Expr) => used.foldl (fun e i =>
    match s.ctx[i]? with
    | some b => f .many b.mode (new (i+1) b.ty) e
    | none => e) (new 0 e)
  -- Counted within the law, so that every world gives it the same name.
  let stem := s!"{s.inside}.case "
  let key := s!"{stem}{(w.env.globals.filter (·.name.startsWith stem)).length}"
  match w.env.extend ⟨key,⟨reuse,bind .pi goal⟩,.definition (bind .lam t)⟩ with
  | .error _ => return t
  | .ok env =>
    set {w with env}
    return apps (.global key) (used.reverse.map .var)

/-- A part of the matched value is used beside its recursive result. The plain
recursion cannot do that, so its attempt ends here. -/
def usePart : M Unit := do
  if (← get).firstTry then throw "$part"

/-- Try a recursion that has only the results, then one that also has the
parts. Nothing of the first attempt stays, its holes included. -/
def besideResults (run : Bool → M α) : M (α × Bool) := do
  let before ← get
  let first ← try
      set {before with firstTry := true}
      some <$> run false
    catch m => if m == "$part" then pure none else throw m
  let r ← match first with
    | some x => pure (x,false)
    | none => do
      set {before with firstTry := false}
      pure (← run true,true)
  modify fun w => {w with firstTry := before.firstTry}
  return r

mutual
partial def check (s : Scope) (e : Syn) (want : Expr) : M Expr := do
  s.resume (← normal want) fun goal => do
  match e with
  | .hole p x => leave s p x goal .wanted
  | .cases p x e arms => do
    let (v,a) ← proofOf s x none
    let v ← if s.law then s.speakValue (← normal (← full v)) a else pure v
    let arms := arms.map fun (q,b) => (⟨[q],[],b,q.pos⟩ : Rule)
    -- With a name for a waiting call, what is known about it follows into the cases.
    if s.proving && waits v then
      let v ← s.speakValue v (← normal a)
      return ← nameCalls.go (fun s goal n => do
        let some w := if n == 0 then none else s.waiting.head? | matched s goal v a e arms p
        if e == "" then return ← matrix s goal [w.name] arms p
        let (h,same) ← flip s w.proof (← eqType w.type w.name w.call)
        let body ← matrix (s.push ⟨reuse,same⟩ e) (lift 1 goal) [lift 1 w.name] arms p
        return .app (.lam .once reuse same body) h) s goal 0 [v]
    matched s goal v a e arms p
  | .bind p u pat ty x body => do
    let (v,a) ← match ty with
      | some t => do
        let a ← elabType check synth s t
        pure (← check s x a,← normal a)
      | none => proofOf s x none
    match pat with
    | .var _ n =>
      -- In a law the value stays visible, except for evidence, whose value
      -- never matters.
      let evidence := match a with | .fam k _ => isEq k | .pi .. | .sigma .. => true | _ => false
      if s.law && u.isNone && !evidence then
        let v ← s.speakValue (← normal (← full v)) a
        return ← check {s with vars := (n,v)::s.vars} body goal
      let m ← match u with | some m => pure m | none => defaultMode {s with law := false} a
      let b : Binder := ⟨m,a⟩
      return .app (.lam .once m a (← check (s.push b n) body (lift 1 goal))) v
    | .wild _ => do
      let m ← match u with | some m => pure m | none => defaultMode {s with law := false} a
      return .app (.lam .once m a (← check (s.push ⟨m,a⟩ "") body (lift 1 goal))) v
    | _ => matrix s goal [v] [⟨[pat],[],body,p⟩] p
  | .rewrite p back e body => do
    let (h,a) ← proofOf s e none
    let a ← normal a
    let isEquation := match a with | .fam k _ => isEq k | _ => false
    unless isEquation do
      failAt e.pos s!"rewrite needs an equation, but this is {← pretty s a}"
    let (h,a) ← if back then flip s h a else pure (h,a)
    let .fam _ all := a | failAt p "rewrite needs an equation"
    let x := all[all.length-2]?.getD default
    let y := all[all.length-1]?.getD default
    -- The name of a waiting call hides the variable it waits for.
    let hidden := s.waiting.any fun w => replace x y 0 w.call != w.call && replace w.name (.univ 0) 0 goal != goal
    if hidden then
      let plain := s.spell goal
      return ← s.spelled goal (do rewriteGoal h a plain (← check s body (replace x y 0 plain)))
    -- The goal knows it already.
    if x == y then return ← check s body goal
    let next := replace x y 0 goal
    if next == goal then
      return ← undecided s p goal [x] s!"{← pretty s x} does not occur in the goal {← pretty s goal}"
    let rest ← check s body next
    rewriteGoal h a goal rest
  | .lam p ps body => lambda s p ps body goal
  | .tuple p a b => do
    let .sigma c d x t := goal | failAt p s!"a pair cannot have type {← pretty s goal}"
    let some a := a.ty | failAt p "expected a pair"
    let u ← check {s with live := s.live && c.consumes} a x
    let v ← check {s with live := s.live && d.consumes} b (subst [← full u] t)
    return .pack (.sigma c d x t) u v
  | .name p "refl" [] => do
    if (s.vars.lookup "refl").isSome then return ← inferred s e goal
    let .fam k all := goal | failAt p s!"refl proves an equation, but the goal is {← pretty s goal}"
    unless isEq k do failAt p s!"refl proves an equation, but the goal is {← pretty s goal}"
    let x := all[all.length-2]?.getD default
    let y := all[all.length-1]?.getD default
    unless x == y do return ← undecided s p goal [] s!"the two sides differ:\n  {← pretty s x}\n  {← pretty s y}"
    return .intro k 0 all.dropLast
  | .call p (.name _ "absurd" []) [x] => do
    let (h,a) ← proofOf s x none
    match clashing (← normal a) with
    | some ((_,i,_),(_,j,_)) =>
      if i == j then failAt p "both sides start with the same constructor; use inject"
      absurd s goal h
    | none => failAt x.pos s!"absurd needs an equation between two different constructors, but this is {← pretty s a}"
  | .same p .. | .arrow p .. => failAt p "a type cannot be used as a value here"
  | _ => inferred s e goal

/-- Match a value, with the equation `e` between it and each pattern if that has a name. -/
partial def matched (s : Scope) (goal v a : Expr) (e : String) (arms : List Rule) (p : Pos) : M Expr := do
  if e == "" then return ← matrix s goal [v] arms p
  -- Prove it for every value equal to `x`, then use it at `x` itself.
  let a ← normal a
  let x ← s.speakValue (← normal (← full v)) a
  let m ← defaultMode {s with law := false} a
  let same ← eqType (lift 1 a) (lift 1 x) (.var 0)
  let .fam q _ := same | failAt p "missing equation"
  let ix := match a with | .fam _ ix => ix | _ => []
  let s' := (s.push ⟨m,a⟩ "").push ⟨reuse,same⟩ e
  let body ← matrix s' (lift 1 (abstractAt x goal)) [.var 1] arms p
  return apps (.lam .once m a (.lam .once reuse same body)) [v,.intro q 0 (ix ++ [x])]

/-- A proof, about the names that the goal uses for waiting calls. -/
partial def proofOf (s : Scope) (e : Syn) (want : Option Expr) : M (Expr × Expr) := do
  let (h,a) ← synth s e want
  s.speakProof h a

partial def inferred (s : Scope) (e : Syn) (goal : Expr) : M Expr := do
  let (t,a) ← proofOf s e (some goal)
  let a ← normal a
  unless a == goal do
    return ← undecided s e.pos goal [a] s!"type mismatch:\n  found    {← pretty s a}\n  expected {← pretty s goal}"
  return t

partial def lambda (s : Scope) (p : Pos) (ps : List Param) (body : Syn) (goal : Expr) : M Expr := do
  match ps with
  | [] => check s body goal
  | a::ps =>
    let .pi k m x t ← normal goal | failAt p s!"a function cannot have type {← pretty s goal}"
    let name ← match a with
      | .mk _ _ "" (some (.name _ n [])) => pure n
      | .mk q u n (some ty) => do
        let y ← elabType check synth s ty
        unless (← normal y) == (← normal x) do
          failAt q s!"parameter {n} has type {← pretty s y}, but {← pretty s x} was expected"
        if u.isSome && u != some m then failAt q s!"parameter {n} is used differently from its type"
        pure n
      | .mk _ _ n none => pure n
    return .lam k m x (← lambda (s.push ⟨m,x⟩ name) p ps body t)

/-- Apply a term to source arguments, one binder at a time. -/
partial def applyArgs (s : Scope) (p : Pos) (what : String) (f a : Expr) : List Syn → M (Expr × Expr)
  | [] => return (f,a)
  | x::xs => do
    let .pi _ m d t ← normal a | failAt p s!"{what} takes fewer arguments"
    let v ← check {s with live := s.live && m.consumes} x d
    applyArgs s p what (.app f v) (subst [← full v] t) xs

partial def synth (s : Scope) (e : Syn) (want : Option Expr) : M (Expr × Expr) := do
  match e with
  | .name p x targs => do
    if targs.isEmpty then
      if let some t := s.vars.lookup x then
        if s.live && s.sites.any (·.part == t) then usePart
        return (t,← typeOf s t)
    if isUpper x then return ← construct s p e [] want
    if targs.isEmpty && s.sites.any (·.fn == x) then failAt p s!"{x} calls itself without all of its arguments"
    let f ← resolveFn s p e
    if f.thunk then
      let .pi _ _ _ t := f.ty | failAt p "missing type"
      return (.app (.global f.key) nothing,t)
    return (.global f.key,f.ty)
  | .call p (.name _ "inject" []) [x] => do
    let (h,a) ← proofOf s x none
    let some ((_,i,us),(_,j,vs)) := clashing (← normal a)
      | failAt x.pos s!"inject needs an equation between two constructors, but this is {← pretty s a}"
    unless i == j && !us.isEmpty do
      failAt x.pos s!"inject needs the same constructor with fields on both sides, but this is {← pretty s a}"
    let found ← (us.zip vs).zipIdx.mapM fun ((u,v),n) => do
      let a ← typeOf s u
      let (q,qix) ← eqFamily a
      let t ← underEquation s h q qix a fun j b =>
        if j == i then (b.originals.reverse[n]?).getD default else lift b.ctx.length u
      return (t,Expr.fam q (qix ++ [u,v]))
    let some last := found.getLast? | failAt p "inject"
    return found.dropLast.foldr (fun (t,a) (u,b) =>
      let whole := Expr.sigma reuse reuse a (lift 1 b)
      (.pack whole t u,whole)) last
  | .call p f xs => do
    let mut f := f
    if let .name q x targs := f then
      if (s.vars.lookup x).isNone then
        if isUpper x then return ← construct s q f xs want
        if s.sites.any (·.fn == x) then
          let given ← targs.mapM (typeRef s)
          if targs.isEmpty || given == s.tps.map (some ·.2) then return ← selfCall s p x xs
        if targs.isEmpty then f := .name q x (← guess s q x xs want)
    let (g,a) ← synth s f none
    let what := match f with | .name _ x _ => x | _ => "this function"
    applyArgs s p what g a xs
  | .bind .. | .cases .. | .rewrite .. | .lam .. | .tuple .. | .hole .. =>
    match want with
    | some a => return (← check s e a,a)
    | none =>
      if let .tuple _ a b := e then
        if let some x := a.ty then
          let (u,x) ← synth s x none
          let (v,y) ← synth s b none
          let ty := Expr.sigma (← defaultMode {s with law := false} x) (← defaultMode {s with law := false} y) x (lift 1 y)
          return (.pack ty u v,ty)
      failAt e.pos "the type of this expression is not known here; write 'let x: Type = ...'"
  | _ => failAt e.pos "a type cannot be used as a value here"

/-- Type parameters left out of a call, read off its arguments and result. -/
partial def guess (s : Scope) (p : Pos) (x : String) (xs : List Syn) (want : Option Expr) : M (List Syn) := do
  let w ← get
  let some (e : FnEntry) := s.mods.findSome? fun m => w.fns.lookup (m ++ "." ++ x) | return []
  let d := e.decl
  if d.tparams.isEmpty then return []
  let mut found : List (String × TRef) := []
  if let (some a,some t) := (want,d.out) then found := learn w d.tparams t (← normal a) found
  found ← fit s d.tparams (d.params.zip xs |>.filterMap fun (b,x) => b.ty.map (·,x)) found
  let missing := d.tparams.filter fun t => (found.lookup t).isNone
  unless missing.isEmpty do
    failAt p s!"the type parameter {", ".intercalate missing} of {x} is not clear here; write {x}[...]"
  return d.tparams.map fun t => .known ((found.lookup t).getD default)

/-- Read type parameters off values whose types are declared with them. -/
partial def fit (s : Scope) (ps : List String) (xs : List (Syn × Syn)) (found : List (String × TRef)) :
    M (List (String × TRef)) := do
  let mut found := found
  for (t,x) in xs do
    if ps.all fun t => (found.lookup t).isSome then break
    let a ← try some <$> (fun r => r.2) <$> synth s.still x none catch _ => pure none
    if let some a := a then found := learn (← get) ps t (← normal a) found
  return found

partial def selfCall (s : Scope) (p : Pos) (x : String) (xs : List Syn) : M (Expr × Expr) := do
  let sites := s.sites.filter (·.fn == x)
  let some first := sites.head? | failAt p s!"unknown function {x}"
  unless xs.length == first.arity do failAt p s!"{x} takes {first.arity} arguments, but {xs.length} were given"
  let smaller : M (Option RecSite) := do
    let some (.name _ v []) := xs[first.at_]? | return none
    let some t := s.vars.lookup v | return none
    return sites.find? (·.part == t)
  let some site ← smaller
    | failAt p s!"{x} may call itself only on a direct part of the value it matches first"
  let rest := site.open_.filterMap (xs[·]?)
  applyArgs s p x site.result (← typeOf s site.result) rest

partial def construct (s : Scope) (p : Pos) (f : Syn) (xs : List Syn) (want : Option Expr) :
    M (Expr × Expr) := do
  let .name _ c _ := f | failAt p "expected a constructor"
  let w ← get
  let expected ← match want with | some a => some <$> normal a | none => pure none
  let inst ← match expected with
    | some (.fam k ix) =>
      match w.instOf k ix with
      | some i => pure i
      | none => failAt p s!"{c} cannot build {← pretty s (.fam k ix)}"
    | some a => failAt p s!"{c} cannot build a value of type {← pretty s a}"
    | none => do
      -- Without an expected type, only a constructor of one plain type is clear.
      let owners := s.mods.flatMap fun m => w.types.filter fun (k,d,_) =>
        k.startsWith (m ++ ".") && (d.ctors.getD []).any (·.name == c)
      match owners with
      | (k,d,_)::rest =>
        let fields := ((d.ctors.getD []).find? (·.name == c)).elim [] (·.fields)
        let found ← if rest.isEmpty then
            fit s d.tparams (fields.zip xs |>.filterMap fun (b,x) => b.ty.map (·,x)) [] else pure []
        unless rest.isEmpty && d.tparams.all fun t => (found.lookup t).isSome do
          failAt p s!"the type of {c} is not clear here; write 'let x: Type = ...'"
        instance_ check synth (.mk k (d.tparams.map fun t => (found.lookup t).getD default))
      | [] => failAt p s!"unknown constructor {c}"
  if inst.opaque_ || !s.mods.contains inst.owner then
    failAt p s!"the contents of {inst.ref.show false} are not public here"
  let some (_,tag) := inst.ctors.find? (·.1 == c)
    | failAt p s!"{c} is not a constructor of {inst.ref.show false}"
  let some row := (← family (← get).env inst.family).rows[tag]? | failAt p "missing constructor"
  unless row.fields.length == xs.length do
    failAt p s!"{c} takes {row.fields.length} fields, but {xs.length} were given"
  -- Expanding every field at every level would be quadratic in a deep value.
  let dependent := (row.result ++ row.fields.map fun f => (f.binding inst.family).ty).any (anyVar fun _ => true)
  let mut seen : List Expr := []
  let mut out : List Expr := []
  for (x,fd) in xs.zip row.fields do
    let b := fd.binding inst.family
    let v ← check {s with live := s.live && b.mode.consumes} x (subst seen b.ty)
    seen := (← if dependent then full v else pure v)::seen
    out := out ++ [v]
  return (.intro inst.family tag out,.fam inst.family (row.result.map (subst seen)))

/-- Case analysis on several values at once. The first row decides which value
to open next. -/
partial def matrix (s : Scope) (goal : Expr) (xs : List Expr) (rows : List Rule) (p : Pos) : M Expr := do
  let some r := rows.head? | do
    -- A value of a type without constructors closes any goal.
    let v := xs.head?.getD default
    if let .fam k ix ← typeOf s v then
      let some inst := (← get).instOf k ix | failAt p s!"cannot match a value of this type"
      unless inst.opaque_ || !s.mods.contains inst.owner do
        if (← family (← get).env k).rows.isEmpty then
          return .elim k [] (← motiveOf k ix v goal []) [] v
    failAt p "this match has no cases"
  let some c := r.pats.findIdx? (!plain ·) | do
    let bound := (r.pats.zip xs).filterMap fun
      | (.var _ x,t) => some (x,t)
      | _ => none
    check {s with vars := bound ++ r.vars ++ s.vars} r.body goal
  let v := xs[c]?.getD default
  if s.live && s.sites.any (·.part == v) then usePart
  let a ← typeOf s v
  -- A name given to the whole value keeps meaning that value once it is open.
  let rows := rows.map fun r => match r.col c with
    | some (.var _ x) => {r with vars := (x,v)::r.vars}
    | _ => r
  -- A pair written in the match itself is opened without a step.
  if let .pack _ x y := v then
    let rows ← rows.mapM fun r => do
      return {r with pats := r.pats.eraseIdx c ++ (← sidesOf r c p)}
    return ← matrix s goal (xs.eraseIdx c ++ [x,y]) rows p
  match a with
  | .sigma b m x t => do
    let motive := match v with | .var _ => abstractAt v goal | _ => lift 1 goal
    let title := fun (q : Pat) (x : String) => match q with | .var _ y => y | _ => x
    let names := (rows.findSome? fun r => match r.col c with
      | some (.tuple _ a b) => some [title b s!"x{s.ctx.length+1}",title a s!"x{s.ctx.length}"]
      | _ => none).getD ["",""]
    let s2 := s.enter [⟨m,t⟩,⟨b,x⟩] names
    let whole := Expr.pack (lift 2 (.sigma b m x t)) (.var 1) (.var 0)
    let move := fun e => match v with
      | .var _ => replace (lift 2 v) whole 0 e
      | _ => e
    let rows ← rows.mapM fun r => do
      return {(r.map (move ∘ lift 2)) with pats := r.pats.eraseIdx c ++ (← sidesOf r c p)}
    let xs := (xs.eraseIdx c).map (move ∘ lift 2) ++ [.var 1,.var 0]
    return .split v motive (← matrix (s2.mapTerms move) (← normal (exposePair (.sigma b m x t) motive)) xs rows p)
  | .fam k ix => do
    let some inst := (← get).instOf k ix | failAt p s!"cannot match a value of type {← pretty s a}"
    if inst.opaque_ || !s.mods.contains inst.owner then
      failAt p s!"the contents of {inst.ref.show false} are not public here"
    -- Hypotheses about the value move into the goal, so they are refined too.
    let anchors := (match v with | .var i => [i] | _ => []) ++
      ix.filterMap fun | .var i => some i | _ => none
    let mut moved : List Nat := []
    for i in (List.range s.ctx.length).reverse do
      if let some b := s.ctx[i]? then
        unless anchors.contains i do
          -- A law about `f(x)` also refines what is assumed about `f(x)`.
          let same := s.law && !(v matches .var _) && replace v (.univ 0) 0 (lift (i+1) b.ty) != lift (i+1) b.ty
          if same || (anchors ++ moved).any fun j => j > i && uses (j-i-1) b.ty then moved := moved ++ [i]
    -- Equations for the names of calls come first: the rest is said with them.
    let naming := fun i => s.waiting.any (·.proof == .var i)
    let first := (moved.filter naming).length
    moved := moved.filter naming ++ moved.filter (!naming ·)
    let wide := moved.reverse.foldl (fun g i => match s.ctx[i]? with
      | some b => .pi .once b.mode (lift (i+1) b.ty) (abstractAt (.var i) g)
      | none => g) goal
    let f ← family (← get).env k
    let bits := f.rows.map fun row => row.fields.map fun _ => false
    orGuarded s fun s => do
    let gs ← guards s ix
    let motive ← motiveOf k ix v wide gs (if s.law then .many else .once)
    let s := {s with keep := false}
    let possible := fun (row : Row) (j : Nat) => (inst.ctors.any (·.2 == j)) && (clashOf row ix).isNone
    let branch := fun (used : List Nat) (((row,j),mask) : (Row × Nat) × List Bool) => do
      let b ← branchScope k row mask motive
      let g ← branchGoal b k j row motive
      let n := b.ctx.length
      let whole := Expr.intro k j b.originals.reverse
      let title := (inst.ctors.find? (·.2 == j)).map Prod.fst
      let s' := s.enter b.ctx (branchNames s.ctx.length rows c (title.getD "") mask)
      -- In a law, a variable index means what this case says it is.
      let result ← row.result.mapM fun r => normal (subst b.originals r)
      let same := if s.law then ix.zip result else []
      let move := fun e =>
        let e := match v with
          | .var _ => replace (lift n v) whole 0 e
          | _ => e
        same.foldl (fun e (i,r) => match i with
          | .var _ => replace (lift n i) r 0 e
          | _ => e) e
      let clash := clashOf row ix
      if !possible row j then
        let held := s'.single n ++ used.map (· + n)
        if gs.isEmpty then
          unless held.isEmpty do failAt p s!"{noValue}: {← pretty s' g}"
          return b.abstractBody (← impossible s' g p)
        return b.abstractBody (← enterGuards s' held gs clash g fun s g => impossible s g p)
      let some name := title | failAt p "match"
      let rows ← openRows inst rows c name n (move ∘ lift n)
      if rows.isEmpty && clash.isNone then failAt p s!"no case for {name}"
      let xs := (xs.eraseIdx c).map (move ∘ lift n) ++ b.originals.reverse
      let m := gs.length
      let body ← enterGuards (s'.mapTerms move) [] gs clash g fun s g =>
        reopen s ((moved.take first).map (· + n + m)) g fun s g ren => do
          let xs := xs.map (ren ∘ lift m)
          let soon := xs.filterMap fun | .var i => some i | _ => none
          nameCalls s soon g fun s g d =>
            reopen s ((moved.drop first).map (· + n + m + first + d)) g fun s g again => do
              ownEntry s g (← matrix s g (xs.map (again ∘ lift d)) (rows.map (·.map (again ∘ lift d ∘ ren ∘ lift m))) p)
      return b.abstractBody body
    -- A branch that cannot happen uses the same resources as the others.
    let cases := f.rows.zipIdx.zip bits
    let mut arms : List (Nat × Expr) := []
    for c in cases.filter fun ((row,j),_) => possible row j do
      arms := arms ++ [(c.1.2,← branch [] c)]
    let made := arms.map (·.2)
    let used := (s.single s.ctx.length).filter fun i => made.any (uses i)
    for c in cases.filter fun ((row,j),_) => !possible row j do
      arms := arms ++ [(c.1.2,← branch used c)]
    let all := cases.map fun ((_,j),_) => (arms.lookup j).getD default
    return apps (.elim k bits motive all v) (gs.map Guard.proof ++ moved.map .var)
  | _ => failAt p s!"cannot match a value of type {← pretty s a}"

/-- Bring moved hypotheses back into scope under their old names. -/
partial def reopen (s : Scope) (old : List Nat) (goal : Expr)
    (k : Scope → Expr → (Expr → Expr) → M Expr) : M Expr :=
  go s old goal id k
where
  go (s : Scope) (old : List Nat) (goal : Expr) (ren : Expr → Expr)
      (k : Scope → Expr → (Expr → Expr) → M Expr) : M Expr := do
    match old with
    | [] => k s goal ren
    | i::rest =>
      let .pi c m a t ← normal goal | throw "lost hypothesis"
      let step := fun e => replace (.var (i+1)) (.var 0) 0 (lift 1 e)
      let name := s.names[i]?.getD ""
      let s' := (s.enter [⟨m,a⟩] [name]).mapTerms (replace (.var (i+1)) (.var 0) 0)
      return .lam c m a (← go s' (rest.map (·+1)) t (step ∘ ren) k)

/-- A case whose sort or index rules it out still needs some kernel term. -/
partial def impossible (s : Scope) (goal : Expr) (p : Pos) : M Expr := do
  try filler s goal
  catch _ => failAt p s!"{noValue}: {← pretty s goal}"

partial def resolveFn (s : Scope) (p : Pos) (e : Syn) : M FnInfo := do
  let .name _ x targs := e | failAt p "expected a function"
  let w ← get
  let some key := s.mods.findSome? fun m =>
      let k := m ++ "." ++ x
      if w.fns.any (·.1 == k) then some k else none
    | failAt p s!"unknown name {x}"
  let args ← targs.mapM fun a => do
    match ← typeRef s a with
    | some t => pure t
    | none => failAt a.pos "a type argument must be a type without values in it"
  demand p key args

/-- Elaborate a function on first use, together with the functions that call
it back. -/
partial def demand (p : Pos) (base : String) (targs : List TRef) : M FnInfo := do
  let w ← get
  let some generic := w.fns.lookup base | failAt p s!"unknown name {base}"
  unless generic.decl.tparams.length == targs.length do
    failAt p s!"{short base} takes {generic.decl.tparams.length} type parameters; write {short base}[...]"
  let key ← instanceKey base targs
  let some entry := (← get).fns.lookup key | failAt p "unknown name"
  match entry.state with
  | .done f => return f
  | .busy => failAt p s!"{short base} depends on itself"
  | .pending =>
    let keep := (← get).firstTry
    let f ← define key base entry
    modify fun w => {w with firstTry := keep}
    return f

partial def setState (key : String) (st : State) : M Unit :=
  modify fun w => {w with fns := w.fns.map fun (k,e) => if k == key then (k,{e with state := st}) else (k,e)}

/-- Parameters, result and usage of a function. A filler may leave out what
the hole already says, and may not contradict it. -/
partial def signature (key base : String) (entry : FnEntry) : M (List String × List Binder × Expr) := do
  let d := entry.decl
  let w ← get
  let owner := (base.splitOn ".").head!
  let hole := w.fillers.findSome? fun (h,by_) =>
    if by_ == owner then (w.fns.lookup (h ++ "." ++ d.name)).filter (·.decl.body.isNone) |>.map
      ((h ++ "." ++ d.name),·) else none
  let names := d.params.map fun a =>
    match a with | .mk _ _ "" (some (.name _ x [])) => x | a => a.name
  match hole with
  | none =>
    let s : Scope := {mods := entry.scope, tps := entry.tps, law := d.law, live := false}
    let spec := w.fillers.find? (·.2 == owner)
    if let (some a,some (h,_)) := (d.params.find? (·.ty.isNone),spec) then
      failAt a.pos s!"the type of {a.name} is missing, and {h} has no {d.name} to take it from"
    let (s',bs) ← telescope check synth s d.params
    let some out := d.out | failAt d.pos s!"write the result type of {d.name}"
    return (names,bs,← normal (← elabType check synth s' out))
  | some (hk,h) =>
    if h.decl.law != d.law then failAt d.pos s!"{d.name} must be declared with the same keyword as in the Spec"
    unless h.decl.tparams.length == entry.tps.length do
      failAt d.pos s!"{d.name} has {h.decl.tparams.length} type parameters in the Spec"
    let (_,bs,out) ← signature hk hk {h with tps := h.decl.tparams.zip (entry.tps.map Prod.snd)}
    unless bs.length == names.length do
      failAt d.pos s!"{d.name} has {bs.length} parameters in the Spec, but {names.length} here"
    let mut s : Scope := {mods := entry.scope, tps := entry.tps, law := d.law, live := false}
    for (a,b) in d.params.zip bs do
      if a.usage.isSome && a.usage != some b.mode then
        failAt a.pos s!"{a.name} is used differently from the Spec"
      if let .mk q _ n (some t) := a then
        unless n == "" do
          let x ← normal (← elabType check synth s t)
          unless x == (← normal b.ty) do
            failAt q s!"{n} has type {← pretty s x}, but the Spec says {← pretty s b.ty}"
      s := s.push b (match a with | .mk _ _ "" (some (.name _ x [])) => x | a => a.name)
    if let some t := d.out then
      let x ← normal (← elabType check synth s t)
      unless x == out do
        failAt t.pos s!"{d.name} returns {← pretty s x}, but the Spec says {← pretty s out}"
    let _ := key
    return (names,bs,out)

partial def define (key base : String) (entry : FnEntry) : M FnInfo := do
  let d := entry.decl
  let w ← get
  let owner := (base.splitOn ".").head!
  let some body := d.body | do
    -- A hole: use the module that fills it, or leave an unknown.
    match (w.fillers.filter (·.1 == owner)).findSome? fun (_,by_) =>
        if w.fns.any (·.1 == by_ ++ "." ++ d.name) then some (by_ ++ "." ++ d.name) else none with
    | some k => do
      let f ← demand d.pos k (entry.tps.map Prod.snd)
      setState key (.done f)
      return f
    | none =>
      unless w.assume do
        failAt d.pos s!"nothing fills the {if d.law then "law" else "function"} {d.name}"
      setState key .busy
      let (names,bs,out) ← signature key base entry
      let (thunk,ty,_) ← delay names (pis false bs out) default
      let env ← (← get).env.extend ⟨key,⟨reuse,ty⟩,.external⟩
      if d.law && bs.any (·.mode == lin) then modify fun w => {w with lawHoles := key::w.lawHoles}
      let s := (names.zip bs).foldl (fun s (x,b) => s.push b x) ({mods := entry.scope, law := d.law} : Scope)
      let h : Hole := {
        key, pos := d.pos, kind := .assumed, names := s.names, ctx := s.ctx, goal := out
        asks := ← pretty s out, known := ← inScope s}
      modify fun w => {w with env, holes := w.holes ++ [h]}
      let f : FnInfo := ⟨key,names,d.law,ty,thunk⟩
      setState key (.done f)
      return f
  -- Functions of the same module that call each other are defined together.
  let refsOf := fun k => match w.fns.lookup k with
    | some (e : FnEntry) => (Item.fn e.decl).refs.filterMap fun x =>
      let k := owner ++ "." ++ x
      if w.fns.any (·.1 == k) then some k else none
    | none => []
  let rec reach (todo seen : List String) : Nat → List String
    | 0 => seen
    | n+1 => match todo with
      | [] => seen
      | k::ks => if seen.contains k then reach ks seen n else reach (refsOf k ++ ks) (k::seen) n
  let near := fun k => reach (refsOf k) [] 4096
  let mates := (near base).filter fun k => k != base && (near k).contains base
  if mates.isEmpty then
    setState key .busy
    let (names,bs,out) ← signature key base entry
    let ty := pis false bs out
    let term ← lams bs <$> single key entry names bs out body
    finish key d names ty term
  else
    -- They share their type parameters, so all are made at the same types.
    let targs := entry.tps.map (·.2)
    let group ← (base::mates).mapM fun k => do
      let some (e : FnEntry) := w.fns.lookup k | failAt d.pos s!"unknown name {short k}"
      unless e.decl.tparams.length == targs.length do
        failAt e.decl.pos s!"{short base} and {short k} call each other, so they need the same type parameters"
      return (← instanceKey k targs,k)
    together group
    let some {state := .done f, ..} := (← get).fns.lookup key | failAt d.pos "missing definition"
    return f

partial def finish (key : String) (d : FnDecl) (names : List String) (ty term : Expr) : M FnInfo := do
  let (thunk,ty,term) ← delay names ty term
  let w ← get
  let mode := if shareShape w.env.data ty then reuse else lin
  let whole := expand w.defs term
  let w ← share d w ⟨key,⟨mode,ty⟩,.definition whole⟩
  let borrowed := w.lawOnly.filter fun k => namesAny [k] ty || namesAny [k] whole
  if let some k := if d.law then none else borrowed.head? then
    failAt d.pos s!"{d.name} is a function, but it uses the law {short k}, whose proof does not count single-use values; only laws may use it"
  let attempt := if d.law then
      if borrowed.isEmpty then w.env.extend ⟨key,⟨mode,ty⟩,.definition whole⟩ else .error "binder usage"
    else
    match w.env.extend ⟨key,⟨mode,ty⟩,.definition term⟩ with
    | .ok e => .ok e
    | .error _ => w.env.extend ⟨key,⟨mode,ty⟩,.definition whole⟩
  match attempt with
  | .error m => do
    unless d.law && mode == reuse do failAt d.pos (explain d m)
    -- A proof is never run, so it may be checked where nothing is consumed.
    let proof : Err Env := do
      same (← infer w.env limit false [] whole).ty ty
      w.env.extend ⟨key,⟨reuse,ty⟩,.external⟩
    let env ← match proof with
      | .ok env => pure env
      | .error m => failAt d.pos (explain d m)
    if ← countedHole key then
      failAt d.pos s!"{d.name} fills a law that functions may use, so its proof must count every use; {explain d m}"
    set {w with env, unspent := (key,ty,whole)::w.unspent}
    let f : FnInfo := ⟨key,names,d.law,ty,thunk⟩
    setState key (.done f)
    return f
  | .ok env =>
    set {w with env, defs := if d.law then w.defs else (key,whole)::w.defs}
    unless d.law do
      let rec strip : Nat → Expr → Option Expr
        | 0,t => some t
        | n+1,.lam _ _ _ t => strip n t
        | _,_ => none
      if let some t := strip (if thunk then 1 else names.length) (← normal whole) then
        let trivial := match t with | .var _ | .intro .. => true | _ => false
        unless trivial do
          let rec small : Expr → List (List Expr)
            | .pi _ _ (.fam k []) t => ((w.env.families.lookup k).elim [] fun (_,f) =>
                f.rows.zipIdx.filterMap fun (r,j) => if r.fields.isEmpty then some (.intro k j []) else none) :: small t
            | .pi _ _ _ t => [] :: small t
            | _ => []
          modify fun w => {w with shapes := ⟨key,names.length,t,small ty⟩::w.shapes}
    let f : FnInfo := ⟨key,names,d.law,ty,thunk⟩
    setState key (.done f)
    return f

/-- Decide which hole uses each single-use value. Every division that the
kernel accepts is kept in the report, since the author may still choose. -/
partial def share (d : FnDecl) (w : World) (e : Entry) : M World := do
  let .definition term := e.source | return w
  let mine := w.holes.filter fun h => !h.budget.isEmpty && namesGlobal h.key term
  let pairs := mine.flatMap fun h => h.budget.map fun (i,_) => (h.key,i)
  if pairs.isEmpty then return w
  if pairs.length > 10 then failAt d.pos s!"{d.name} has too many single-use values at its holes to divide them; fill some holes first"
  let retype := fun (chosen : List (String × Nat)) =>
    let globals := w.env.globals.map fun g =>
      match mine.find? (·.key == g.name) with
      | some h =>
        let takes := chosen.filterMap fun (k,i) => if k == h.key then some i else none
        {g with binding := {g.binding with ty := h.type takes}}
      | none => g
    {w.env with globals}
  let choices := (pairs.foldr (fun p acc => acc ++ acc.map (p :: ·)) [[]]).filter fun c => (retype c).extend e |>.isOk
  let some first := choices.head? | return w
  let holes := w.holes.map fun h =>
    if !mine.any (·.key == h.key) then h else
    {h with budget := h.budget.map fun (i,_) =>
      let here := choices.filter (·.contains (h.key,i))
      let name := h.names[i]?
      let others := (mine.filter fun o => o.key != h.key && o.budget.any fun (j,_) =>
        o.names[j]? == name && choices.any fun c => c.contains (o.key,j) && !c.contains (h.key,i)).map (short ·.key)
      let others := ", ".intercalate others
      (i,if here.length == choices.length then "use it exactly once here"
        else if here.isEmpty then "used elsewhere; only types and laws may mention it here"
        else s!"use it exactly once, here or in {others}")}
  return {w with env := retype first, holes}
where
  namesGlobal (k : String) (t : Expr) : Bool :=
    unsettled {holes := [{key := k, pos := {}, kind := .wanted, names := [], ctx := [], goal := default}]} t

/-- The body of a function that calls no other function back. -/
partial def single (key : String) (entry : FnEntry) (names : List String) (bs : List Binder) (out : Expr) (body : Syn) :
    M Expr := do
  let d := entry.decl
  let s := (names.zip bs).foldl (fun s (x,b) => s.push b x)
    ({mods := entry.scope, tps := entry.tps, law := d.law, inside := key} : Scope)
  let calls := selfCalls d.name names body
  -- A hole may still want to call the function on a smaller part.
  let mut early := false
  if calls.isEmpty then
    if let .cases _ (.name _ x []) _ _ := body then
      if body.open_ && names.contains x then
        early := d.law || (← (out :: (s.ctx.zipIdx.map fun (b,i) => lift (i+1) b.ty)).allM (isInfo s.mods))
    unless early do
      let soon := match body with
        | .cases _ (.name _ x []) _ _ => (names.idxOf? x).toList.map (names.length-1-·)
        | _ => []
      return ← nameCalls s soon (← normal out) fun s out _ => check s body out
  let .cases p (.name _ x []) _ arms := body
    | failAt d.pos s!"{d.name} calls itself, so its body must start with a match on a parameter"
  let some r := names.idxOf? x | failAt p s!"{x} is not a parameter of {d.name}"
  -- Arguments that every call passes on unchanged stay outside the recursion.
  let fixed := fun q => !body.open_ && calls.all fun (xs,bound) => match (xs[q]? : Option Syn),(names[q]? : Option String) with
    | some (.name _ y []),some n => y == n && !bound.contains n
    | _,_ => false
  let n := names.length
  let slot := fun q => n-1-q
  let ix ← match ← typeOf s (.var (slot r)) with
    | .fam _ ix => pure ix
    | _ => failAt p s!"{x} cannot be matched"
  let anchors := slot r :: ix.filterMap fun | .var i => some i | _ => none
  let mut open_ : List Nat := []
  for q in List.range n do
    unless anchors.contains (slot q) do
      let ty := (s.ctx[slot q]?.map (·.ty)).getD default
      let depends := (anchors ++ open_.map slot).any fun j => j > slot q && uses (j-slot q-1) ty
      if !fixed q || depends then open_ := open_ ++ [q]
  nameCalls s (slot r :: open_.map slot) out fun s out _ => do
  let task : Task := ⟨d.name,d.law,names,s,r,open_,out,arms.map fun (q,b) => ⟨[q],[],b,q.pos⟩,p,false⟩
  let (t,part) ← besideResults (recurse task)
  return apps t ((if part && !d.law then [task.subject] else []) ++ open_.map (.var ∘ task.slot))

/-- Structural recursion for one function, in the scope of its parameters. -/
partial def recurse (t : Task) (part : Bool) : M Expr := do
  orGuarded t.scope fun s => do
  let .fam k ix ← typeOf s t.subject | failAt t.pos s!"{t.name} cannot match this value"
  public_ s k ix t.pos
  let goal ← t.motive part
  let gs ← guards s ix
  let s := {s with keep := false}
  let motive ← motiveOf k ix t.subject goal gs
  let f ← family (← get).env k
  let some inst := (← get).instOf k ix | failAt t.pos s!"{t.name} cannot match this value"
  -- Parts of a type that refers to this one share its family, but stay fields.
  let routes := routesTo f inst.sort.isPrefixOf
  let arms ← (f.rows.zipIdx.zip routes).mapM fun ((row,j),bits) => do
    let b ← branchScope k row bits motive
    let g ← branchGoal b k j row motive
    let title := ((inst.ctors.find? (·.2 == j)).map Prod.fst).getD ""
    let s' := s.enter b.ctx (branchNames s.ctx.length t.arms 0 title bits)
    let results := (row.fields.zip (bits.zip (b.originals.reverse.zip b.slots))).zipIdx.filterMap fun
      | ((_,true,x,slot),i) => some ⟨t,i,x,slot⟩
      | _ => none
    -- A smaller part has its own indices, which its hypothesis asks about.
    let ready : List Result ← results.mapM fun (r : Result) => do
      return {r with value := apps r.value ((← ownGuards s' gs r.part).map Guard.proof)}
    let m := gs.length
    let body ← enterGuards s' (s'.single b.ctx.length) gs (clashOf row ix) g fun s g =>
      arm t part inst k j s g (b.originals.reverse.map (lift m)) (ready.map (·.map (lift m)))
    return b.abstractBody body
  let whole := apps (.elim k routes motive arms t.subject) (gs.map Guard.proof)
  unless part && t.law do return whole
  let .sigma _ _ _ (.sigma _ _ _ body) := goal | failAt t.pos "recursion"
  return .split whole (lift 1 (lower 2 0 body)) (.split (.var 0) (lift 3 (lower 2 0 body)) (.var 0))

/-- The guards that a recursive result asks for. They hold only when the part
has the same fixed indices as the value itself. -/
partial def ownGuards (s : Scope) (gs : List Guard) (x : Expr) : M (List Guard) := do
  if gs.isEmpty then return []
  let .fam _ ix ← typeOf s x | throw "lost guard"
  return gs.map fun g => {g with value := ix[g.at_]?.getD default}

/-- One branch of a recursion. `results` pairs each smaller part with what the
recursion returned for it. -/
partial def arm (t : Task) (part : Bool) (inst : Inst) (k : String) (j : Nat) (s : Scope) (goal : Expr)
    (fields : List Expr) (results : List Result) : M Expr := do
  let some (name,_) := inst.ctors.find? (·.2 == j) | impossible s goal t.pos
  let n := fields.length
  -- Give the matched parameter its constructor and run the source cases.
  let cases := fun (s : Scope) (goal : Expr) (fields : List Expr) => do
    let whole := Expr.intro k j fields
    let info ← isInfo s.mods (← typeOf t.scope t.subject)
    let depth := s.ctx.length - t.scope.ctx.length
    let x := lift depth t.subject
    let move := if info && !t.grouped then replace x whole 0 else id
    let s := if t.grouped && info then {s with vars := (t.names[t.at_]?.getD "",whole)::s.vars} else s.mapTerms move
    let rows ← openRows inst t.arms 0 name n (move ∘ lift (if t.grouped then 0 else depth))
    if rows.isEmpty then failAt t.pos s!"no case for {name}"
    matrix s goal fields rows t.pos
  let entered := fun (s : Scope) (goal : Expr) (fields : List Expr) =>
    nameCalls s [] goal fun s goal d => openParams s (t.changing s) goal (fields.map (lift d)) cases
  unless part do
    return ← entered {s with sites := results.map Result.site} goal fields
  if t.law then
    let next := fun (s : Scope) goal fields (sites : List Result) =>
      entered {s with sites := sites.map Result.site} goal fields
    return ← carry t k j s goal fields results [] next
  let .pi c m a rest := goal | failAt t.pos "recursion"
  let s1 := s.push ⟨m,a⟩ ""
  -- The value is passed again, so its parts are available beside the results.
  return .lam c m a (← openParams s1 (t.changing s1) rest (results.map (lift 1 ·.value)) fun s goal values => do
    let depth := s.ctx.length - s1.ctx.length
    let v := Expr.var depth
    let .fam _ ix ← typeOf s v | failAt t.pos "recursion"
    let motive ← motiveOf k ix v goal
    let f ← family (← get).env k
    let bits := f.rows.map fun row => row.fields.map fun _ => false
    let arms ← (f.rows.zipIdx.zip bits).mapM fun ((row,i),mask) => do
      let b ← branchScope k row mask motive
      let g ← branchGoal b k i row motive
      let s' := s.enter b.ctx (branchNames s.ctx.length t.arms 0 name mask)
      if i != j then return b.abstractBody (← impossible s' g t.pos)
      let own := b.originals.reverse
      let sites := (results.zip values).map fun (r,v) =>
        let x := own[r.field]?.getD default
        r.task.site x (.app (lift b.ctx.length v) x)
      return b.abstractBody (← cases {s' with sites} g own)
    return .elim k bits motive arms v)

/-- Bind the parameters that change between calls. Terms in `keep` follow. -/
partial def openParams (s : Scope) (ps : List (String × Expr)) (goal : Expr) (keep : List Expr)
    (k : Scope → Expr → List Expr → M Expr) : M Expr := do
  match ps with
  | [] => k s goal keep
  | (x,old)::ps =>
    let .pi c m a t ← normal goal | throw "recursion: missing parameter"
    let s' := (s.push ⟨m,a⟩ x).mapTerms (replace (lift 1 old) (.var 0) 0)
    return .lam c m a (← openParams s' (ps.map fun (x,t) => (x,lift 1 t)) t (keep.map (lift 1)) k)

/-- For a law: replace each smaller part by the copy its result came with. -/
partial def carry (t : Task) (k : String) (j : Nat) (s : Scope) (goal : Expr) (fields : List Expr)
    (results sites : List Result)
    (go : Scope → Expr → List Expr → List Result → M Expr) : M Expr := do
  match results with
  | [] => do
    let whole := Expr.intro k j fields
    let .sigma _ _ _ rest := goal | failAt t.pos "recursion"
    let second ← normal (subst [whole] rest)
    let .sigma _ _ eq body := second | failAt t.pos "recursion"
    let .fam q all := eq | failAt t.pos "recursion"
    let proof := Expr.intro q 0 all.dropLast
    let body ← normal (subst [proof] body)
    return .pack goal whole (.pack second proof (← go s body fields sites))
  | this::results => do
    let (x,r) := (this.part,this.value)
    let .sigma m1 m2 a rest ← typeOf s r | failAt t.pos "recursion"
    let .sigma n1 n2 eq body := rest | failAt t.pos "recursion"
    -- Newest first: result about x, x == copy, the pair of both, the copy.
    let name := match x with | .var i => s.names[i]?.getD "" | _ => ""
    let s4 := (s.enter [⟨m2,rest⟩,⟨m1,a⟩] ["",name]).enter
      [⟨n2,lift' 1 body⟩,⟨n1,lift 1 eq⟩] ["",""]
    let x4 := lift 4 x
    let about ← typeOf s4 (.var 0)
    let goal4 := lift 4 goal
    let at_ := fun (z : Expr) (n : Nat) =>
      let side := fun g => replace (lift n x4) z 0 (lift n g)
      Expr.pi .once n2 (side about) (lift 1 (side goal4))
    let new := fun e => replace x4 (.var 3) 0 (lift 4 e)
    let about' := replace x4 (.var 3) 0 about
    let s5 := (s4.mapTerms (replace x4 (.var 3) 0)).push ⟨n2,about'⟩ ""
    let up := fun e => lift 1 (new e)
    let sites := sites.map (·.map up)
    let rest ← carry t k j s5 (up goal) (fields.map up) (results.map (·.map up))
      (sites ++ [{this with part := .var 4, value := .var 0}]) go
    let inner := .app (← transport (.var 1) (← typeOf s4 (.var 1)) at_ (.lam .once n2 about' rest)) (.var 0)
    return .split r (lift 1 goal) (.split (.var 0) (lift 3 goal) inner)
where
  lift' (n : Nat) (e : Expr) : Expr := mapVars (fun d i => .var (i+n+d)) 1 e

partial def selfCalls (f : String) (_names : List String) (e : Syn) : List (List Syn × List String) :=
  go [] e
where
  go (bound : List String) : Syn → List (List Syn × List String)
    | .known _ => []
    | .name _ x _ => if x == f && !bound.contains f then [([],bound)] else []
    | .call _ (.name p x ts) xs =>
      (if x == f && !bound.contains f then [(xs,bound)] else go bound (.name p x ts)) ++ xs.flatMap (go bound)
    | .call _ g xs => go bound g ++ xs.flatMap (go bound)
    | .same _ a b => go bound a ++ go bound b
    | .arrow _ _ ps t | .lam _ ps t =>
      ps.flatMap (fun a => (a.ty.map (go bound)).getD []) ++ go (ps.map Param.name ++ bound) t
    | .tuple _ a t => (a.ty.map (go bound)).getD [] ++ go (a.name::bound) t
    | .cases _ x e arms => go bound x ++ arms.flatMap fun (q,b) => go (e :: q.binds ++ bound) b
    | .bind _ _ q t x b => (t.map (go bound)).getD [] ++ go bound x ++ go (q.binds ++ bound) b
    | .rewrite _ _ e b => go bound e ++ go bound b
    | .hole .. => []

/-- Functions or laws that call each other. The recursion returns all of
their results at once; a function reads its own. Each has its name
at the types it is made for, and its name in the source. -/
partial def together (group : List (String × String)) : M Unit := do
  let tasks ← group.mapM fun (key,base) => do
    let some entry := (← get).fns.lookup key | throw s!"unknown name {key}"
    setState key .busy
    let d := entry.decl
    let (names,bs,out) ← signature key base entry
    let s := (names.zip bs).foldl (fun s (x,b) => s.push b x)
      ({mods := entry.scope, tps := entry.tps, law := d.law, inside := key} : Scope)
    let some (.cases p (.name _ x []) _ arms) := d.body
      | failAt d.pos s!"{d.name} calls itself through others, so its body must start with a match on a parameter"
    let some r := names.idxOf? x | failAt p s!"{x} is not a parameter of {d.name}"
    let task : Task := ⟨d.name,d.law,names,s,r,(List.range names.length).filter (· != r),out,
      arms.map fun (q,b) => ⟨[q],[],b,q.pos⟩,p,true⟩
    return (key,d,bs,task)
  let (terms,part) ← besideResults (groupBodies (tasks.map (·.2.2.2)))
  for ((key,d,bs,t),body) in tasks.zip terms do
    let args := (if part && !t.law then [t.subject] else []) ++ t.open_.map (.var ∘ t.slot)
    discard <| finish key d t.names (pis false bs t.out) (lams bs (apps body args))

partial def groupBodies (tasks : List Task) (part : Bool) : M (List Expr) := do
  let some first := tasks.head? | throw "empty group"
  unless tasks.all (·.law == first.law) do failAt first.pos "a law and a function cannot call each other"
  let kinds ← tasks.mapM fun t => do
    let .fam k ix ← typeOf t.scope t.subject | failAt t.pos s!"{t.name} cannot match this value"
    public_ t.scope k ix t.pos
    if anyVar (fun _ => true) (.fam k ix) then failAt t.pos "functions that call each other cannot match an indexed value yet"
    return (k,ix)
  let some (k,_) := kinds.head? | throw "empty group"
  unless kinds.all (·.1 == k) do
    failAt first.pos "functions that call each other must match values of types that refer to each other"
  -- Laws that use a part of the value beside their hypotheses get the value
  -- back once, for all of them, with a proof that it is the same.
  let copied := part && first.law
  -- Each result, as a type depending on the matched value alone.
  let results ← tasks.mapM fun t => do
    let g := lower t.scope.ctx.length 1 (abstractAt t.subject (← t.motive (part && !t.law)))
    if !t.law && uses 0 g then failAt t.pos "functions that call each other need plain result types"
    return g
  orGuarded {(default : Scope) with law := first.law} fun outer => do
  let bundle := "results " ++ "+".intercalate (tasks.map (·.name)) ++ s!" {(← get).env.families.length}"
  let mut body := default
  let guardsOf ← (tasks.zip kinds).mapM fun (t,(_,ix)) => guards {t.scope with keep := outer.keep} ix
  let results ← (results.zip guardsOf).mapM fun (r,gs) =>
    if gs.isEmpty then pure r else guarded k 1 gs r
  let f ← family (← get).env k
  -- With guards, the results depend on which of the types is matched.
  let shown := if guardsOf.all (·.isEmpty) then [] else f.indices
  if !shown.isEmpty && f.indices.length != 1 then throw "group"
  if first.law then
    let some last := results.getLast? | throw "empty group"
    body := results.dropLast.foldr (fun a t => .sigma reuse reuse a (lift 1 t)) last
    if copied then
      let a := Expr.fam k ((List.range (← family (← get).env k).indices.length).reverse.map fun i => .var (i+1))
      body := .sigma reuse reuse a (.sigma reuse reuse (← eqType (lift 1 a) (.var 1) (.var 0)) (lift 2 body))
  else
    let fields := shown.map (Field.stored ⟨.index,·⟩) ++
      results.zipIdx.map fun (a,m) => .stored ⟨reuse,if shown.isEmpty then lower 1 0 a else lift m (lower 1 0 a)⟩
    match declareData (← get).env bundle ⟨shown,[⟨fields,shown.map fun _ => .var results.length⟩]⟩ with
    | .ok env => modify fun w => {w with env}
    | .error _ => failAt first.pos "functions that call each other must return information, not a resource"
    body := .fam bundle (shown.map fun _ => .var 1)
  let motive := f.indices.foldr (.lam .many .index)
    (.lam .many .index (.fam k ((List.range f.indices.length).reverse.map .var)) body)
  let routes := routesTo f fun ix => kinds.any (·.2 == ix)
  let arms ← (f.rows.zipIdx.zip routes).mapM fun ((row,j),bits) => do
    let b ← branchScope k row bits motive
    let own := b.originals.reverse
    let g ← branchGoal b k j row motive
    let base : Scope := {mods := [], law := first.law}
    let title := (((← get).insts.filter (·.family == k)).findSome? fun i =>
      (i.ctors.find? (·.2 == j)).map Prod.fst).getD ""
    let s := base.enter b.ctx (branchNames 0 (tasks.flatMap (·.arms)) 0 title bits)
    -- The recursive results of each field, for one arm of the whole group.
    let slots := (row.fields.zip (bits.zip (own.zip b.slots))).zipIdx.filterMap fun
      | ((.child _ ci,true,x,slot),i) => some (ci,(⟨first,i,x,slot⟩ : Result))
      | _ => none
    let go := fun (s : Scope) (g : Expr) (own : List Expr) (now : List Result) => do
      let goals ← if first.law then pure (parts tasks.length g) else
        (results.mapM fun a => normal (if shown.isEmpty then lift s.ctx.length (lower 1 0 a)
          else subst row.result (lower 1 0 a)) : M (List Expr))
      let values ← now.mapM fun r => (tasks.zip kinds).zipIdx.filterMapM fun ((t,(_,ix)),m) => do
        unless (slots.find? (·.2.field == r.field)).map (·.1) == some ix do return none
        let v ← component (typeOf s r.value) first.law bundle results r.value m
        return some (⟨t,r.field,r.part,apps v ((guardsOf[m]?.getD []).map Guard.proof)⟩ : Result)
      let terms ← ((tasks.zip (kinds.zip guardsOf)).zip goals).mapM fun ((t,((_,ix),(gs : List Guard))),g) => do
        let some inst := (← get).instOf k ix | failAt t.pos s!"{t.name} cannot match this value"
        let title := ((inst.ctors.find? (·.2 == j)).map Prod.fst).getD ""
        let names := if copied then s.names else branchNames 0 t.arms 0 title bits
        let s := {s with mods := t.scope.mods, tps := t.scope.tps, inside := t.scope.inside, names}
        let m := gs.length
        enterGuards s (s.single b.ctx.length) gs (clashOf row ix) g fun s g =>
          return ← ownEntry s g (← arm t (part && !copied) inst k j s g (own.map (lift m)) (values.flatten.map (·.map (lift m))))
      return if first.law then packs g terms else .intro bundle 0
        ((if shown.isEmpty then [] else row.result) ++ terms)
    if copied then return b.abstractBody (← carry first k j s g own (slots.map (·.2)) [] go)
    return b.abstractBody (← go s g own (slots.map (·.2)))
  tasks.zipIdx.mapM fun (t,m) => do
    let mut whole := Expr.elim k routes motive arms t.subject
    let some (_,ix) := kinds[m]? | throw "group"
    let mut type ← normal (apps motive (ix ++ [t.subject]))
    if copied then
      let .sigma _ _ _ (.sigma _ _ _ body) := type | throw "group"
      type := lower 2 0 body
      whole := .split whole (lift 1 (lower 2 0 body)) (.split (.var 0) (lift 3 (lower 2 0 body)) (.var 0))
    let all := type
    let v ← component (pure all) first.law bundle results whole m
    return apps v ((guardsOf[m]?.getD []).map Guard.proof)
where
  parts : Nat → Expr → List Expr
    | n+2,.sigma _ _ a t => a :: parts (n+1) (lower 1 0 t)
    | _,t => [t]
  packs : Expr → List Expr → Expr
    | .sigma b c a t,x::y::xs => .pack (.sigma b c a t) x (packs (lower 1 0 t) (y::xs))
    | _,x::_ => x
    | _,[] => default

/-- Read one of the results that a group computes together. `type` is the type
of all of them. -/
partial def component (type : M Expr) (law : Bool) (bundle : String) (results : List Expr) (x : Expr) (m : Nat) : M Expr := do
  if law then
    if results.length == 1 then return x
    let .sigma _ _ a t ← type | throw "group"
    if m == 0 then return .split x (lift 1 a) (.var 1)
    component (return lower 1 0 t) law bundle results.tail (.split x t (.var 0)) (m-1)
  else
    let some a := results[m]? | throw "group"
    let f ← family (← get).env bundle
    let motive := f.indices.foldr (.lam .many .index)
      (.lam .many .index (.fam bundle (f.indices.map fun _ => .var 0)) a)
    let some row := f.rows.head? | throw "group"
    let bits := row.fields.map fun _ => false
    let b ← branchScope bundle row bits motive
    return .elim bundle [bits] motive [b.abstractBody (.var (results.length-1-m))] x
end
end Surface
