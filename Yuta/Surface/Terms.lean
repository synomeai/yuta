import Yuta.Surface.EntryState
import Yuta.Surface.Indices
import Yuta.Surface.Group
import Yuta.Surface.Reuse
import Yuta.Surface.Take
import Yuta.Surface.Telling
import Yuta.Surface.Written
import Yuta.Surface.Requirements

/-! Terms, proofs and case analysis. Laws are functions whose result is a
proposition, so `match` is also case analysis and a self call is also an
induction hypothesis. -/
namespace Surface
attribute [local csimp] UK2.Shared.comparison_eq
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
def unit : Expr := .fam "nothing" []

def makeUnit : M Unit := do
  let w ← get
  if (w.env.families.lookup "nothing").isNone then
    set {w with env := ← Reason.about (.untyped "nothing") (w.env.family "nothing" true ⟨[],[⟨[],[]⟩]⟩)}

/-- A value of the type, or the type, that is only made when it is asked for.
Whatever the type, a function that may be called many times may be copied. -/
def later (x : Expr) : Expr := .lam .many .index unit (lift 1 x)
def laterType (a : Expr) : Expr := .pi .many .index unit (lift 1 a)

/-- Only a type whose constructors are known here can be taken apart. -/
def public_ (s : Scope) (k : String) (ix : List Expr) (p : Pos) : M Unit := do
  let some inst := (← get).instOf k ix | failAt p "cannot match a value of this type"
  if inst.opaque_ || !s.mods.contains inst.owner then
    failAt p s!"the contents of {inst.ref.show false} are not public here"

/-- The indices of a type as one value, and its type: nested pairs up to `nothing`.
Every index may occur in the types of the later ones. The pair type is closed. -/
def indexTuple (types ix : List Expr) : Expr × Expr :=
  let all := types.foldr (.sigma .index .index) unit
  (all,go all ix)
where
  go : Expr → List Expr → Expr
    | a@(.sigma _ _ _ t),i::is => .pack a i (go (subst [i] t) is)
    | _,_ => nothing

/-- The type `k` at the indices in the tuple `t`. -/
def atTuple (k : String) (n : Nat) (t : Expr) : Expr :=
  let slots := (List.range n).map fun j => Expr.var (2*(n-1-j)+1)
  match n with
  | 0 => .fam k []
  | n+1 => .split t (.univ 0) ((List.range n).foldr (fun _ b => .split (.var 0) (.univ 0) b) (.fam k slots))

/-- Given `e : x == y` and a proof of the goal about `y`, prove the goal about
`x`. The goal about `z` is `at_ z n`, under `n` more binders.

The motive is about two values at any indices, but the goal makes sense only at
the indices `ix` of `x`: other values in it have types with `ix`. So the motive
also takes a proof that its indices, as one tuple, are `ix`, and says the goal
about the two values carried along it. With `refl` nothing is carried. -/
def transport (e eqTy : Expr) (at_ : Expr → Nat → Expr) (body : Expr) : M Expr := do
  let .fam k all := eqTy | throw (.said "rewrite needs an equation")
  let n := all.length-2
  let ix := all.take n
  let f ← family (← get).env k
  let some row := f.rows.head? | throw (.said "rewrite needs an equation")
  let bits := row.fields.map fun _ => false
  let vars := (List.range (n+2)).reverse.map Expr.var
  let over := fun g => f.indices.foldr (.lam .many .index) (.lam .many .index (.fam k vars) g)
  let same := fun (a : Expr) => Expr.lam .once lin a (.var 0)
  if n == 0 then
    let motive := over (.pi .once lin (at_ (.var 1) 3) (lift 1 (at_ (.var 2) 3)))
    let scope ← branchScope k row bits motive
    let .pi _ _ a _ ← normal (scope.goal k 0 row motive) | throw (.said "rewrite")
    return .app (.elim k [bits] motive [scope.abstractBody (same a)] e) body
  makeUnit
  let types := f.indices.take n
  let (tuple,here) := indexTuple types ix
  let (q,_) ← eqFamily tuple
  let some (.fam c _) := f.indices[n]? | throw (.said "rewrite needs an equation")
  -- `carry : a == b → c a → c b`, for tuples `a` and `b`.
  let carried := Expr.lam .many .index tuple (.lam .many .index tuple (.lam .many .index (.fam q [.var 1,.var 0])
    (.pi .once lin (atTuple c n (.var 2)) (atTuple c n (.var 2)))))
  let some point := (← family (← get).env q).rows.head? | throw (.said "rewrite needs an equation")
  let mask := point.fields.map fun _ => false
  let scope ← branchScope q point mask carried
  let .pi _ _ a _ ← normal (scope.goal q 0 point carried) | throw (.said "rewrite")
  let carry := Expr.elim q [mask] carried [scope.abstractBody (same a)] (.var 0)
  -- Under the motive are the indices, two sides, the equation, and that of the tuples.
  let there := (indexTuple types ((List.range n).map fun j => .var (n+2-j))).2
  let goal := Expr.pi .once lin (at_ (.app carry (.var 2)) (n+4)) (lift 1 (at_ (.app carry (.var 3)) (n+4)))
  let motive := over (.pi .many .index (.fam q [there,lift (n+3) here]) goal)
  let scope ← branchScope k row bits motive
  let .pi _ _ h g ← normal (scope.goal k 0 row motive) | throw (.said "rewrite")
  let .pi _ _ a _ := g | throw (.said "rewrite")
  let arm := scope.abstractBody (.lam .many .index h (same a))
  return .app (.app (.elim k [bits] motive [arm] e) (.intro q 0 [here])) body

/-- The same, where the goal is written with `x`. -/
def rewriteGoal (e eqTy goal body : Expr) : M Expr := do
  let .fam _ all := eqTy | throw (.said "rewrite needs an equation")
  let x := all[all.length-2]?.getD default
  transport e eqTy (fun z n => replace (lift n x) z 0 (lift n goal)) body

/-- `b == a` from `a == b`. -/
def flip (s : Scope) (e eqTy : Expr) : M (Expr × Expr) := do
  let .fam k all := eqTy | throw (.said "rewrite needs an equation")
  let n := all.length-2
  let (ix,x,y) := (all.take n,all[n]?.getD default,all[n+1]?.getD default)
  let f ← family (← get).env k
  let vars := (List.range (n+2)).reverse.map Expr.var
  let up := (List.range (n+3)).reverse.map Expr.var
  let motive := f.indices.foldr (.lam .many .index) (.lam .many .index (.fam k vars)
    (.fam k (up.take n ++ [.var 1,.var 2])))
  let some row := f.rows.head? | throw (.said "rewrite needs an equation")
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

def Rule.bindVars (r : Rule) (s : Scope) (xs : List Expr) : Scope :=
  let bound := (r.pats.zip xs).filterMap fun
    | (.var _ x,t) => some (x,t)
    | _ => none
  {s with vars := bound ++ r.vars ++ s.vars}

private def plain : Pat → Bool | .wild _ | .var .. => true | _ => false

/-- The motive for values of several types that refer to each other. Each type
has its own result, which may depend on the value. -/
def sortMotive (k : String) (bodies : List (List Expr × Expr)) : M Expr := do
  let f ← family (← get).env k
  match f.indices with
  | [.fam d []] => do
    let result := fun (ix : List Expr) => .lam .many .index (.fam k ix) ((bodies.lookup ix).getD (.fam k ix))
    let rows := (← family (← get).env d).rows
    let large := .lam .many .index (.fam d []) (.pi .many .index (.fam k [.var 0]) (.univ 0))
    let arms := rows.zipIdx.map fun (_,j) => result [.intro d j []]
    return .lam .many .index (.fam d []) (.lam .many .index (.fam k [.var 0])
      (.app (.elim d (rows.map fun _ => []) large arms (.var 1)) (.var 0)))
  | [] => return .lam .many .index (.fam k []) ((bodies.lookup []).getD (.fam k []))
  | _ => throw (.said "group")

/-- Replay the column tests as large eliminations. A mismatch returns the
subject's own type. Remaining constructor constraints become equations. -/
def motiveOf (k : String) (p : Indices) (sort x goal : Expr) : M Expr := do
  let f ← family (← get).env k
  let slots := (List.range f.indices.length).reverse.map Expr.var
  let inside := f.indices.foldr (.lam .many .index)
  if p.tests.isEmpty then return inside (← go slots.length slots slots [])
  let at_ := slots.map (lift 1)
  return inside (.lam .many .index (.fam k slots) (.app (← go (slots.length+1) at_ at_ p.tests) (.var 0)))
where
  go (depth : Nat) (idx parts : List Expr) : List IndexTest → M Expr
    | [] => do
      let goal ← if p.parts.any (fun e => !(e matches .var _ | .intro ..)) then normal goal else pure goal
      let d := depth+1
      let zs := parts.map (lift 1)
      let (vars,calls) := (p.parts.zip zs).partition (·.1 matches .var _)
      let g := (calls ++ vars).foldl (fun g (e,z) =>
        if e matches .intro .. then g else replace (lift d e) z 0 g)
        (replace (lift d x) (.var 0) 0 (lift d goal))
      let wide := p.asks.zipIdx.foldr (fun (⟨i,q,prev,_⟩,j) g =>
        let rhs := (prev.bind (zs[·]?)).getD (lift d (p.parts[i]?.getD default))
        .pi .once reuse (lift j (.fam q [zs[i]?.getD default,rhs])) g) (lift p.asks.length g)
      return .lam .many .index (.fam k idx) wide
    | ⟨c,d,i,_⟩::rest => do
      let some z := parts[c]? | throw (.said "missing index")
      let f ← family (← get).env d
      let up := fun n r t => replace (lift n z) r 0 (lift n t)
      let large := .lam .many .index (.fam d []) (.pi .many .index (.fam k (idx.map (up 1 (.var 0)))) sort)
      let bits := f.rows.map fun row => row.fields.map fun _ => false
      let arms ← (f.rows.zipIdx.zip bits).mapM fun ((row,j),mask) => do
        let b ← branchScope d row mask large
        let n := b.ctx.length
        let fields := b.originals.reverse
        let put := up n (.intro d j fields)
        let idx := idx.map put
        if i != j then return b.abstractBody (.lam .many .index (.fam k idx) (.fam k (idx.map (lift 1))))
        return b.abstractBody (← go (depth+n) idx (inPlace (parts.map put) c fields) rest)
      return .elim d bits large arms z

def equationStep : Expr → IndexStep
  | .fam k all => match all.reverse with
    | y::x::_ => if isEq k then indexStep x y else .wait
    | _ => .wait
  | _ => .wait

/-- Map both sides of an equation by inspecting their outer constructor.
The client supplies the type to prove and its proof at reflexivity. -/
def underEquation (e : Expr) (p d : String) (a : Expr) (arm : Nat → Branch → Expr)
    (conclusion : (Nat → Expr → Expr) → Nat → Expr) (refl : Expr → Nat → Expr) : M Expr := do
  let f ← family (← get).env d
  let n := f.indices.length
  let bits := f.rows.map fun r => r.fields.map fun _ => false
  let target := f.indices.foldr (.lam .many .index)
    (.lam .many .index (.fam d ((List.range n).reverse.map .var)) (lift (n+1) a))
  let arms ← (f.rows.zipIdx.zip bits).mapM fun ((row,j),mask) => do
    let b ← branchScope d row mask target
    return b.abstractBody (arm j b)
  let look := fun (m : Nat) (z : Expr) => Expr.elim d bits (lift m target) (arms.map (lift m)) z
  let eqs ← family (← get).env p
  let m := eqs.indices.length
  let motive := eqs.indices.foldr (.lam .many .index)
    (.lam .many .index (.fam p ((List.range m).reverse.map .var)) (conclusion look (m+1)))
  let some row := eqs.rows.head? | throw (.said "expected an equation")
  let mask := row.fields.map fun _ => false
  let b ← branchScope p row mask motive
  let m := b.ctx.length
  return .elim p [mask] motive [b.abstractBody (refl (look m (b.originals.headD default)) m)] e

/-- Transport the identity from the left constructor to the right. -/
def disjointCases (s : Scope) (goal e : Expr) (p d : String) (i : Nat) : M Expr := do
  let goal ← normal goal
  let t ← underEquation e p d (← typeOf s goal)
    (fun j b => lift b.ctx.length (if j == i then .pi .once lin goal (lift 1 goal) else goal))
    (fun look m => .pi .once lin (look m (.var 2)) (look (m+1) (.var 2)))
    (fun x _ => .lam .once lin x (.var 0))
  return .app t (.lam .once lin goal (.var 0))

/-- Recurse into the children that `to` wants, in the cases that can happen. -/
def routesTo (f : Family) (p : Indices) (to : List Expr → Bool) : M (List (List Bool)) :=
  (f.rows.zip p.rows).mapM fun (row,result) => row.fields.mapM fun
    | .child _ ix => do
      unless result.isSome && to ix do return false
      let parts ← ix.mapM normal
      return (p.tests.foldlM (fun r test => (IndexTest.step test r).join) parts).isSome
    | .stored .. => pure false

/-- Close the set of changed arguments under dependence, oldest first.
A stuck call can be abstracted as a whole, never by solving its inputs. -/
def dependents (s : Scope) (anchors : List Expr) (forced : Nat → Bool)
    (include_ : Nat → Bool := fun _ => true) : List Nat :=
  let calls := anchors.filter fun x => !(x matches .var _ | .intro ..)
  let vars := anchors.filterMap fun | .var i => some i | _ => none
  s.ctx.zipIdx.reverse.foldl (fun moved (b,i) =>
    if vars.contains i || !include_ i then moved else
    let changed := (vars ++ moved).any fun j => j > i && uses (j-i-1) b.ty
    let mentions := fun x =>
      let ty := lift (i+1) ((compute b.ty).toOption.getD b.ty)
      replace x (.univ 0) 0 ty != ty
    if forced i || changed || calls.any mentions
    then moved ++ [i] else moved) []

/-- Abstract a telescope before changing a variable in its types. -/
def widen (s : Scope) (is : List Nat) (goal : Expr) : Expr :=
  is.reverse.foldl (fun g i => match s.ctx[i]? with
    | some b => .pi .once b.mode (lift (i+1) b.ty) (abstractAt (.var i) g)
    | none => g) goal

/-- Whether every part that a recursion visits may be used many times. -/
def reusableParts (f : Family) (routes : List (List Bool)) : Bool :=
  (f.rows.zip routes).all fun (row,bits) => (row.fields.zip bits).all fun
    | (.child m _,true) => m == reuse
    | _ => true

/-- The motive that keeps, beside the results of a value, those of every part
that the recursion visits. What the parts have is computed by a match on the
value. While the value is a variable that match waits, so it is given `later`. -/
def courseMotive (k : String) (f : Family) (routes : List (List Bool)) (motive : Expr) : M Expr := do
  makeUnit
  let slots := (List.range f.indices.length).reverse.map Expr.var
  let inside := fun (t : Expr) => f.indices.foldr (.lam .many .index) (.lam .many .index (.fam k slots) t)
  let both := fun (a parts : Expr) => Expr.sigma reuse reuse (laterType a) (lift 1 (laterType parts))
  let large := inside (.univ 0)
  let arms ← (f.rows.zipIdx.zip routes).mapM fun ((row,_),bits) => do
    let b ← branchScope k row bits large
    let own := b.originals.reverse
    let visited := (row.fields.zip (bits.zip (own.zip b.slots))).zipIdx.filterMap fun
      | ((.child _ ix,true,x,parts),i) =>
        some (both (apps (lift b.ctx.length motive) (ix.map (subst (own.take i).reverse) ++ [x])) parts)
      | _ => none
    return b.abstractBody (visited.foldr (fun a t => .sigma reuse reuse a (lift 1 t)) unit)
  let all := both (apps (lift (slots.length+1) motive) (slots.map (lift 1) ++ [.var 0]))
    (.elim k routes large arms (.var 0))
  return inside all

/-- What one branch of such a recursion gives, from the result there. -/
def courseBody (goal body : Expr) (visited : List Expr) : M Expr := do
  let .sigma _ _ _ (.pi _ _ _ parts) := goal | throw (.said "recursion")
  let rec go : Expr → List Expr → M Expr
    | .sigma b c a t,x::xs => return .pack (.sigma b c a t) x (← go (lower 1 0 t) xs)
    | _,[] => return nothing
    | _,_ => throw (.said "recursion")
  let parts ← go (lower 2 0 parts) visited
  return .pack goal (later body) (later parts)

/-- The goal of one branch after entering its fields. -/
def branchGoal (b : Branch) (k : String) (j : Nat) (row : Row) (motive : Expr) : M Expr :=
  normal (b.goal k j row motive)


namespace WaitingCalls
open UK2.Shared
partial def go (soon : List Nat) (d : Nat) (t : Expr) (out : List Expr) : List Expr :=
    match t with
    | .pi _ _ a t | .lam _ _ a t | .sigma _ _ a t => go soon d a (go soon (d+1) t out)
    | .app f x => go soon d f (go soon d x out)
    | .pack a x y => go soon d a (go soon d x (go soon d y out))
    | .split x m b => go soon d x (go soon (d+1) m (go soon (d+2) b out))
    | .fam _ xs | .intro _ _ xs => xs.foldr (go soon d) out
    | .elim _ r m bs x =>
      let own := match x with
        | .var i => i ≥ d && !soon.contains (i-d) && r.any (·.any id) && !anyVar (· != i) t
        | _ => false
      if own then
        let call := lower d 0 t
        if out.contains call then out else call :: out
      else go soon d m (go soon d x (bs.foldr (go soon d) out))
    | _ => out

def children (d : Nat) : Expr → List (Nat × Expr)
  | .pi _ _ a t | .lam _ _ a t | .sigma _ _ a t => [(d,a),(d+1,t)]
  | .app f x => [(d,f),(d,x)]
  | .pack a x y => [(d,a),(d,x),(d,y)]
  | .split x m b => [(d,x),(d+1,m),(d+2,b)]
  | .fam _ xs | .intro _ _ xs => xs.map (d,·)
  | .elim _ _ m bs x => (m::x::bs).map (d,·)
  | _ => []

def own (soon : List Nat) (d : Nat) (t : Expr) : Bool :=
  match t with
  | .elim _ r _ _ (.var i) =>
    i ≥ d && !soon.contains (i-d) && r.any (·.any id) && !anyVar (· != i) t
  | _ => false

-- As in the right fold below, the last occurrence determines the order.
def merge (xs : List (List Expr)) : List Expr :=
  xs.foldr (fun more out => more.foldr (fun x kept => if kept.contains x then kept else x::kept) out) []

def all (soon : List Nat) : Nat → Request → List Expr
  | 0,(d,t) => go soon d t []
  | fuel+1,(d,t) => if own soon d t then [lower d 0 t]
    else merge ((children d t).map (all soon fuel))

abbrev Store (soon : List Nat) := UK2.Shared.Table (β := fun _ : Nat × Request => List Expr)
  (fun p => all soon p.1 p.2)

def visit (soon : List Nat) : (fuel : Nat) → (p : Request) → StateM (Store soon) (Result (all soon fuel p))
  | 0,(d,t) => pure ⟨go soon d t [],rfl⟩
  | fuel+1,(d,t) =>
    cache (f := fun p : Nat × Request => all soon p.1 p.2) t d (fuel+1,d,t)
      (fun x y => letI : DecidableEq Request := requestEq; inferInstance)
      (if own soon d t then pure [lower d 0 t]
       else merge <$> (children d t).mapM (fun q => Subtype.val <$> visit soon fuel q))
      (by
        change _ = all soon (fuel+1) (d,t)
        rw [all]
        split <;> simp only [valMap,valList,valPure,resultEq])

end WaitingCalls

/-- The calls in `t` that wait for a variable, apart from those that wait for
one of `soon`. Small ones are not worth a name. -/
def waitingCalls (soon : List Nat) (t : Expr) : List Expr :=
  if UK2.Shared.large t then (UK2.Shared.value (WaitingCalls.visit soon limit (0,t))).val
  else (WaitingCalls.go soon 0 t []).eraseDups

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
  s.resume goal fun goal => go false s goal 0 (waitingCalls soon goal)
where
  go (asked : Bool) (s : Scope) (goal : Expr) (n : Nat) : List Expr → M Expr
    | [] => k s goal n
    | call::rest => do
      unless waits asked call do return ← go asked s goal n rest
      let ty ← normal (← typeOf s call)
      if anyVar (fun _ => true) ty then return ← go asked s goal n rest
      -- The name may be used in the proof as often as what it is made of.
      let free := fun (i : Nat) => ((s.ctx[i]?).map (·.mode)) == some reuse
      let known : Bool := match call with
        | .elim _ _ _ _ (.var i) => free i
        | _ => (List.range s.ctx.length).all fun i => free i || !uses i call
      -- A resource that a `match` asks for is only spoken of.
      let mode := if known && (!asked || (← isInfo s.mods ty)) then reuse else .index
      let same ← eqType ty (.var 0) (lift 1 call)
      let .fam q all := same | throw (.said "expected an equation")
      let s' := (s.push ⟨mode,ty⟩ "").push ⟨reuse,same⟩ ""
      let w : Waiting := ⟨.var 1,lift 2 call,.var 0,ty,asked⟩
      let body ← go asked {s' with waiting := w :: s'.waiting} (replace w.call w.name 0 (lift 2 goal)) (n+2) (rest.map (lift 2))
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
with its fields as new columns in its place: patterns are decided in the order
in which they are read. `move` carries older terms into the branch. -/
def openRows (inst : Inst) (rows : List Rule) (c : Nat) (name : String) (n : Nat) (move : Expr → Expr) :
    M (List Rule) :=
  rows.filterMapM fun r => do
    let put := fun ps => some {r.map move with pats := inPlace r.pats c ps}
    match r.col c with
    | some (.ctor q d args) =>
      unless inst.ctors.any (·.1 == d) do
        failAt q s!"{d} is not a constructor of {inst.ref.show false}"
      unless d == name do return none
      unless args.length == n do failAt q s!"{d} has {n} fields, but the pattern has {args.length}"
      return put args
    | some (.tuple q ..) => failAt q s!"a pair pattern cannot match {inst.ref.show false}"
    | some q => return put (List.replicate n (.wild q.pos))
    | none => throw (.said "pattern")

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
  params : List Binder
  scope : Scope
  /-- Position of the parameter matched at this level. -/
  at_ : Nat
  open_ : List Nat
  out : Expr
  arms : List Rule
  pos : Pos
  /-- Whether other functions are defined at the same time. Then no parameter
  is in scope around the recursion. -/
  grouped : Bool := false
  /-- The most recently rebound parameters, in binder order. -/
  rebound : List Nat := []
  fixed : List (Nat × Expr) := []
  deriving Inhabited

def Task.slot (t : Task) (q : Nat) : Nat :=
  if t.rebound.isEmpty then t.scope.ctx.length-1-q else t.rebound.reverse.idxOf q
def Task.subject (t : Task) : Expr := .var (t.slot t.at_)

def Task.site (t : Task) (part result : Expr) (course : Option Course := none) (depth := 0) : RecSite :=
  ⟨t.name,t.at_,t.params,t.open_,part,result,course,t.fixed.map fun (q,v) => (q,lift depth v)⟩

/-- The parameters that the recursion waits for, given those that change between
calls. A value that may be used many times has a result that may be used many
times. A resource is not such a result, but a function that makes one is. So a
recursion that would return a resource as it is waits for its own subject, once
more, and does not look at it. -/
def waitsFor (at_ : Nat) (changing : List Nat) (law copied free : Bool) : List Nat :=
  if changing.isEmpty && !law && copied && !free then [at_] else changing

/-- Parameters that change between calls, by name, as seen in a deeper scope. -/
def Task.changing (t : Task) (s : Scope) : List (String × Expr) :=
  t.open_.map fun q => if q == t.at_ then ("",.var 1000000) else (t.names[q]?.getD "",
    if t.grouped then .var 1000000 else lift (s.ctx.length - t.scope.ctx.length) (.var (t.slot q)))

/-- Calls not covered by direct children may need another coordinate, or
parts below a child. This only chooses motives. The sites check each call. -/
def beyondDirect (tasks : List Task) (t : Task) (r : Rule) : Bool :=
  let direct := match r.pats with
    | [.ctor _ _ args] => args.filterMap fun (p : Pat) => match p with | .var _ x => some x | _ => none
    | _ => []
  let bound := t.names ++ r.pats.flatMap Pat.binds
  tasks.any fun u => (r.body.callsOf u.name bound).any fun (xs,bound) => match (xs[u.at_]? : Option Syn) with
    | some (.name _ x []) => !direct.contains x || bound.contains x
    | some x => !x.open_
    | none => false

/-- Is the next match on another parameter? A match inside a subexpression
would compute only that subexpression, not the recursive result. -/
def Task.next? (t : Task) (r : Rule) : Option (Nat × Pos × List (Pat × Syn)) := do
  let .cases p (.name _ y []) "" arms := r.body | none
  let q ← t.names.idxOf? y
  guard (t.open_.contains q && !r.pats.any (·.binds.contains y))
  return (q,p,arms)

/-- A deeper part requires opening a child. Matching a different parameter
or branching on a test with nullary constructors does not open one. Other
bindings are conservatively treated as potential decompositions. -/
def deepCalls (tasks : List Task) : Bool :=
  tasks.any fun t => t.arms.any fun r =>
    beyondDirect tasks t r && Id.run do
      if t.fixed.isEmpty && (t.next? r).isNone then return true
      let [.ctor _ _ args] := r.pats | return true
      unless args.all plain do return true
      let bodies := match t.next? r with
        | some (_,_,arms) => arms.map Prod.snd
        | none => [r.body]
      return bodies.any fun b => below b
where
  below (b : Syn) : Bool :=
    let binds := fun (e : Syn) => tasks.any fun u => (e.callsOf u.name []).any (!·.2.isEmpty)
    match b with
    | .cases _ x _ arms => binds x || arms.any fun (p,e) => !(p matches .ctor _ _ []) || binds e
    | _ => binds b

/-- What the recursion returns: the result, as a function of the parameters
that change between calls. -/
def Task.motive (t : Task) : Expr := Id.run do
  let s := t.scope
  let binder := fun q => s.ctx[t.slot q]?.getD ⟨lin,.univ 0⟩
  let mut chain : List (Nat × Bool) := []
  -- After a resource, the function that waits for the rest is used once.
  let mut once := !YutaUsage.unrestricted (binder t.at_).mode
  for q in t.open_ do
    chain := chain ++ [(q,once)]
    once := once || !YutaUsage.unrestricted (binder q).mode
  return chain.foldr (fun (q,once) g =>
    .pi (if once then .once else .many) (binder q).mode (lift (t.slot q+1) (binder q).ty)
      (if q == t.at_ then lift 1 g else abstractAt (.var (t.slot q)) g)) t.out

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
  | .call _ t@(.name ..) _,.fam .. => learn w ps t a acc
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

/-- `x` and the parts of it that the recursion visits, as far as `x` is known,
each with the visited part to take at every step on the way. -/
partial def visitedParts (routes : List (List Bool)) (x : Expr) : List (Expr × List Nat) :=
  (x,[]) :: match x with
  | .intro _ j xs =>
    let parts := (xs.zip (routes[j]?.getD [])).filterMap fun (x,r) => if r then some x else none
    parts.zipIdx.flatMap fun (x,i) => (visitedParts routes x).map fun (y,path) => (y,i :: path)
  | _ => []

/-- Follow the path from a result, whose type is `a`. -/
partial def alongPath (x a : Expr) (path : List Nat) : M Expr := do
  let .sigma _ _ own rest ← normal a | throw (.said "recursion")
  match path with
  | [] => return .app (.split x (lift 1 own) (.var 1)) nothing
  | i::path => do
    let .pi _ _ _ parts := lower 1 0 rest | throw (.said "recursion")
    let mut x := Expr.app (.split x rest (.var 0)) nothing
    let mut a := lower 1 0 parts
    for _ in List.range i do
      let .sigma _ _ _ t := a | throw (.said "recursion")
      x := .split x t (.var 0)
      a := lower 1 0 t
    let .sigma _ _ this _ := a | throw (.said "recursion")
    alongPath (.split x (lift 1 this) (.var 1)) this path

/-- Read one of the `n` results that a value has together. -/
partial def component (type : M Expr) (n : Nat) (x : Expr) (m : Nat) : M Expr := do
  if n ≤ 1 then return x
  let .sigma _ _ a t ← normal (← type) | throw (.said "group")
  if m == 0 then return .split x (lift 1 a) (.var 1)
  component (return lower 1 0 t) (n-1) (.split x t (.var 0)) (m-1)

/-- The smaller values that a call may be about, each with its result. -/
def RecSite.all (s : Scope) (r : RecSite) : M (List (Expr × M Expr)) := do
  let some c := r.course | return [(r.part,return r.result)]
  -- Types that refer to each other share a family.
  let own ← (visitedParts c.routes r.part).filterM fun (x,_) => do return !c.shared || (← typeOf s x) == c.sort
  return own.map fun (x,path) => (x,do
    let all ← alongPath r.result (← typeOf s r.result) path
    component (typeOf s all) c.count all c.pick)

/-- The names that a hole may use, as its author sees them. `readTogether` finishes the text. -/
def inScope (s : Scope) : M (List Known) := do
  let mut seen : List String := []
  let mut out : List Known := []
  for (x,t) in s.vars do
    if seen.contains x || x == "" then continue
    seen := x::seen
    let some a ← (some <$> typeOf s t) <|> pure none | continue
    let value ← if t matches .var _ then pure none else some <$> prettyPart s t
    out := {head := x, value, type := ← prettyPart s a} :: out
  for (r,x,result) in (← s.sites.flatMapM fun r => return (← r.all s).map (r,·)) do
    let some a ← (some <$> (typeOf s =<< result)) <|> pure none | continue
    let part ← prettyPart s x
    let args := ", ".intercalate ((List.range r.arity).map fun q => if q == r.at_ then part else "_")
    out := out ++ [{head := s!"{r.fn}({args})", type := ← prettyPart s a}]
  return out

/-- A goal and what is in scope, as text. Few holes are ever shown. -/
def shown (s : Scope) (goal : Expr) : M (Thunk String × Thunk (List Known)) := do
  let w ← get
  let text := fun {α : Type} (x : M α) (none : α) => ((x.run' w).toOption).getD none
  -- The goal and the names are read together.
  let both := Thunk.mk fun _ =>
    let known := text (inScope s) []
    let lines := readTogether (text (prettyPart s goal) "" :: known.flatMap fun k => [k.head,k.value.getD "",k.type])
    let line := fun (i : Nat) => lines.getD i ""
    (line 0,known.zipIdx.map fun (k,i) => {head := line (3*i+1), value := k.value.map fun _ => line (3*i+2), type := line (3*i+3)})
  return (both.map Prod.fst,both.map Prod.snd)

/-- A nullary assumption with a simple result can keep its text instead of
the world at the point where it was declared. -/
private def assumptionText (s : Scope) (goal : Expr) : M (Thunk String × Thunk (List Known)) := do
  let (asks,known) ← shown s goal
  if s.vars.isEmpty && s.sites.isEmpty && (goal matches .fam _ []) then
    return (Thunk.pure asks.get,Thunk.pure known.get)
  return (asks,known)

theorem assumptionText_eq : @assumptionText = @shown := by
  funext s goal w
  simp only [assumptionText,Bind.bind,StateT.bind,Pure.pure,Except.bind]
  cases shown s goal w with
  | error => rfl
  | ok p =>
    rcases p with ⟨⟨a,b⟩,w⟩
    have force {α : Type} (t : Thunk α) : Thunk.pure t.get = t := Thunk.ext rfl
    simp only [force,ite_self]; rfl

def Hole.type (h : Hole) (takes : List Nat) : Expr :=
  let seen := h.ctx.zipIdx.map fun (b,i) =>
    if b.mode == lin && !takes.contains i then {b with mode := .index} else b
  pis false seen.reverse h.goal

/-- Leave `Γ ⊢ ?x : goal`. The single-use values of `Γ` are only shown to it
here; `finish` decides which holes use them. -/
def leave (s : Scope) (p : Pos) (x : String) (goal : Expr) (kind : Missing)
    (reused : Thunk (List (Nat × Reused)) := .pure []) : M Expr := do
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
  let budget := s.ctx.zipIdx.filterMap fun (b,i) => if b.mode == lin then some (i,Share.open_) else none
  let (asks,known) ← shown s goal
  let h : Hole := {
    key := s!"{owner}.?{label}", law := s.inside, pos := p, kind, names := s.titles, ctx := s.ctx, goal
    asks, known, reused, mine := s.vars.map (·.1), budget := if s.live then budget else []
    calls := s.waiting.filterMap fun w => if w.unknown then some (w.name,w.call) else none}
  -- The hole has no body, so a fault is in what stands in front of `⊢` or behind it.
  let whose := fun _ : Unit => ((List.range h.ctx.length).reverse.find? fun i => match h.ctx[i]? with
      | some b => !(infer w.env limit false (h.ctx.drop (i+1)) (expand w.defs b.ty)).isOk
      | none => false).bind (h.names[·]?)
  let env ← Reason.about (fun why => .at_ p <| .untyped ((whose ()).getD "what is wanted") why) (w.env.constant h.key reuse (h.type []))
  modify fun w => {w with env, holes := w.holes ++ [h]}
  return apps (.global h.key) vars

/-- Stands in a body for a part that was refused. No source can say it. -/
def leftOut := "!"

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
    let some (generic : FnEntry) := w.fns.lookup base | throw (.said s!"unknown name {short base}")
    set {w with bySource := ⟨_,rfl⟩, fns := w.fns ++ [(key,{generic with tps := generic.decl.tparams.zip targs, state := .pending})]}
  return key

/-- Give one case of a law a name of its own in the kernel. A proof is then a
list of small ones, and the kernel counts uses in each of them once: counted
through nested cases, the work doubles at every level. -/
def ownEntry (s : Scope) (goal t : Expr) : M Expr := do
  let w ← get
  -- Only the entry of a proof is written out. The kernel knows the names.
  if !s.proving then return t
  let t ← full t
  if unsettled {w with holes := w.holes.map ({· with kind := .wanted})} t then return t
  -- What the types of these variables mention stands further out in `ctx`.
  let used := ((s.ctx.zipIdx.foldl (fun (out,all) (b,i) =>
    if all.testBit i then (i::out,all ||| free b.ty <<< (i+1)) else (out,all)) ([],free t ||| free goal)).1).reverse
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
  match w.env.attempt key reuse (bind .pi goal) (bind .lam t) with
  | .error _ => return t
  | .ok env =>
    set {w with env}
    return apps (.global key) (used.reverse.map .var)

/-- Single and mutual recursion share one eliminator. Only the choice of
routes, motive, recursive sites and the assembly of each result vary. -/
private def recursor (tasks : List Task) (k : String) (f : Family)
    (routes : List (List Bool)) (motive : Expr)
    (body : Bool → Row → Nat → List Bool → Branch → List Expr → M Expr) :
    M (List Expr → Expr → M Expr) := do
  let deep := reusableParts f routes && deepCalls tasks
  let all ← if deep then courseMotive k f routes motive else pure motive
  let arms ← (f.rows.zipIdx.zip routes).mapM fun ((row,j),bits) => do
    let b ← branchScope k row bits all
    let own := b.originals.reverse
    let visited := (b.slots.zip bits).filterMap fun (x,r) => if r then some x else none
    let e ← body deep row j bits b own
    if !deep then return b.abstractBody e
    return b.abstractBody (← courseBody (← branchGoal b k j row all) e visited)
  return fun ix subject => do
    let whole := Expr.elim k routes all arms subject
    if deep then alongPath whole (← normal (apps all (ix ++ [subject]))) [] else return whole

/-- A direct recursive result can be a private variable of the kernel
branch. Spell it as the corresponding partial call in the hint only.
The reader checks both this new term and its behaviour. -/
def Scope.hintTerm (s : Scope) (term : Expr) : Expr := Id.run do
  let mut t := s.spell term
  for r in s.sites do
    let .var i := r.result | continue
    unless uses i t && r.fn == short s.owner && r.course.isNone do continue
    let count := r.arity - r.open_.length
    unless r.open_ == List.range' count r.open_.length do continue
    let some args := (List.range count).mapM fun q =>
      if q == r.at_ then some r.part else r.fixed.lookup q | continue
    t := replace r.result (apps (.global s.owner) args) 0 t
  return t

/-- A wildcard may hide a constructor field that occurs in the kernel
only as part of the original scrutinee. Capture the whole visible value. -/
def Scope.lambdaHint (s : Scope) (p : Pos) (ps : List Param) (body : Syn)
    (term goal : Expr) : LambdaHint := Id.run do
  let mut slots := (List.range s.ctx.length).map fun i =>
    (s.vars.find? fun (x,v) => v == .var i && s.vars.lookup x == some v).map Prod.fst
  let mut t := s.hintTerm term
  let mut a := s.hintTerm goal
  let hidden := slots.zipIdx.filterMap fun (x,i) => if x.isNone then some i else none
  if hidden.any (fun i => uses i t || uses i a) then
    for (name,v) in s.vars do
      unless s.vars.lookup name == some v && hidden.any (uses · v) do continue
      let u := replace v (.var slots.length) 0 t
      let b := replace v (.var slots.length) 0 a
      if t != u || a != b then
        slots := slots ++ [some name]
        t := u
        a := b
  return ⟨s.owner,p,ps,body,slots,t,a⟩

/-- The first part of a pair. A name or a usage in front of it would say
nothing: the type of the pair has them. -/
private def part : Param → M (Option Syn)
  | .mk _ none "" a => return a
  | .mk p _ _ _ => failAt p "a part of a value has no name and no usage; write them in its type"

mutual
partial def check (s : Scope) (e : Syn) (want : Expr) : M Expr := do
  let before ← get
  let refused := fun (m : Refusal) => do
    set before
    if !s.live && !s.proving then throw m
    leave s e.pos "" want (.wrong m)
  match before.recovery with
  | .stop | .told _ => checked s e want
  | .go => try checked s e want catch m => refused m
  | .probe why => do
    let t ← try checked s e want catch m => refused m
    if unsettled (← get) t then return t
    match infer (← get).env limit false s.ctx (← full t) with
    | .error m => if m == why then refused m else return t
    | .ok _ => return t

partial def checked (s : Scope) (e : Syn) (want : Expr) : M Expr := do
  s.resume (← normal want) fun goal => do
  match e with
  | .hole p x =>
    if x != leftOut then return ← leave s p x goal .wanted
    let w ← get
    leave s p "" goal (.wrong w.refusal) (Reused.reasons check tryOnce w s p goal)
  | .cases p x e arms => do
    let (v,a) ← proofOf s x none
    let equation := match ← normal a with | .fam k _ => isEq k | _ => false
    let v ← if equation then pure v else if s.law then s.speakValue (← normal (← full v)) a else pure v
    let arms := arms.map fun (q,b) => (⟨[q],[],b,q.pos⟩ : Rule)
    -- With a name for a waiting call, what is known about it follows into the cases.
    -- The value of a proof is never looked at.
    if s.proving && !equation && waits true v then
      let v ← s.speakValue v (← normal a)
      return ← nameCalls.go (asked := true) (fun s goal n => do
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
      modify (·.rewrote p none)
      let plain := s.spell goal
      return ← s.spelled goal (do rewriteGoal h a plain (← check s body (replace x y 0 plain)))
    let next := replace x y 0 goal
    -- With nothing to rewrite, the goal stays, and so does the proof. A module that
    -- knows more computes further, and may have come this far already.
    if next == goal then
      if [goal,x].any (unsettled (← get)) then
        let (part,whole) ← prettyBoth s x goal
        return ← leave s p "" goal (.waiting s!"{part} does not occur in the goal {whole}")
      let shown ← pretty s goal
      modify (·.rewrote p (some shown))
      return ← check s body goal
    modify (·.rewrote p none)
    let rest ← check s body next
    rewriteGoal h a goal rest
  | .lam p ps body =>
    let t ← lambda s p ps body goal
    let hint := s.lambdaHint p ps body t goal
    modify fun w => {w with hints := hint :: w.hints}
    return t
  | .tuple p a b => do
    let .sigma c d x t := goal | failAt p s!"a pair cannot have type {← pretty s goal}"
    let some a ← part a | failAt p "expected a pair"
    let u ← check {s with live := s.live && c.consumes} a x
    let v ← check {s with live := s.live && d.consumes} b (subst [← full u] t)
    return .pack (.sigma c d x t) u v
  | .name p "refl" [] => do
    let .fam k all := goal | failAt p s!"refl proves an equation, but the goal is {← pretty s goal}"
    unless isEq k do failAt p s!"refl proves an equation, but the goal is {← pretty s goal}"
    let x := all[all.length-2]?.getD default
    let y := all[all.length-1]?.getD default
    unless x == y do
      let (l,r) ← prettyBoth s x y
      return ← undecided s p goal [] s!"the two sides differ:\n  {l}\n  {r}"
    return .intro k 0 all.dropLast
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
  let .fam q all ← eqType a x x | failAt p "missing equation"
  let s' := (s.push ⟨m,a⟩ "").push ⟨reuse,same⟩ e
  let body ← matrix s' (lift 1 (abstractAt x goal)) [.var 1] arms p
  return apps (.lam .once m a (.lam .once reuse same body)) [v,.intro q 0 all.dropLast]

/-- A proof, about the names that the goal uses for waiting calls. -/
partial def proofOf (s : Scope) (e : Syn) (want : Option Expr) : M (Expr × Expr) := do
  let (h,a) ← synth s e want
  s.speakProof h a

partial def inferred (s : Scope) (e : Syn) (goal : Expr) : M Expr := do
  let (t,a) ← proofOf s e (some goal)
  let a ← normal a
  unless a == goal do
    let (found,expected) ← prettyBoth s a goal
    return ← undecided s e.pos goal [a] s!"type mismatch:\n  found    {found}\n  expected {expected}"
  return t

partial def lambda (s : Scope) (p : Pos) (ps : List Param) (body : Syn) (goal : Expr) : M Expr := do
  match ps with
  | [] => check s body goal
  | a::ps =>
    let .pi k m x t ← normal goal | failAt p s!"a function cannot have type {← pretty s goal}"
    let name ← match a with
      | .mk q u n (some ty) => do
        let y ← elabType check synth s ty
        unless (← normal y) == (← normal x) do
          let (found,expected) ← prettyBoth s y x
          failAt q s!"parameter {n} has type {found}, but {expected} was expected"
        pure n
      | .mk _ _ n none => pure n
    if a.usage.isSome && a.usage != some m then failAt a.pos s!"parameter {a.name} is used differently from its type"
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
        return (t,← typeOf s t)
    if isUpper x then return ← construct s p e [] want
    if targs.isEmpty && s.sites.any (·.fn == x) then failAt p s!"{x} calls itself without all of its arguments"
    let targs ← if targs.isEmpty then guess s p x [] want else pure targs
    let f ← resolveFn s p (.name p x targs)
    return (.global f.key,f.ty)
  | .call p f xs => do
    let mut f := f
    if let .name q x targs := f then
      if (local_ s.vars x targs).isNone then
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
        if let some x ← part a then
          let (u,x) ← synth s x none
          let (v,y) ← synth s b none
          let ty := Expr.sigma (← defaultMode {s with law := false} x) (← defaultMode {s with law := false} y) x (lift 1 y)
          return (.pack ty u v,ty)
      failAt e.pos "the type of this expression is not known here; write 'let x: Type = ...'"
  | _ => failAt e.pos "a type cannot be used as a value here"

/-- Type parameters left out of a call, read off its arguments and result. -/
partial def guess (s : Scope) (p : Pos) (x : String) (xs : List Syn) (want : Option Expr) : M (List Syn) := do
  let w ← get
  let some d := w.firstDecl s.mods x | return []
  if d.tparams.isEmpty then return []
  let mut found : List (String × TRef) := []
  -- What the call still takes is a part of its type.
  let rest := d.params.drop xs.length
  if let (some a,some t) := (want,d.out) then
    found := learn w d.tparams (if rest.isEmpty then t else .arrow p false rest t) (← normal a) found
  found ← fit s d.tparams (d.params.zip xs |>.filterMap fun (b,x) => b.ty.map (·,x)) found
  match Requirements.gather (fun t => found.lookup t) d.tparams with
  | .ok args => return args.map Syn.known
  | .error missing =>
    failAt p s!"the type parameter {", ".intercalate missing} of {x} is not clear here; write {x}[...]"

/-- Read type parameters off values whose types are declared with them. -/
partial def fit (s : Scope) (ps : List String) (xs : List (Syn × Syn)) (found : List (String × TRef)) :
    M (List (String × TRef)) := do
  let mut found := found
  for (t,x) in xs do
    if ps.all fun t => (found.lookup t).isSome then break
    let a ← trial (match x with
      | .name _ c [] => if isUpper c then constructorType s c else (·.2) <$> synth s.still x none
      | _ => (·.2) <$> synth s.still x none)
    if let some a := a then found := learn (← get) ps t (← normal a) found
  return found

/-- An induction hypothesis already supplies the part and any fixed prefix.
Instantiate their declared types with the written arguments, even under
constructors and even when the conclusion forgets the indices. Only read
parameters on which those types depend, in the original telescope order. -/
partial def checkIndices (s : Scope) (r : RecSite) (part : Expr) (xs : List Syn) : M Unit := do
  let given := (r.at_,part) :: r.fixed
  let mut needed := given.map Prod.fst
  for (b,i) in r.params.zipIdx.reverse do
    if needed.contains i then
      for j in List.range i do
        if uses (i-1-j) b.ty then needed := j :: needed
  let mut args := []
  for ((b,y),i) in (r.params.zip xs).zipIdx do
    if !needed.contains i then
      -- No type we instantiate can mention this slot.
      args := default :: args
    else if let some v := given.lookup i then
      if b.ty matches .fam _ (_::_) then
        unless (← normal (← full (subst args b.ty))) == (← typeOf s v) do
          failAt y.pos "an argument of another type: index does not match the smaller part"
      args := v :: args
    else
      args := (← full (← check s.still y (subst args b.ty))) :: args

partial def selfCall (s : Scope) (p : Pos) (x : String) (xs : List Syn) : M (Expr × Expr) := do
  let sites := s.sites.filter (·.fn == x)
  let some first := sites.head? | failAt p s!"unknown function {x}"
  unless xs.length == first.arity do failAt p s!"{x} takes {first.arity} arguments, but {xs.length} were given"
  let smaller : M (Option (RecSite × Expr)) := do
    for r in sites do
      let some arg := xs[r.at_]? | continue
      -- A smaller later argument is useful only at this exact prefix.
      unless ← r.fixed.allM (fun (q,v) => do
        let some y := xs[q]? | return false
        if y.open_ then return false
        return (← trial (do check s.still y (← typeOf s v))) == some v) do continue
      let t ← match arg,r.course with
        | .name _ v [],_ => pure (s.vars.lookup v)
        | _,some c => if arg.open_ then pure none else
          trial (normal =<< full =<< check s.still arg c.sort)
        | _,none => pure none
      if let some (part,result) := (← r.all s).find? (some ·.1 == t) then
        -- Reread checks function arguments with the branch equations.
        -- For a law it may only read the statement.
        if s.law then checkIndices s r part xs
        return some (r,← result)
    return none
  let some (site,result) ← smaller
    | failAt p (.notSmaller x first.course.isNone)
  let rest := site.open_.filterMap (xs[·]?)
  applyArgs s p x result (← typeOf s result) rest

/-- The types that declare a constructor `c`. -/
partial def ownersOf (s : Scope) (c : String) : M (List (String × DataDecl)) := do
  let w ← get
  return s.mods.flatMap fun m => w.types.filterMap fun (k,d,_) =>
    if k.startsWith (m ++ ".") && (d.ctors.getD []).any (·.name == bare m c) then some (k,d) else none

/-- The type of a constructor as a function of its fields, if the name is enough. -/
partial def constructorType (s : Scope) (c : String) : M Expr := do
  if isNumeral c then throw (.said s!"the type of {c} is not clear here")
  let [(k,d)] ← ownersOf s c | throw (.said s!"the type of {c} is not clear here")
  unless d.tparams.isEmpty do throw (.said s!"the type of {c} is not clear here")
  let inst ← instance_ check synth (.mk k [])
  let some (_,tag) := inst.ctors.find? (·.1 == bare inst.owner c) | throw (.said s!"unknown constructor {c}")
  let some row := (← family (← get).env inst.family).rows[tag]? | throw (.said "missing constructor")
  normal (pis false (row.fields.map (·.binding inst.family)) (.fam inst.family row.result))

/-- A number of the type `inst`, by its constructors. -/
partial def number (p : Pos) (inst : Inst) (n : Nat) : M Syn := do
  let w ← get
  let what := inst.ref.show false
  let some (_,size) := w.numbers inst
    | failAt p s!"{what} has no numbers: its constructors must say where they start, as in 'data N \{ 0; S(N) = 1; }', without a gap"
  if let some s := size then
    if n ≥ s then failAt p s!"{n} does not fit in {what}, which ends at {s-1}"
  let whole := n
  let rec go (deep : Nat) (i : Inst) (n : Nat) : M Syn := do
    let some (cs,_) := w.numbers i | failAt p s!"{what} has no numbers"
    let some c := cs.reverse.find? (·.least ≤ n) | failAt p s!"{what} has no numbers"
    match deep with
    | 0 => failAt p s!"{whole} is too many steps of {c.name}; use a type with digits"
    | deep+1 =>
      if c.fields.isEmpty then return .name p c.name []
      return .call p (.name p c.name []) (← (c.fields.zip (c.split n)).mapM fun ((f,_),x) => go deep f x)
  go 1001 inst n

/-- Read a short form in full from now on. -/
partial def shorten (p : Pos) (x : Short) : M Unit := do
  match (← get).shorts.get? p,x with
  | none,_ => modify fun w => {w with shorts := w.shorts.insert p x}
  | some (.function n),.function m => unless n == m do failAt p "this name was already read with another number of fields"
  | some (.number t),.number u => unless patternOf t == patternOf u do failAt p "this number was already read at another type"
  | _,_ => failAt p "this was already read as something else"

partial def construct (s : Scope) (p : Pos) (f : Syn) (xs : List Syn) (want : Option Expr) :
    M (Expr × Expr) := do
  let .name _ c targs := f | failAt p "expected a constructor"
  let given ← targs.mapM fun a => do
    let some t ← typeRef s a | failAt a.pos "a type argument must be a type without values in it"
    return t
  let w ← get
  let expected ← match want with | some a => some <$> normal a | none => pure none
  -- Fields that are not given yet are the parameters of a function.
  let (expected,more) := match expected with | some a => let (a,n) := after a; (some a,n) | none => (none,0)
  let inst ← match expected with
    | some (.fam k ix) =>
      match w.instOf k ix with
      | some i => pure i
      | none => failAt p s!"{c} cannot build {← pretty s (.fam k ix)}"
    | some a => failAt p s!"{c} cannot build a value of type {← pretty s a}"
    | none => do
      -- Without an expected type, only a constructor of one plain type is clear.
      if isNumeral c then failAt p s!"the type of the number {c} is not clear here; write 'let x: Type = ...'"
      match ← ownersOf s c with
      | (k,d)::rest =>
        if !given.isEmpty && rest.isEmpty then instance_ check synth (.mk k given) else
        let fields := ((d.ctors.getD []).find? (·.name == lastName c)).elim [] (·.fields)
        let found ← if rest.isEmpty then
            fit s d.tparams (fields.zip xs |>.filterMap fun (b,x) => b.ty.map (·,x)) [] else pure []
        let some args := if rest.isEmpty then (Requirements.gather (fun t => found.lookup t) d.tparams).toOption else none
          | failAt p s!"the type of {c} is not clear here; write 'let x: Type = ...'"
        instance_ check synth (.mk k args)
      | [] => failAt p s!"unknown constructor {c}"
  if inst.opaque_ || !s.mods.contains inst.owner then
    failAt p s!"the contents of {inst.ref.show false} are not public here"
  unless given.isEmpty || given == inst.ref.args do
    failAt p s!"{c} with these type arguments does not build {inst.ref.show false}"
  let (long,c) := (c,ownCtor inst c)
  let rows := (← family (← get).env inst.family).rows
  let known := inst.ctors.find? (·.1 == c)
  -- Only digits written on their own can stand for a number. Look up the
  -- constructor by its local name, but read a number from the original word.
  let bare := match known with | some (_,j) => (rows[j]?).all (·.fields.isEmpty) | none => false
  if isNumeral long && xs.isEmpty && more == 0 && !bare then
    let t ← number p inst (long.toNat?.getD 0)
    shorten p (.number t)
    let a := want.getD (.fam inst.family inst.sort)
    return (← check s t a,← normal a)
  let some (_,tag) := known | failAt p s!"{c} is not a constructor of {inst.ref.show false}"
  let some row := rows[tag]? | failAt p "missing constructor"
  if let some a := want then
    if more > 0 && row.fields.length == xs.length+more then
      shorten p (.function more)
      return (← check s (restOf p (.name f.pos c targs) xs more) a,← normal a)
  unless row.fields.length == xs.length do
    failAt p s!"{c} takes {row.fields.length} fields, but {xs.length} were given"
  if c != long then shorten f.pos (.function 0)
  if more > 0 then failAt p s!"{c} cannot build a value of type {← pretty s (want.getD default)}"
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
where
  after : Expr → Expr × Nat
    | .pi _ _ _ t => let (a,n) := after t; (a,n+1)
    | a => (a,0)

/-- `Module.c` as `c`, when that is a constructor of `inst`. -/
partial def ownCtor (inst : Inst) (c : String) : String :=
  let x := bare inst.owner c
  if inst.ctors.any (·.1 == x) then x else c

/-- A constructor in column `c` by its own name, and a number by its constructors. -/
partial def spell (inst : Inst) (c : Nat) (r : Rule) : M Rule := do
  if let some (.ctor p x xs) := r.col c then if x.contains '.' then
    let y := ownCtor inst x
    if y != x then shorten p (.function 0)
    return {r with pats := r.pats.set c (.ctor p y xs)}
  let some (.ctor p x []) := r.col c | return r
  if !isNumeral x || inst.opaque_ then return r
  if let some (_,j) := inst.ctors.find? (·.1 == x) then
    if ((← family (← get).env inst.family).rows[j]?).all (·.fields.isEmpty) then return r
  let t ← number p inst (x.toNat?.getD 0)
  shorten p (.number t)
  let some q := patternOf t | return r
  return {r with pats := r.pats.set c q}

/-- Unify: refine variables by the equations left by the motive. An equation
that cannot be solved yet waits, and is read again after every solution. The
second list has what still waits at the end. A clash consumes even linear fields. -/
partial def constraints (s : Scope) (n : Nat) (goal : Expr) (todo : List (Expr × Expr))
    (solved : List (Nat × Expr × Expr × Expr) := []) (later : List (Expr × Expr) := []) :
    M (Except Expr (List (Nat × Expr × Expr × Expr) × List (Expr × Expr))) := do
  let (h,a)::rest := todo | return .ok (solved,later)
  let wait := constraints s n goal rest solved (later ++ [(h,a)])
  -- The value may be younger than the variable, but not made from what depends on it.
  let apart := fun (i : Nat) (t : Expr) =>
    !uses i t && !(dependents s [.var i] fun _ => false).any (uses · t)
  -- What runs may only be replaced by a value that can be made from what runs.
  let runs := fun (j : Nat) => (s.ctx[j]?).any (·.mode == reuse)
  let solves := fun (i : Nat) (t : Expr) => apart i t && (s.ctx[i]?).any fun b =>
    s.law || b.mode == .index || (b.mode == reuse && (List.range s.ctx.length).all fun j => !uses j t || runs j)
  let .fam q args := a | throw (.said "expected an equation")
  let (h,a) ← match args.reverse with
    | .var i::x::_ =>
      let back := match x with | .var j => !solves j (.var i) || (i < j && solves i x) | _ => true
      if back && solves i x then flip s h a else pure (h,a)
    | _ => pure (h,a)
  match equationStep a with
  | .fields d i ps => constraints s n goal ((← equalFields s h a d i ps) ++ rest) solved later
  | .clash d i =>
    let held := (List.range n).reverse.filter fun j => (s.ctx[j]?).any (!YutaUsage.unrestricted ·.mode)
    return .error (apps (← disjointCases s (widen s held goal) h q d i) (held.map .var))
  | .bind i t =>
    unless solves i t do return ← wait
    let rest ← (later ++ rest).mapM fun (u,b) => do
      unless uses i b do return (u,b)
      let (rev,ty) ← flip s h a
      let v ← transport rev ty (fun z d => replace (.var (i+d)) z 0 (lift d b)) u
      return (v,← normal (replace (.var i) t 0 b))
    constraints s n goal rest (solved ++ [(i,t,h,a)])
  | .wait => wait

/-- The equations of the fields, from `h : C us == C vs`. A field is taken out of a
value by a `match` that gives the left one for every other constructor. Its type
may need earlier fields, as far as the indices of the value tell them. The fields
about which they do not are left out. -/
partial def equalFields (s : Scope) (h eqTy : Expr) (d : String) (i : Nat)
    (ps : List (Expr × Expr)) : M (List (Expr × Expr)) := do
  let .fam _ all := eqTy | throw (.said "expected an equation")
  let some x := all[all.length-2]? | throw (.said "expected an equation")
  let a ← normal (← typeOf s x)
  let .fam _ ix := a | throw (.said "expected an equation")
  let some inst := (← get).instOf d ix | return []
  let some (name,_) := inst.ctors.find? (·.2 == i) | return []
  let p : Pos := default
  let inner := {s with law := true, live := false, mods := inst.owner :: s.mods}.push ⟨.index,a⟩ ""
  ps.zipIdx.filterMapM fun ((u,v),n) => do
    let t ← normal (← typeOf s u)
    unless t == (← normal (← typeOf s v)) do return none
    let pats := (List.range ps.length).map fun j => if j == n then Pat.var p "x" else .wild p
    let rows : List Rule := [⟨[.ctor p name pats],[],.name p "x" [],p⟩,⟨[.wild p],[("x",lift 1 u)],.name p "x" [],p⟩]
    let some look ← trial (matrix inner (lift 1 t) [.var 0] rows p) | return none
    let look := Expr.lam .many .index a look
    let (q,ix) ← eqFamily t
    let proof ← transport h eqTy (fun z m => .fam q (ix.map (lift m) ++ [.app (lift m look) z,lift m v])) (.intro q 0 (ix ++ [v]))
    return some (proof,.fam q (ix ++ [u,v]))

/-- Case analysis on several values at once. The first row decides which value
to open next. -/
partial def matrix (s : Scope) (goal : Expr) (xs : List Expr) (rows : List Rule) (p : Pos)
    (taken : List Nat := []) : M Expr := do
  -- An empty matrix must rule out every constructor of the subject.
  if let some r := rows.head? then
    if r.pats.all plain then return ← check (r.bindVars s xs) r.body goal
  let c := (rows.head?.bind fun r => r.pats.findIdx? (!plain ·)).getD 0
  let some v := xs[c]? | failAt p "this match has no cases"
  let a ← typeOf s v
  if rows.isEmpty && !(a matches .fam ..) then failAt p "this match has no cases"
  let rows ← match a with
    | .fam k ix => match (← get).instOf k ix with
      | some inst => rows.mapM (spell inst c)
      | none => pure rows
    | _ => pure rows
  -- A name given to the whole value keeps meaning that value once it is open.
  let rows := rows.map fun r => match r.col c with
    | some (.var _ x) => {r with vars := (x,v)::r.vars}
    | _ => r
  -- A pair written in the match itself is opened without a step.
  if let .pack _ x y := v then
    let rows ← rows.mapM fun r => do
      return {r with pats := inPlace r.pats c (← sidesOf r c p)}
    return ← matrix s goal (inPlace xs c [x,y]) rows p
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
      return {(r.map (move ∘ lift 2)) with pats := inPlace r.pats c (← sidesOf r c p)}
    let xs := inPlace (xs.map (move ∘ lift 2)) c [.var 1,.var 0]
    return .split v motive (← matrix (s2.mapTerms move) (← normal (exposePair (.sigma b m x t) motive)) xs rows p)
  | .fam k ix => do
    if isEq k then return ← equationCase s goal xs rows p c v a
    let some inst := (← get).instOf k ix | failAt p s!"cannot match a value of type {← pretty s a}"
    if inst.opaque_ || !s.mods.contains inst.owner then
      failAt p s!"the contents of {inst.ref.show false} are not public here"
    let before ← get
    -- Hypotheses about the value move into the goal, so they are refined too.
    let f ← family (← get).env k
    let shapes ← indicesOf f ix (scope := some s)
    -- Old copies of reopened resources remain in the kernel context.
    -- Only move a linear value that the branch can still refer to.
    let visible := goal :: xs ++ s.vars.map Prod.snd ++ rows.flatMap (·.vars.map Prod.snd) ++
      s.sites.flatMap (fun r => [r.part,r.result])
    let moved := dependents s (v::shapes.parts) taken.contains fun i =>
      (s.ctx[i]?).any (YutaUsage.unrestricted ·.mode) || visible.any (uses i)
    -- Equations for the names of calls come first: the rest is said with them.
    let naming := fun i => s.waiting.any (·.proof == .var i)
    let first := (moved.filter naming).length
    let moved := moved.filter naming ++ moved.filter (!naming ·)
    let wide := widen s moved goal
    let bits := f.rows.map fun row => row.fields.map fun _ => false
    -- Extra equation arguments change computation on an open subject.
    -- First use only the equations that exclude a constructor outright.
    let build := fun (shapes : Indices) (refining : Bool) => do
      let motive ← motiveOf k shapes (← typeOf s wide) v wide
      let arms ← (f.rows.zipIdx.zip bits).mapM fun ((row,j),mask) => do
        let b ← branchScope k row mask motive
        let g ← branchGoal b k j row motive
        let title := (inst.ctors.find? (·.2 == j)).map Prod.fst
        let s' := s.enter b.ctx (branchNames s.ctx.length rows c (title.getD "") mask)
        if shapes.rows[j]?.join.isNone then return (false,b.abstractBody (.intro k j b.originals.reverse))
        let (s',g,eqs) ← shapes.asks.foldlM (fun (s,g,eqs) _ => do
          let .pi _ m a g ← normal g | failAt p "match"
          return (s.push ⟨m,a⟩ "",g,(⟨m,a⟩ : Binder)::eqs)) (s',g,([] : List Binder))
        let close := fun t => b.abstractBody (eqs.foldl (fun t e => .lam .once e.mode e.ty t) t)
        let n := b.ctx.length+eqs.length
        let own := b.originals.map (lift eqs.length)
        let whole := Expr.intro k j own.reverse
        let todo ← (List.range eqs.length).mapM fun i => do return (Expr.var i,← typeOf s' (.var i))
        let todo := if refining then todo else todo.filter fun (_,a) => equationStep a matches .clash ..
        let result ← constraints s' n g todo
        if let .error t := result then return (false,close t)
        let facts := (result.toOption.getD ([],[])).1
        let specialize := fun e => facts.foldl (fun e (i,t,_) => replace (.var i) t 0 e) e
        let move := fun e =>
          let e := if v matches .var _ then replace (lift n v) whole 0 e else e
          specialize (shapes.refine s j n own e)
        let some name := title | failAt p "match"
        if rows.isEmpty then failAt p "this match has no cases"
        let rows ← openRows inst rows c name own.length (move ∘ lift n)
        if rows.isEmpty then failAt p s!"no case for {name}"
        let xs := inPlace (xs.map (move ∘ lift n)) c (own.reverse.map specialize)
        -- Transport the function of the remaining fields, not each field
        -- separately: later fields and the goal may depend on earlier ones.
        let fields := if facts.isEmpty then [] else
          dependents s' (facts.map (.var ·.1)) (fun _ => false) (· >= eqs.length)
        let all := widen s' fields g
        let back := fields ++ (moved.take first).map (· + n)
        let body ← reopen (s'.mapTerms move) back (specialize all) fun s g ren => do
          let xs := xs.map ren
          let soon := xs.filterMap fun | .var i => some i | _ => none
          nameCalls s soon g fun s g d =>
            reopen s ((moved.drop first).map (· + n + back.length + d)) g fun s g again => do
              ownEntry s g (← matrix s g (xs.map (again ∘ lift d)) (rows.map (·.map (again ∘ lift d ∘ ren))) p)
        let (_,undo) := facts.foldl (fun (g,undo) (i,t,h,a) =>
          (replace (.var i) t 0 g,(h,a,g)::undo)) (all,[])
        let body ← undo.foldlM (fun b (h,a,g) => rewriteGoal h a g b) body
        return (true,close (apps body (fields.map .var)))
      -- Only reachable branches determine which outer resources to move.
      let made := (arms.filter Prod.fst).map Prod.snd
      let used := (List.range s.ctx.length).filter fun i => !s.law && taken.isEmpty && made.any (uses i) &&
        (s.ctx[i]?).any (!YutaUsage.unrestricted ·.mode)
      if made.length < arms.length && !used.isEmpty then
        set before
        return ← matrix s goal xs rows p used
      let proofs := shapes.asks.map fun a => Expr.intro a.equation 0 [shapes.parts[a.column]?.getD default]
      return apps (.elim k bits motive (arms.map Prod.snd) v) (proofs ++ moved.map .var)
    unless shapes.asks.isEmpty do
      if let some body ← trial (build {shapes with asks := shapes.asks.filter (·.clash)} false) then return body
    build shapes true
  | _ => failAt p s!"cannot match a value of type {← pretty s a}"

/-- The one case of an equation, or none. Both sides are unified as the indices
of a constructor are. An equation that this cannot solve is used as `rewrite`
does: a call is replaced by the other side, a value that holds the other side by
that side, and else the left side by the right one. -/
partial def equationCase (s : Scope) (goal : Expr) (xs : List Expr) (rows : List Rule) (p : Pos)
    (c : Nat) (v a : Expr) : M Expr := do
  let a ← normal a
  match ← constraints s 0 goal [(v,a)] with
  | .error t => return t
  | .ok (solved,later) =>
    if rows.isEmpty then failAt p s!"no case for refl: {← pretty s a} may hold"
    let call := fun (t : Expr) => !(t matches .var _ | .intro .. | .pack .. | .lam ..)
    let holds := fun (x y : Expr) => replace y (.univ 0) 0 x != x
    let others ← later.filterMapM fun (h,a) => do
      let .fam _ all := a | return none
      let (x,y) := (all[all.length-2]?.getD default,all[all.length-1]?.getD default)
      if x == y then return none
      unless holds y x || (call y && !call x && !holds x y) do return some (x,y,h,a)
      let (h,a) ← flip s h a
      return some (y,x,h,a)
    let known := solved.map fun (i,t,h,a) => (Expr.var i,t,h,a)
    let facts := known ++ others
    let rows ← rows.mapM fun r => do
      if let some (.ctor q x args) := r.col c then
        unless x == "refl" && args.isEmpty do failAt q s!"{x} is not a case of an equation; its only case is refl"
      return {r with pats := inPlace r.pats c []}
    let say := fun facts e => facts.foldl (fun e (x,t,_) => replace x t 0 e) e
    let specialize := say known
    -- The name of a waiting call hides the variable it waits for.
    let hidden := s.waiting.any fun w => say facts w.call != w.call && replace w.name (.univ 0) 0 goal != goal
    let written := fun (proof : Expr → M Expr) => if hidden then s.spelled goal (proof (s.spell goal)) else proof goal
    written fun goal => do
    -- What the equation says is used up here, so it stays unless a type is about it.
    let about := match v with
      | .var j => uses j goal || s.ctx.zipIdx.any fun (b,i) => i < j && uses (j-i-1) b.ty
      | _ => false
    let fields := dependents s (facts.map (·.1)) (fun _ => false) fun i => about || v != .var i
    let all ← normal <| widen s fields goal
    let body ← reopen (s.mapTerms specialize) fields (say facts all) fun s g ren => do
      let g ← normal g
      matrix s g ((inPlace xs c []).map (ren ∘ specialize)) (rows.map (·.map (ren ∘ specialize))) p
    let (_,undo) := facts.foldl (fun (g,undo) (x,t,h,a) =>
      (replace x t 0 g,(h,a,g)::undo)) (all,[])
    let body ← undo.foldlM (fun b (h,a,g) => rewriteGoal h a g b) body
    return apps body (fields.map .var)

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
      let .pi c m a t ← normal goal | throw (.said "lost hypothesis")
      let step := fun e => replace (.var (i+1)) (.var 0) 0 (lift 1 e)
      let name := s.names[i]?.getD ""
      let s' := (s.enter [⟨m,a⟩] [name]).mapTerms (replace (.var (i+1)) (.var 0) 0)
      return .lam c m a (← go s' (rest.map (·+1)) t (step ∘ ren) k)

partial def resolveFn (s : Scope) (p : Pos) (e : Syn) : M FnInfo := do
  let .name _ x targs := e | failAt p "expected a function"
  let w ← get
  let some key := s.mods.findSome? fun m =>
      let k := m ++ "." ++ bare m x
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
  let some generic := w.sourceDecl base | failAt p s!"unknown name {base}"
  unless generic.tparams.length == targs.length do
    failAt p s!"{short base} takes {generic.tparams.length} type parameters; write {short base}[...]"
  let key ← instanceKey base targs
  let some entry := (← get).fns.lookup key | failAt p "unknown name"
  match entry.state with
  | .done f => return f
  | .busy => failAt p (.needsItself (short base))
  | .pending =>
    -- A function may call itself at other types, but these must have an end.
    let again := !targs.isEmpty && (← get).fns.any fun (_,e) =>
      e.state matches .busy && e.decl.pos == entry.decl.pos && e.decl.name == entry.decl.name
    if again && (← endlessCalls base) then failAt p s!"{short base} calls itself at larger and larger types"
    if let some f ← takeFn ⟨check,synth,demand⟩ key base entry then return f
    define key base entry

partial def setState (key : String) (st : State) : M Unit :=
  modify fun w => EntryState.change w key st

/-- Parameters, result and usage of a function. A filler may leave out what
the hole already says, and may not contradict it. -/
partial def signature (key base : String) (entry : FnEntry) : M (List String × List Binder × Expr) := do
  let d := entry.decl
  let w ← get
  let owner := (base.splitOn ".").head!
  let hole := w.fillers.findSome? fun (h,by_) =>
    if by_ == owner then (w.fns.lookup (h ++ "." ++ d.name)).filter (·.decl.body.isNone) |>.map
      ((h ++ "." ++ d.name),·) else none
  let names := d.params.map (·.name)
  match hole with
  | none =>
    let s : Scope := {mods := entry.scope, tps := entry.tps, law := d.law, live := false, hintOwner := key}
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
    let mut s : Scope := {mods := entry.scope, tps := entry.tps, law := d.law, live := false, hintOwner := key}
    for (a,b) in d.params.zip bs do
      if a.usage.isSome && a.usage != some b.mode then
        failAt a.pos s!"{a.name} is used differently from the Spec"
      if let .mk q _ n (some t) := a then
        let x ← normal (← elabType check synth s t)
        unless x == (← normal b.ty) do
            let (here,there) ← prettyBoth s x b.ty
            failAt q s!"{if n == "" then "this parameter" else n} has type {here}, but the Spec says {there}"
      s := s.push b a.name
    if let some t := d.out then
      let x ← normal (← elabType check synth s t)
      unless x == out do
        let (here,there) ← prettyBoth s x out
        failAt t.pos s!"{d.name} returns {here}, but the Spec says {there}"
    let _ := key
    return (names,bs,out)

/-- Recheck a changed parameter under a fresh kernel name. Only a diagnostic
trial sees this definition. A Spec or the body itself may forbid the change. -/
partial def tryOnce (key : String) (i : Nat) : M Unit := do
  let some e := (← get).fns.lookup key | throw (.said "unknown function")
  let d := e.decl
  let some (.mk p _ x a) := d.params[i]? | throw (.said "no parameter")
  unless d.body.isSome && !d.law && d.tparams.isEmpty do throw (.said "fixed signature")
  let params := d.params.set i (.mk p (some lin) x a)
  let f ← defined (key ++ "!") key {e with decl := {d with params}}
  setState key (.done f)

partial def define (key base : String) (entry : FnEntry) : M FnInfo := do
  let before ← get
  if before.recovery matches .stop then return ← defined key base entry
  let body? := entry.decl.body
  let again := fun (r : Recovery) (b : Option Syn) (refusal : Refusal) => do
    let e : FnEntry := {entry with decl := {entry.decl with body := b}}
    set {EntryState.retry before key e.decl with refusal}
    let f ← recovering r (defined key base e)
    modify ({· with refusal := before.refusal})
    return f
  try again .go body? before.refusal catch m => do
  -- No type was wrong where it was read, so the kernel refused the whole term.
  let some body := body? | throw m
  try (match m.core with | .kernel _ (.said why) => again (.probe why) body? before.refusal | _ => throw m) catch _ => do
  -- The reason is of the whole term. Here it gets its place.
  let refusal := match m with | .at_ p r => if p == entry.decl.pos then r else m | _ => m
  let fits := fun (b : Syn) => do
    return (← trial (again .stop (some b) refusal)).isSome
  let hole := fun (e : Syn) => Syn.hole e.pos leftOut
  unless ← fits (hole body) do
    set before
    throw m
  again (.told body) (some (← narrow fits hole id body)) refusal

/-- `put (hole e)` is accepted. Leave out less of `e`, so that `put` still accepts what is left. -/
partial def narrow (fits : Syn → M Bool) (hole : Syn → Syn) (put : Syn → Syn) (e : Syn) : M Syn := do
  let parts := e.parts
  let as := parts.map (·.2)
  let holes := as.map hole
  let all := fun (xs : List Syn) => put (e.withParts xs)
  let inside := fun (xs : List Syn) (i : Nat) (x : Syn) => narrow fits hole (fun y => all (xs.set i y)) x
  -- Each branch is right or wrong by itself, so each is checked without the others.
  -- When all are right by themselves, no smaller place is to blame.
  if (e matches .cases ..) && parts.length > 1 && (← fits (all holes)) then
    let mut out := as
    let mut found := false
    for (x,i) in as.zipIdx do
      unless ← fits (all (holes.set i x)) do
        found := true
        out := out.set i (← inside holes i x)
    return if found then e.withParts out else hole e
  -- The last part that is enough alone.
  for ((tail,x),i) in parts.zipIdx.reverse do
    if x matches .hole .. then continue
    if ← fits (all (as.set i (hole x))) then
      -- In an argument, a hole may hide a value that nobody used. That fault is of the whole path.
      if !tail && (← brings x) then continue
      return e.withParts (as.set i (← inside as i x))
  -- Several parts are wrong at once.
  if parts.length > 1 && (← fits (all holes)) then
    let mut now := holes
    for (x,i) in as.zipIdx do
      if ← fits (all (now.set i x)) then now := now.set i x
    if (now.zip as).any fun (a,b) => !(a matches .hole ..) || (b matches .hole ..) then
      for (x,i) in as.zipIdx do
        if now[i]? matches some (.hole _ _) then now := now.set i (← inside now i x)
      return e.withParts now
  return hole e

/-- Whether the hole for `x`, in the state just made, uses a value that `x` does not name. -/
partial def brings (x : Syn) : M Bool := do
  let used := x.refs []
  -- Unless it also gives one back: then the two were taken for each other here.
  return (← get).holes.any fun h => h.pos == x.pos && (h.kind matches .wrong _) &&
    (h.budget.any fun (i,t) => (t matches .here | .divided _) && !used.contains (h.names[i]?.getD "")) &&
    !(h.budget.any fun (i,t) => (t matches .elsewhere) && used.contains (h.names[i]?.getD ""))

partial def defined (key base : String) (entry : FnEntry) : M FnInfo := do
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
      let ty := pis false bs out
      -- Only laws may use a law with a single-use parameter, so its proof need not count uses.
      let env ← Reason.about (.at_ d.pos <| .untyped d.name ·) ((← get).env.constant key (if d.law && bs.any (·.mode == lin) then .index else reuse) ty)
      let s := (names.zip bs).foldl (fun s (x,b) => s.push b x) ({mods := entry.scope, law := d.law} : Scope)
      let (asks,known) ← assumptionText s out
      let h : Hole := {
        key, pos := d.pos, kind := .assumed, names := s.names, ctx := s.ctx, goal := out
        asks, known}
      modify fun w => {w with env, holes := w.holes ++ [h]}
      let f : FnInfo := ⟨key,names,d.law,ty⟩
      setState key (.done f)
      return f
  -- Functions of one implementation that call each other are defined together,
  -- also when they stand in several modules.
  let mates := Names.group w owner base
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

/-- A refused declaration, for those that use it. -/
partial def stated (key : String) (d : FnDecl) (names : List String) (ty : Expr) : M FnInfo := do
  let env ← Reason.about (.at_ d.pos <| .untyped d.name ·) ((← get).env.constant key reuse ty)
  modify ({· with env})
  let f : FnInfo := ⟨key,names,d.law,ty⟩
  setState key (.done f)
  return f

partial def finish (key : String) (d : FnDecl) (names : List String) (ty term : Expr) (partly := false) : M FnInfo := do
  if d.law && ((← get).recovery matches .told _) then return ← stated key d names ty
  let w ← share d (← get) key ty term
  unless d.law do
    if let some why := w.telling s!"{d.name} is a function, but it" term then failAt d.pos why
  let whole := expand w.defs term
  let attempt := match w.env.attempt key reuse ty term with
    -- A proof is never run, so it may be checked where nothing is consumed.
    | .error m => if d.law then (w.env.attempt key .index ty term).mapError fun _ => m else .error m
    | ok => ok
  match attempt with
  | .error m => do
    -- What is left of a body with a refused part may fail for that part alone.
    if !partly && !(w.recovery matches .stop) && (w.holes.any fun h => h.law == key && (h.kind matches .wrong _)) then
      let (bs,out) := opened names.length [] ty
      let s := (names.zip bs).foldl (fun s (x,b) => s.push b x)
        ({mods := [(key.splitOn ".").headD ""], law := d.law, inside := key} : Scope)
      return ← finish key d names ty (lams bs (← leave s d.pos "" out (.waiting "waits for the refused parts of its body"))) true
    if let some k := if d.law then none else w.lawOnly.find? fun k => anyGlobal (· == k) term then
      failAt d.pos s!"{d.name} is a function, but it uses the law {short k}, whose proof does not count single-use values; only laws may use it"
    failAt d.pos (.kernel d.name m.get)
  | .ok env =>
    if (← countedHole key) && (env.globals.head?.any (·.binding.mode == .index)) then
      failAt d.pos (.uncounted d.name)
    set {w with env, defs := if d.law then w.defs else (key,whole)::w.defs}
    unless d.law do
      modify fun out => {out with shapes := Shape.delay key names.length whole ty w.env.families out.shapes}
    let f : FnInfo := ⟨key,names,d.law,ty⟩
    setState key (.done f)
    return f
where
  opened : Nat → List Binder → Expr → List Binder × Expr
    | n+1,bs,.pi _ m a t => opened n (bs ++ [⟨m,a⟩]) t
    | _,bs,t => (bs,t)

/-- Decide which hole uses each single-use value. Every division that the
kernel accepts is kept in the report, since the author may still choose. -/
partial def share (d : FnDecl) (w : World) (key : String) (ty term : Expr) : M World := do
  let mine := w.holes.filter fun h => !h.budget.isEmpty && namesGlobal h.key term
  let pairs := mine.flatMap fun h => h.budget.map fun (i,_) => (h.key,i)
  if pairs.isEmpty then return w
  if pairs.length > 10 then failAt d.pos s!"{d.name} has too many single-use values at its holes to divide them; fill some holes first"
  let retype := fun (chosen : List (String × Nat)) => w.env.revise fun i => match i with
    | .const k b body => match mine.find? (·.key == k) with
      | some h =>
        let takes := chosen.filterMap fun (k,i) => if k == h.key then some i else none
        .const k {b with ty := h.type takes} body
      | none => i
    | _ => i
  let choices := (pairs.foldr (fun p acc => acc ++ acc.map (p :: ·)) [[]]).filter fun c =>
    (retype c).any fun env => (env.attempt key reuse ty term).isOk
  let some first := choices.head? | return w
  let holes := w.holes.map fun h =>
    if !mine.any (·.key == h.key) then h else
    {h with budget := h.budget.map fun (i,_) =>
      let here := choices.filter (·.contains (h.key,i))
      let name := h.names[i]?
      let others := (mine.filter fun o => o.key != h.key && o.budget.any fun (j,_) =>
        o.names[j]? == name && choices.any fun c => c.contains (o.key,j) && !c.contains (h.key,i)).map (short ·.key)
      (i,if here.length == choices.length then .here else if here.isEmpty then .elsewhere else .divided others)}
  return {w with env := (retype first).getD w.env, holes}
where
  namesGlobal (k : String) (t : Expr) : Bool :=
    unsettled {holes := [{key := k, pos := {}, kind := .wanted, names := [], ctx := [], goal := default}]} t

/-- In each case of a recursion the parameter is its pattern, so there is no equation. -/
partial def unnamed (p : Pos) (e : String) : M Unit := do
  unless e == "" do failAt p s!"this match is the recursion, where every case speaks of its pattern; there is no equation {e} here"

/-- The body of a function that calls no other function back. -/
partial def single (key : String) (entry : FnEntry) (names : List String) (bs : List Binder) (out : Expr) (body : Syn) :
    M Expr := do
  let d := entry.decl
  let s := (names.zip bs).foldl (fun s (x,b) => s.push b x)
    ({mods := entry.scope, tps := entry.tps, law := d.law, inside := key} : Scope)
  let calls := body.callsOf d.name names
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
  let .cases p (.name _ x []) e arms := body
    | failAt d.pos s!"{d.name} calls itself, so its body must start with a match on a parameter"
  unnamed p e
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
  -- Do not hide a call on an index behind a name outside its induction.
  let anchors := slot r :: (List.range n).filter fun i => ix.any (uses i)
  -- A recursion that may run many times cannot hold a value to use once.
  let once := fun (i : Nat) => s.ctx[i]?.any (!YutaUsage.unrestricted ·.mode)
  let open_ := (dependents s (.var (slot r)::ix) fun i =>
    !fixed (slot i) || (once i && !once (slot r))).map slot
  let open_ := waitsFor r open_ d.law (!once (slot r)) (← isInfo s.mods out)
  nameCalls s (anchors ++ open_.map slot) out fun s out _ => do
  let task : Task := ⟨d.name,d.law,names,bs,s,r,open_,out,arms.map fun (q,b) => ⟨[q],[],b,q.pos⟩,p,false,[],[]⟩
  recurse task

/-- Structural recursion for one function, in the scope of its parameters. -/
partial def recurse (t : Task) : M Expr := do
  let s := t.scope
  let .fam k ix ← typeOf s t.subject | failAt t.pos s!"{t.name} cannot match this value"
  public_ s k ix t.pos
  let goal := t.motive
  let f ← family (← get).env k
  let some inst := (← get).instOf k ix | failAt t.pos s!"{t.name} cannot match this value"
  -- Parts of a type that refers to this one share its family, but stay fields.
  let own := inst.sort.isPrefixOf
  let shapes ← indicesOf f ix
  let motive ← motiveOf k shapes (← typeOf s goal) t.subject goal
  let routes ← routesTo f shapes own
  let eliminate ← recursor [t] k f routes motive fun deep row j bits b own => do
    if shapes.rows[j]?.join.isNone then return .intro k j own
    let g ← branchGoal b k j row motive
    let title := ((inst.ctors.find? (·.2 == j)).map Prod.fst).getD ""
    let s' := s.enter b.ctx (branchNames s.ctx.length t.arms 0 title bits)
    let course := if deep then some ⟨routes,.fam k ix,false,1,0⟩ else none
    let sites := (bits.zip (own.zip b.slots)).filterMap fun (r,x,slot) =>
      if r then some (t.site x slot course b.ctx.length) else none
    let refine := shapes.refine s j b.ctx.length b.originals
    arm t inst k j (s'.mapTerms refine) g own sites
  return apps (← eliminate ix t.subject) (t.open_.map (.var ∘ t.slot))

/-- One branch of a recursion. `sites` pairs each smaller part with what the
recursion returned for it. -/
partial def arm (t : Task) (inst : Inst) (k : String) (j : Nat) (s : Scope) (goal : Expr)
    (fields : List Expr) (sites : List RecSite) : M Expr := do
  let some (name,_) := inst.ctors.find? (·.2 == j) | failAt t.pos "match"
  let n := fields.length
  let s := {s with sites := s.sites ++ sites}
  nameCalls s [] goal fun s goal d => openParams s (t.changing s) goal (fields.map (lift d)) fun s goal fields => do
    -- Give the matched parameter its constructor and run the source cases.
    let whole := Expr.intro k j fields
    let info ← isInfo s.mods (← typeOf t.scope t.subject)
    let depth := s.ctx.length - t.scope.ctx.length
    let x := lift depth t.subject
    let move := if info && !t.grouped then replace x whole 0 else id
    let s := if t.grouped && info then {s with vars := (t.names[t.at_]?.getD "",whole)::s.vars} else s.mapTerms move
    let rows := (← t.arms.mapM fun r => do
      let opened ← openRows inst [← spell inst 0 r] 0 name n (move ∘ lift (if t.grouped then 0 else depth))
      -- A name for the whole value means the constructor that it is here.
      return opened.map fun q => match r.col 0 with
        | some (.var _ x) => {q with vars := (x,whole)::q.vars}
        | _ => q).flatten
    let some r := rows.head? | failAt t.pos s!"no case for {name}"
    if let some (q,p,arms) := t.next? {r with pats := [.ctor r.pos name r.pats]} then
      let here := r.bindVars s fields
      let visible := t.open_.reverse.zipIdx.all fun (i,j) =>
        here.vars.lookup (t.names[i]?.getD "") == some (.var j)
      if r.pats.all plain && visible &&
          ((← typeOf here (.var (t.open_.reverse.idxOf q))) matches .fam ..) then
        let fixed := (t.at_,whole) :: t.fixed.map fun (i,v) => (i,lift depth v)
        let before ← get
        let again := recurse {t with
          scope := here, at_ := q, rebound := t.open_, open_ := t.open_.erase q
          out := goal, arms := arms.map fun (a,b) => ⟨[a],[],b,a.pos⟩
          pos := p, grouped := false, fixed}
        -- The results there are may be enough. Then this is a match as any other.
        match ← attempt (matrix s goal fields rows t.pos) with
        | .ok e => return e
        | .error m =>
          if m.noResult then return ← again
          if before.recovery matches .stop then throw m
          -- It is refused, and read on only to show the other faults. A missing
          -- result is none of them, if a recursion here would have it.
          let since := fun (w : World) => w.holes.drop before.holes.length
          let e ← matrix s goal fields rows t.pos
          unless (since (← get)).any (match ·.kind with | .wrong m => m.noResult | _ => false) do return e
          set before
          let e ← again
          if (since (← get)).isEmpty then throw m
          return e
    matrix s goal fields rows t.pos

/-- Bind the parameters that change between calls. Terms in `keep` follow. -/
partial def openParams (s : Scope) (ps : List (String × Expr)) (goal : Expr) (keep : List Expr)
    (k : Scope → Expr → List Expr → M Expr) : M Expr := do
  match ps with
  | [] => k s goal keep
  | (x,old)::ps =>
    let .pi c m a t ← normal goal | throw (.said "recursion: missing parameter")
    let s' := (s.push ⟨m,a⟩ x).mapTerms (replace (lift 1 old) (.var 0) 0)
    return .lam c m a (← openParams s' (ps.map fun (x,t) => (x,lift 1 t)) t (keep.map (lift 1)) k)

/-- Functions or laws that call each other. The recursion returns all of
their results at once; a function reads its own. Each has its name
at the types it is made for, and its name in the source. -/
partial def together (group : List (String × String)) : M Unit := do
  let tasks ← group.mapM fun (key,base) => do
    let some entry := (← get).fns.lookup key | throw (.said s!"unknown name {key}")
    setState key .busy
    let d := entry.decl
    let (names,bs,out) ← signature key base entry
    let s := (names.zip bs).foldl (fun s (x,b) => s.push b x)
      ({mods := entry.scope, tps := entry.tps, law := d.law, inside := key} : Scope)
    let some (.cases p (.name _ x []) e arms) := d.body
      | failAt d.pos s!"{d.name} calls itself through others, so its body must start with a match on a parameter"
    unnamed p e
    let some r := names.idxOf? x | failAt p s!"{x} is not a parameter of {d.name}"
    let copied := s.ctx[names.length-1-r]?.any (YutaUsage.unrestricted ·.mode)
    let open_ := waitsFor r ((List.range names.length).filter (· != r)) d.law copied (← isInfo s.mods out)
    let task : Task := ⟨d.name,d.law,names,bs,s,r,open_,out,
      arms.map fun (q,b) => ⟨[q],[],b,q.pos⟩,p,true,[],[]⟩
    return (key,d,bs,task)
  let old := (← get).holes.length
  let terms ← groupBodies (tasks.map (·.2.2.2))
  let refused := ((← get).holes.drop old).any (·.kind matches .wrong _)
  for (((key,d,bs,t),body),i) in groupEntries tasks terms do
    -- The terms differ only in the result that they read. After a refusal the first is enough.
    if refused && d.law && i > 0 then
      discard <| stated key d t.names (pis false bs t.out)
      continue
    let args := t.open_.map (.var ∘ t.slot)
    discard <| finish key d t.names (pis false bs t.out) (lams bs (apps body args))

partial def groupBodies (tasks : List Task) : M (List Expr) := do
  let some first := tasks.head? | throw (.said "empty group")
  unless tasks.all (·.law == first.law) do failAt first.pos "a law and a function cannot call each other"
  let kinds ← tasks.mapM fun t => do
    let .fam k ix ← typeOf t.scope t.subject | failAt t.pos s!"{t.name} cannot match this value"
    public_ t.scope k ix t.pos
    if anyVar (fun _ => true) (.fam k ix) then failAt t.pos "functions that call each other cannot match an indexed value yet"
    return (k,ix)
  let some (k,_) := kinds.head? | throw (.said "empty group")
  unless kinds.all (·.1 == k) do
    failAt first.pos "functions that call each other must match values of types that refer to each other"
  let f ← family (← get).env k
  -- For each type, all the results that a value of it has, as one type
  -- depending on the value.
  let sorts := (kinds.map (·.2)).eraseDups
  let of := fun (ix : List Expr) => (tasks.zip kinds).filterMap fun (t,(_,jx)) => if ix == jx then some t else none
  let place := fun (i : Nat) (ix : List Expr) => (kinds.take i).countP fun (_,jx) => ix == jx
  let bodies ← sorts.mapM fun ix => do
    let results := (of ix).map fun t => lower t.scope.ctx.length 1 (abstractAt t.subject t.motive)
    let some last := results.getLast? | throw (.said "empty group")
    return (ix,results.dropLast.foldr (fun a t => .sigma reuse reuse a (lift 1 t)) last)
  let motive ← sortMotive k bodies
  let routes := f.rows.map fun row => row.fields.map fun
    | .child _ ix => sorts.contains row.result && sorts.contains ix
    | .stored _ => false
  let eliminate ← recursor tasks k f routes motive fun deep row j bits b own => do
    let mine := of row.result
    let some t0 := mine.head? | return .intro k j own
    let g ← branchGoal b k j row motive
    let some inst := (← get).instOf k row.result | failAt first.pos s!"{t0.name} cannot match this value"
    let title := ((inst.ctors.find? (·.2 == j)).map Prod.fst).getD ""
    let base : Scope := {mods := [], law := first.law}
    let s := base.enter b.ctx (branchNames 0 (mine.flatMap (·.arms)) 0 title bits)
    let sites ← (row.fields.zip (bits.zip (own.zip b.slots))).flatMapM fun
      | (.child _ ci,true,x,slot) => do
        -- Deeper parts may have another type, so any function may be called.
        if deep then
          return (tasks.zip kinds).zipIdx.map fun ((t,(_,ix)),i) =>
            t.site x slot (some ⟨routes,.fam k ix,true,(of ix).length,place i ix⟩)
        (of ci).zipIdx.mapM fun (t,m) => do
          return t.site x (← component (typeOf s slot) (of ci).length slot m)
      | _ => return []
    let terms ← (mine.zip (parts mine.length g)).mapM fun (t,g) => do
      let names := branchNames 0 t.arms 0 title bits
      let s := {s with mods := t.scope.mods, tps := t.scope.tps, inside := t.scope.inside, names}
      ownEntry s g (← arm t inst k j s g own sites)
    return packs g terms
  (tasks.zip kinds).zipIdx.mapM fun ((t,(_,ix)),i) => do
    let whole ← eliminate ix t.subject
    component (normal (apps motive (ix ++ [t.subject]))) (of ix).length whole (place i ix)
where
  parts : Nat → Expr → List Expr
    | n+2,.sigma _ _ a t => a :: parts (n+1) (lower 1 0 t)
    | _,t => [t]
  packs : Expr → List Expr → Expr
    | .sigma b c a t,x::y::xs => .pack (.sigma b c a t) x (packs (lower 1 0 t) (y::xs))
    | _,x::_ => x
    | _,[] => default

end
end Surface
