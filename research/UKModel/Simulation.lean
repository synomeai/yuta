import research.UKModel.Carry
import research.UKModel.Instances

namespace UKModel.Lower
open UK2 UK2.Expr

-- Strengthen a simulation by carrying one equality per possible next
-- operation. This avoids re-evaluating an index or inverting a finalizer.
structure Simulation where
  source : Expr
  history : String
  relation : String
  state : Expr
  phase : String
  live : Nat
  resultEq : String
  evaluate : Expr
  methods : List Expr

def Simulation.inputs (s : Simulation) (c p : Expr) : E (Expr × Expr × Expr) := do
  let .sigma _ _ _ (.sigma _ _ fact (.fam _ [n,_,m])) := subst [p,c] s.source
    | throw "expected an indexed invariant"
  return (subst [.univ 0,.univ 0] n,subst [.univ 0,.univ 0] m,fact)

def Simulation.transition (s : Simulation) (j : Nat) (n state model : Expr)
    (fields : List Expr) : E Expr := do
  let some t := s.methods[j]? | throw "missing method"
  let .pi _ _ _ (.fam key [_,next,_]) ← specialize t ([n,state,model] ++ fields)
    | throw "expected a preservation rule"
  unless key == s.relation do throw "different invariant"
  return subst [.univ 0] next

def Simulation.strengthen (s : Simulation) (w : World) (c p : Expr) : E Expr := do
  let (n,model,eq) ← s.inputs c p
  let f ← family w.d s.history
  let actions := f.rows.drop 1
  unless actions.length == s.methods.length do throw "missing action"
  let mut rest := eq
  for (row,j) in actions.zipIdx.reverse do
    let .child _ []::fields := row.fields | throw "expected a history extension"
    let args := fields.map (fun b => (b.binding s.history).ty)
    let d := args.length
    let xs := (List.range d).reverse.map Expr.var
    let ext := intro s.history (j+1) (lift (d+1) p::xs)
    let lhs := apps s.evaluate [lift (d+1) c,ext]
    let step ← s.transition j (lift (d+1) n) (.var d) (lift (d+1) model) xs
    let rhs := intro s.phase s.live [step]
    let law := args.foldr (pi .many .index) (fam s.resultEq [lhs,rhs])
    rest := sigma shared shared law (lift 1 rest)
  let inv := fam s.relation [lift 1 n,.var 0,lift 1 model]
  return sigma lin lin s.state (sigma shared shared inv (lift 1 rest))

-- Prove a telescope of continuations using the same verified equation.
partial def continuations (w : World) (ty eq proof : Expr) : E Expr := do
  match ty with
  | .sigma _ _ a b =>
    let p ← continuations w a eq proof
    return pack ty p (← continuations w (subst [p] b) eq proof)
  | .pi k mode a b =>
    return lam k mode a (← continuations w b (lift 1 eq) (lift 1 proof))
  | _ => useEquality w (← norm 96 ty) proof (← norm 96 eq)

-- The initialization obligation consists of constructor equations, some
-- of which require structural induction on a computed natural argument.
partial def initialFacts (w : World) (k : String) (x ty : Expr) : E Expr := do
  match ty with
  | .sigma _ _ a b =>
    let p ← initialFacts w k x a
    return pack ty p (← initialFacts w k x (subst [p] b))
  | .pi c b a t => return lam c b a (← initialFacts w k (lift 1 x) t)
  | _ =>
    if let .ok t := byConversion w ty then return t
    equationFold w k x ty

def startProof (w : World) (s : Simulation) (seed init : Part) (count : Expr) : E Expr := do
  let c := Expr.var 0
  let goal ← s.strengthen w c (intro s.history 0 [])
  let .sigma _ _ _ tail := goal | throw "state"
  let .fam key [x,y] ← specialize init.expected [c] | throw "initial equation"
  let .sigma _ _ inv post := subst [x] tail | throw "invariant"
  let ctx := abstractAt x inv
  let .fam pred ix ← norm 96 (subst [y] ctx) | throw "predicate"
  let (tag,args,facts) ← introduction w pred ix
  let .fam nk [] ← w.typeName "number" | throw "natural"
  let p ← initialFacts w nk (← norm 96 (app count c)) (← norm 96 facts)
  let r := backward key s.state ctx (app init.term c) (intro pred tag (args ++ [p]))
  let q ← continuations w (subst [r] post) (← specialize seed.expected [c]) (app seed.term c)
  return pack goal x (pack (subst [x] tail) r q)


def prepareSim (w : World) (goal : String) (trace evaluate : Expr) (methods : List Expr) :
    E Simulation := do
  let ([h,c],.fam k _) := openPi (← target w goal) | throw "expected binary predicate"
  let .fam hist [] := h.ty | throw "history"
  let [row] := (← family w.d k).rows | throw "expected a single evidence row"
  let some (.stored b) := row.fields.getLast? | throw "evidence"
  let .sigma _ _ state (.sigma _ _ (.fam eq [_,.intro phase live _]) (.fam rel _)) := b.ty
    | throw "simulation shape"
  let ev := lam .once lin c.ty (lam .once lin h.ty (app evaluate (apps trace [.var 1,.var 0])))
  return ⟨b.ty,hist,rel,state,phase,live,eq,ev,methods⟩


-- Extract a component of a right-associated tree of reusable facts.
def selectFact : Nat → Expr → Expr → E (Expr × Expr)
  | 0,.sigma _ _ t _,v => pure (t,.split v (lift 1 t) (.var 1))
  | n+1,.sigma _ _ _ r,v => do
    let tail := subst [.univ 0] r
    selectFact n tail (.split v (lift 1 tail) (.var 0))
  | 0,t,v => pure (t,v)
  | _,_,_ => throw "missing continuation"

def simulationStep (w : World) (s : Simulation) (ob : Obligation) (row : Row) (j : Nat)
    (method : Expr) : E Expr := do
  let width := ob.scope.ctx.length
  let ih := width-2
  let child := Expr.var (width-1)
  let c := Expr.var width
  let p := intro s.history (j+1) ob.scope.originals.reverse
  let goal ← s.strengthen w c p
  let .sigma _ _ _ tail ← s.strengthen w c child | throw "previous snapshot"
  let .sigma _ _ _ rest := subst [.var 3] (mapVars (fun d i => .var (d+i+4)) 1 tail)
    | throw "previous relation"
  let (n,model,_) ← s.inputs (lift 4 c) (lift 4 child)
  let xs := (List.range ih).reverse.map fun l => Expr.var (l+4)
  let next ← s.transition j n (.var 3) model xs
  let (law,e) ← selectFact j (subst [.var 1] rest) (.var 0)
  let fact ← specialize law xs
  let r := apps (lift 4 method) ([n,.var 3,model] ++ xs ++ [.var 1])
  let .sigma _ _ _ body := lift 4 goal | throw "goal"
  let actual := subst [next] body
  let .sigma _ _ _ post := actual | throw "expected postcondition"
  let q ← continuations w (subst [r] post) fact (apps e xs)
  let answer := pack (lift 4 goal) next (pack actual r q)
  let mut term := Expr.split (.var ih) (lift 1 goal) (.split (.var 0) (lift 3 goal) answer)
  for (field,i) in (row.fields.drop 1).reverse.zipIdx do
    let .fam k [] := (field.binding s.history).ty | throw "payload"
    let f ← family w.d k
    unless f.rows.all (·.fields.isEmpty) do throw "payload enumeration"
    let bs := f.rows.zipIdx.map fun (_,l) => replaceAt (.var i) (intro k l []) 0 term
    term := elim k (Selection.inspect.routes f)
      (lam .many .index (fam k []) (abstractAt (.var i) goal)) bs (.var i)
  return ob.scope.abstractBody term

def simulation (w : World) (name : String) (s : Simulation) (seed init : Part)
    (count : Expr) : E Conditional := do
  let claim ← target w name
  let ([h,c],.fam rel _) := openPi claim | throw "claim"
  let params ← s.methods.mapM fun rule => do
    let .pi _ b a t := rule | throw "operation"
    return Binder.mk shared (pi .many b a t)
  let g := Binder.mk shared c.ty::params.reverse
  let f ← family w.d s.history
  let m := lam .many .index h.ty (← s.strengthen w (.var 1) (.var 0))
  let goals ← obligations w.d g s.history .recurse m
  let mut arms := [← startProof w s seed init count]
  for ((ob,row),j) in ((goals.zip f.rows).drop 1).zipIdx do
    let rule := Expr.var (ob.scope.ctx.length + params.length-j)
    let arm ← context ("step " ++ toString j) (simulationStep w s ob row j rule)
    let armTy ← context ("usage " ++ toString j) (infer w.d 512 true g arm)
    same armTy.ty ob.expected
    arms := arms ++ [arm]
  let fold := elim s.history (Selection.recurse.routes f) (lift 1 m) (arms.map (lift 1)) (.var 0)
  let .sigma _ _ _ tail ← s.strengthen w (.var 1) (.var 0) | throw "result"
  let goal := fam rel [.var 1,.var 0]
  let .sigma _ _ _ rest := subst [.var 3] (mapVars (fun d i => .var (d+i+4)) 1 tail)
    | throw "final snapshot"
  let (_,eq) ← selectFact s.methods.length (subst [.var 1] rest) (.var 0)
  let out := subst [.var 4,.var 5] s.source
  let .sigma _ _ _ inner := out | throw "expected state"
  let evidence := pack out (.var 3) (pack (subst [.var 3] inner) eq (.var 1))
  let result := intro rel 0 [.var 5,.var 4,evidence]
  let proof := Expr.split fold (lift 1 goal) (.split (.var 0) (lift 3 goal) result)
  let innerFn := closeLam [h,⟨shared,c.ty⟩] proof
  let cap ← rebuildData w 32 c.ty
  let finalBody := backward (← eqKey w c.ty) c.ty (abstractAt (.var 3) (lift 2 goal))
    (.var 0) (apps (lift 4 innerFn) [.var 1,.var 2])
  let t := closeLam (h::c::params.reverse) (.split (app cap (.var 1)) (lift 1 goal) finalBody)
  let ty := quantify params.reverse claim
  discard <| Request.fill ⟨[],ty⟩ w.d t
  discard <| replay w.d ty t 512
  return ⟨params.map Binder.ty,⟨ty,t⟩⟩

end UKModel.Lower
