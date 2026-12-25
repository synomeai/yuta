import research.UKModel.Steps
namespace UKModel.Lower
open UK2 UK2.Expr YutaLang.Model
open YutaLang.Rows (Node)

abbrev Lemmas := List (String × Part)

def requirePart (ps : Lemmas) (name : String) : E Part := do
  let some p := ps.lookup name | throw s!"unproved premise {name}"
  return p

def simulate (w : World) (ps : Lemmas) (name script evalFn seed init count : String)
    (methods : List Node) : E (Receipt w name) := do
  let rules ← methods.mapM fun n => do requirePart ps (← identOf n)
  let s ← prepareSim w name (← symbol w script) (← symbol w evalFn) (rules.map Part.expected)
  let cond ← simulation w name s (← requirePart ps seed) (← requirePart ps init) (← symbol w count)
  let args ← rules.mapM fun r => do
    let .lam _ b a t := r.term | throw "expected closed method"
    return lam .many b a t
  receipt w name (apps cond.part.term args)

def observeBy (w : World) (ps : Lemmas) (name src : String) (rules extra : List Node) : E (Receipt w name) := do
  let source ← requirePart ps src
  let rs ← rules.mapM fun n => do requirePart ps (← identOf n)
  let (g,goal) := openPi (← target w name)
  let xs := (List.range g.length).reverse.map Expr.var
  if extra.isEmpty then
    let p ← consequence w src name rs
    return ← receipt w name (closeLam g (apps p.part.term (xs ++ [apps source.term xs])))
  let [.call "using" [.call lemmaName [],.call fn []]] := extra | throw "additional premise"
  let [h,c] := g | throw "expected two arguments"
  let rule ← requirePart ps lemmaName
  let f ← symbol w fn
  let eq ← specialize rule.expected [app f (.var 1),.var 0]
  let p ← consequence w src name rs [eq]
  let body := apps p.part.term [.var 3,.var 1,apps source.term [.var 3,.var 1],
    apps rule.term [app f (.var 3),.var 1]]
  let ctx := abstractAt (.var 5) (lift 4 goal)
  let right := backward (← eqKey w h.ty) h.ty (abstractAt (.var 4) (subst [.var 3] ctx)) (.var 0) body
  let left := backward (← eqKey w c.ty) c.ty ctx (.var 2) right
  let result := Expr.split (app (← rebuildData w 32 c.ty) (.var 1)) (lift 1 goal)
    (.split (app (← rebuildData w 32 h.ty) (.var 2)) (lift 3 goal) left)
  receipt w name (closeLam g result)

def generate (w : World) (ps : Lemmas) (name : String) (args script : Node) : E (Receipt w name) := do
  match script with
  | .call "foldEquation" [] => unary w name
  | .call "simplify" (p::xs) =>
    for x in xs do discard <| symbol w (← identOf x)
    simplify w name (← requirePart ps (← identOf p))
  | .call "indexedInduction" [] => indexedInduction w name
  | .call "preserve" _ => preservation w name args script ps
  | .call "inductionEq" [] => inductionEq w name
  | .call "simulate" (.call s []::.call e []::.call a []::.call b []::.call c []::rs) =>
    simulate w ps name s e a b c rs
  | .call "project" [] => projectInvariant w name
  | .call "observeBy" (.call src []::.call "rules" rs::extra) => observeBy w ps name src rs extra
  | .call "guardedPair" [] => guardedPair w name
  | .call "pairEquation" [] => pairEquation w name
  | .call "carry" (.call "induct" [x]::.call fn []::steps) =>
    let .call "args" [_,.call k _] := args | throw "expected two arguments"
    unless (← identOf x) == k do throw "wrong induction variable"
    let rules ← steps.mapM fun step => do
      match step with
      | .call "base" [] => pure none
      | .call "guarded" [p] => return some (StepRule.mk (← requirePart ps (← identOf p)) true (some (← snocGuard w)))
      | .call "step" [p] => return some (StepRule.mk (← requirePart ps (← identOf p)) false none)
      | _ => throw "unknown fold method"
    carryFold w name (← symbol w fn) rules
  | .call "witness" [] => witness w name
  | .call "reflexive" [] =>
    let ([b],claim) := openPi (← target w name) | throw "unary equality"
    let .fam k [] := b.ty | throw "data"
    let t ← atArgument w k (.var 0) claim (← byConversion w claim)
    receipt w name (closeLam [b] t)
  | _ => throw "unsupported proof step"

def verifyIn (i : Input) (w : World) : E (Covered i w) := do
  let mut checked : List (Σ n : String, Receipt w n) := []
  let mut ps : Lemmas := []
  for cmd in i.evidence do
    let (name,args,script) ← match cmd with
      | .call "lemma" [n,a,_,t] => pure (← identOf n,a,t)
      | .call "prove" [n,t] => do
        let name ← identOf n
        let some (a,_) := i.laws.lookup name | throw "unknown law"
        pure (name,a,t)
      | _ => continue
    let p ← context name (generate w ps name args script)
    ps := (name,p.part)::ps
    checked := ⟨name,p⟩::checked
  let get := fun (name : String) => do
    for ⟨n,r⟩ in checked do
      if h : n = name then return (h ▸ r : Receipt w name)
    throw s!"open goal {name}"
  collect w get (publicNames i)

def verifyAll (i : Input) : E (Σ w : World, (_ : build i = .ok w) ×' Covered i w) := do
  match h : build i with
  | .error e => throw e
  | .ok w => return ⟨w,h,← verifyIn i w⟩

end UKModel.Lower
