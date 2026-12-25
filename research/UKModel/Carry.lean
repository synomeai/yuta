import research.UKModel.Guard
import research.UKModel.Methods
namespace UKModel.Lower
open UK2 UK2.Expr

def eqKey (w : World) (a : Expr) : E String := do
  let some (_,k) := w.equalities.find? (·.1 == a) | throw "missing equality"
  return k

-- Promote a concrete algebraic value only by reconstructing it. No opaque
-- operation or linear input is coerced to a reusable binding.
def retained (a : Expr) (eq : String) (x : Expr) :=
  sigma shared lin a (fam eq [lift 1 x,.var 0])

def promoteFields (w : World) (a : Expr) (eq : String)
    (make : List Expr → Expr) (xs ps types : List Expr) : E Expr := do
  let n := ps.length
  let original := make xs
  let goal := retained a eq original
  let rebuilt := make ((List.range n).reverse.map fun j => .var (2*j+1))
  let mut t := reflAt eq rebuilt
  for (ty,i) in types.zipIdx.reverse do
    let e ← eqKey w ty
    let h := 2*(n-i-1)
    let partialArgs := xs.zipIdx.map fun (u,j) =>
      if j < i then Expr.var (2*(n-j)-1) else lift (2*n) u
    let lhs := make partialArgs
    let ctx := abstractAt (partialArgs[i]?.getD (.univ 0)) (fam eq [lhs,rebuilt])
    t := backward e ty ctx (.var h) t
  let result := pack (lift (2*n) goal) rebuilt t
  return ps.zipIdx.foldr (fun (p,i) b => Expr.split (lift (2*i) p) (lift (2*i+1) goal) b) result

def rebuildData (w : World) : Nat → Expr → E Expr
  | 0,_ => throw "not finite data"
  | fuel+1,a => do
    unless shareShape w.d.data a do throw "no structural sharing evidence"
    let eq ← eqKey w a
    let post := retained a eq (.var 0)
    let body ← match a with
      | .fam k [] => do
        let f ← family w.d k
        let m := lam .many .index a post
        let gs ← obligations w.d [] k .recurse m
        let arms ← (gs.zip f.rows.zipIdx).mapM fun (ob,r,j) => do
          let types := r.fields.map fun field => (field.binding k).ty
          let parts ← (r.fields.zip ob.scope.slots).mapM fun (field,slot) => do
            match field with
            | .child .. => pure slot
            | .stored b => return app (← rebuildData w fuel b.ty) slot
          let p ← promoteFields w a eq (intro k j) ob.scope.originals.reverse parts types
          return ob.scope.abstractBody p
        pure (elim k (Selection.recurse.routes f) m arms (.var 0))
      | .sigma _ _ l r => do
        let parts := [app (← rebuildData w fuel l) (.var 1),app (← rebuildData w fuel r) (.var 0)]
        let p ← promoteFields w a eq (fun xs => pack a (xs[0]?.getD l) (xs[1]?.getD r))
          [.var 1,.var 0] parts [l,r]
        pure (Expr.split (.var 0) post p)
      | _ => throw "not algebraic data"
    let t := lam .once lin a body
    discard <| Request.fill ⟨[],pi .once lin a post⟩ w.d t
    return t


-- A model pair is consumed linearly. Its components become available only
-- after reconstruction and a checked equality to the original pair.
structure Snapshot where
  a : Expr
  l : Expr
  r : Expr
  eq : String
  rebuild : Expr

def snap (s : Snapshot) (x : Expr) :=
  sigma shared lin s.l (sigma shared lin s.r
    (fam s.eq [lift 2 x,pack s.a (.var 1) (.var 0)]))

def snapshot (w : World) (a : Expr) : E Snapshot := do
  let .sigma _ _ l r := a | throw "expected model pair"
  let s : Snapshot := ⟨a,l,r,← eqKey w a,.univ 0⟩
  let make := pack a
  let m := snap s (.var 0)
  let left ← rebuildData w 32 l
  let right ← rebuildData w 32 r
  let orig := make (.var 1) (.var 0)
  let want := lift 4 (snap s orig)
  let .sigma _ _ _ tail := want | throw "snapshot"
  let t ← conclude w [(fam (← eqKey w l) [.var 5,.var 3],.var 2),
                       (fam (← eqKey w r) [.var 4,.var 1],.var 0)]
    (fam s.eq [lift 4 orig,make (.var 3) (.var 1)])
  let result := pack want (.var 3) (pack (subst [.var 3] tail) (.var 1) t)
  let body := Expr.split (app left (.var 1)) (lift 1 (snap s orig))
    (.split (app right (.var 2)) (lift 3 (snap s orig)) result)
  let fn := lam .once lin a (.split (.var 0) m body)
  discard <| Request.fill ⟨[],pi .once lin a m⟩ w.d fn
  return {s with rebuild := fn}

-- Evaluate a guarded expression using evidence of the decision. Its
-- condition may occur only in types. Both actual branches must typecheck.
def decideSnapshot (w : World) (s : Snapshot) (guardPart : Part) (args : List Expr)
    (next : Expr) : E Expr := do
  let .sigma _ _ (.fam _ [cond]) lenEq ← norm 96 (← specialize guardPart.expected args)
    | throw "expected a decision and equation"
  let .fam key _ := lenEq | throw "expected equation"
  let some (a,_) := w.equalities.find? (·.2 == key) | throw "unknown equation"
  let motive := lam .many .index (fam "$bit" [])
    (lam .many .index (fam "$decision" [.var 0])
      (snap s (replaceAt (lift 2 cond) (.var 1) 0 (lift 2 next))))
  let arms ← [0,1].mapM fun j => do
    let v ← norm 96 (replaceAt cond (intro "$bit" j []) 0 next)
    return app s.rebuild v
  let result := elim "$decision" [[],[]] (lift 2 motive) (arms.map (lift 2)) (.var 1)
  let combined := backward key a (lift 3 (snap s next)) (.var 0) result
  return .split (apps guardPart.term args) (lift 1 (snap s next)) combined


-- A step rule is selected by the caller. The generated term is checked
-- against the equation inferred from the fold, including every branch.
structure StepRule where
  law : Part
  parameter : Bool
  guardEvidence : Option Part := none

def carryStep (w : World) (s : Snapshot) (rule : StepRule) (g : Ctx)
    (claim prev old : Expr) : E Expr := do
  let width := g.length
  let ih := width-2
  let args := (if rule.parameter then [Expr.var (width+7)] else []) ++
    [pack s.a (.var 4) (.var 2)] ++ ((List.range ih).reverse.map fun i => Expr.var (i+7))
  let implication := pi .once lin old (lift 1 claim)
  let ctx := abstractAt (lift 6 prev) (lift 6 implication)
  let .pi _ _ pre post ← norm 96 (subst [pack s.a (.var 3) (.var 1)] ctx)
    | throw "step implication"
  let .sigma _ _ (.sigma _ _ _ (.sigma _ _ _ (.fam _ [x,_]))) result := post
    | throw "missing snapshot"
  let next := subst [.univ 0,.univ 0] x
  let action ← match rule.guardEvidence with
    | none => pure (app s.rebuild next)
    | some guardPart =>
      decideSnapshot w s guardPart [.var 7,.var 4,.var (width+7)] next
  let stepTy ← norm 96 (← specialize rule.law.expected args)
  let facts := [(stepTy,apps rule.law.term args),(lift 1 pre,Expr.var 0)]
  let eq ← conclude w facts (subst [action] result)
  let proof := lam .once lin pre (pack post action eq)
  let q := app (backward s.eq s.a ctx (.var 0) proof) (.var 4)
  let consume := Expr.split (.var ih) (lift 1 claim)
    (.split (.var 1) (lift 3 claim) (.split (.var 0) (lift 5 claim) q))
  let mut t := consume
  for i in [:ih] do
    let some ⟨_,.fam key []⟩ := g[i]? | throw "expected data argument"
    let f ← family w.d key
    unless f.rows.all (·.fields.isEmpty) do throw "expected enum"
    let arms := f.rows.zipIdx.map fun (_,j) => replaceAt (.var i) (intro key j []) 0 t
    t := elim key (Selection.inspect.routes f)
      (lam .many .index (fam key []) (abstractAt (.var i) claim)) arms (.var i)
  return t

def carryFold (w : World) (name : String) (model : Expr) (rules : List (Option StepRule)) :
    E (Receipt w name) := do
  let claim ← target w name
  let ([hist,bound],post) := openPi claim | throw "expected a parameter and history"
  let .fam k [] := hist.ty | throw "expected data"
  let a ← norm 96 (← infer w.d 512 false [hist,bound] (apps model [.var 1,.var 0])).ty
  let s ← snapshot w a
  let f ← family w.d k
  unless f.rows.length == rules.length do throw "coverage"
  let carry := sigma lin lin (snap s (apps model [.var 1,.var 0])) (lift 1 post)
  let m := lam .many .index hist.ty carry
  let param := Binder.mk shared bound.ty
  let goals ← obligations w.d [param] k .recurse m
  let arms ← ((goals.zip f.rows.zipIdx).zip rules).mapM fun ((ob,row,j),rule) => do
    let goal ← norm 96 (ob.scope.goal k j row m)
    let g := ob.scope.ctx
    let body ← context ("branch " ++ toString j) (do
      match rule with
      | none =>
        let .sigma _ _ _ b := goal | throw "base"
        let x ← norm 96 (apps model [.var 0,intro k j []])
        return pack goal (app s.rebuild x) (← byConversion w (subst [.univ 0] b))
      | some step =>
        let n := Expr.var g.length
        let child := Expr.var (g.length-1)
        let prev ← norm 96 (apps model [n,child])
        let old ← norm 96 (← specialize claim [n,child])
        carryStep w s step g goal prev old)
    let arm := ob.scope.abstractBody body
    discard <| context ("arm " ++ toString j) (infer w.d 512 true [param] arm)
    return arm
  let fold := elim k (Selection.recurse.routes f) (lift 1 m) (arms.map (lift 1)) (.var 0)
  let answer := backward s.eq s.a (lift 7 post) (.var 0) (.var 4)
  let value := Expr.split fold (lift 1 post)
    (.split (.var 1) (lift 3 post) (.split (.var 0) (lift 5 post) answer))
  let inner := closeLam [hist,param] value
  discard <| Request.fill ⟨[],quantify [hist,param] post⟩ w.d inner
  let retain ← rebuildData w 32 bound.ty
  let transport := backward (← eqKey w bound.ty) bound.ty
    (abstractAt (.var 3) (lift 2 post)) (.var 0) (apps inner [.var 1,.var 2])
  let t := closeLam [hist,bound] (.split (app retain (.var 1)) (lift 1 post) transport)
  receipt w name t

end UKModel.Lower
