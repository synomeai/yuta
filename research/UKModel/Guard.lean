import research.UKModel.Equations
namespace UKModel.Lower
open UK2 UK2.Expr

def symbol (w : World) (name : String) : E Expr := do
  let some f := w.terms.lookup name | throw s!"missing {name}"
  return f

-- Joint fold: a decision about len(xs) < n and the equation for appending
-- one element. The element is a logical parameter. No history is copied.
def snocGuard (w : World) : E Part := do
  let a ← w.typeName "$element"
  let len ← symbol w "size"
  let .lam _ _ list@(.fam listKey []) _ := len | throw "expected size domain"
  let number ← w.typeName "number"
  let .fam k [] := number | throw "expected unary natural"
  let some (_,eq) := w.equalities.find? (·.1 == number) | throw "missing equality"
  let cmp ← symbol w "less"
  let append ← symbol w "cat"
  let one ← symbol w "singleton"
  let succ := fun x => intro k 1 [x]
  let zero := intro k 0 []
  let result := fun xs n x =>
    sigma lin lin (fam "$decision" [apps cmp [app len xs,n]])
      (lift 1 (fam eq [app len (apps append [xs,app one x]),succ (app len xs)]))
  let each := fun xs x => pi .once lin number (result (lift 1 xs) (.var 0) (lift 1 x))
  let m := lam .many .index list (each (.var 0) (.var 1))
  let nil := intro listKey 0 []
  let baseM := lam .many .index number (result nil (.var 0) (.var 2))
  let baseCase := fun n j x => pack (result nil n x) (intro "$decision" j []) (reflAt eq (succ zero))
  let b0 := baseCase zero 0 (.var 1)
  let b1 := baseCase (succ (.var 0)) 1 (.var 2)
  let b1 ← atArgument w k (.var 0) (result nil (succ (.var 0)) (.var 2)) b1
  let base := lam .once lin number (elim k [[],[false]] baseM [b0,lam .once lin number b1] (.var 0))
  -- In a cons arm the context after binding n is n, IH, child, head, x.
  let xs := intro listKey 1 [.var 3,.var 2]
  let nextM := lam .many .index number (result (lift 1 xs) (.var 0) (.var 5))
  let cases ← [false,true].mapM fun more => do
    let i := if more then 1 else 0
    let n := if more then succ (.var 0) else zero
    let target := result (lift i xs) n (.var (4+i))
    let used := app (.var (1+i)) (if more then .var 0 else zero)
    let answer := if more then Expr.var 1 else
      elim "$decision" [[],[]] (lam .many .index (fam "$bit" [])
        (lam .many .index (fam "$decision" [.var 0]) (fam "$decision" [intro "$bit" 0 []])))
        [intro "$decision" 0 [],intro "$decision" 0 []] (.var 1)
    let step := congruent eq eq number succ (.var 0)
    let proof := Expr.split used (lift 1 target) (pack (lift 2 target) answer step)
    return if more then lam .once lin number proof else proof
  let step := lam .once lin number (elim k [[],[false]] nextM cases (.var 0))
  let enumKey ← match a with | .fam key [] => pure key | _ => throw "payload"
  let f ← family w.d enumKey
  unless f.rows.all (·.fields.isEmpty) do throw "expected enumeration"
  let claim := each (intro listKey 1 [.var 2,.var 1]) (.var 3)
  let byHead := elim enumKey (Selection.inspect.routes f)
    (lam .many .index a (abstractAt (.var 2) claim))
    (f.rows.zipIdx.map fun (_,j) => replaceAt (.var 2) (intro enumKey j []) 0 step) (.var 2)
  let arm := lam .once lin a (lam .once .index list (lam .once lin
    (each (.var 0) (.var 2)) byHead))
  let fn := lam .once .index a (lam .once lin list
    (elim listKey [[],[false,true]] (lift 1 m) [lift 1 base,lift 1 arm] (.var 0)))
  let ty := pi .once .index a (pi .once lin list (each (.var 0) (.var 1)))
  discard <| Request.fill ⟨[],ty⟩ w.d fn
  discard <| replay w.d ty fn 512
  return ⟨ty,fn⟩


-- Apply the joint result to an equation over a guarded pair. Constructor
-- computation picks the branches. Induction on the other component finishes
-- the residual equation, including successor through addition.
def guardedPair (w : World) (name : String) : E (Receipt w name) := do
  let guardProof ← snocGuard w
  let (g,post) := openPi (← target w name)
  let [⟨_,.fam payload []⟩,⟨_,pairTy@(.sigma _ _ _ (.fam other []))⟩,_] := g
    | throw "expected a guarded pair operation"
  let m := abstractAt (.var 1) post
  let goal ← norm 96 (exposePair pairTy m)
  let input := [Expr.var 2,.var 1,.var 4]
  let pair := apps guardProof.term input
  let .sigma _ _ (.fam _ [condition]) eqn ← norm 96 (← specialize guardProof.expected input)
    | throw "joint result"
  let .fam eq [lhs,rhs] := lift 1 eqn | throw "length equation"
  let some (a,_) := w.equalities.find? (·.2 == eq) | throw "missing length equality"
  let chooseM := lam .many .index (fam "$bit" [])
    (lam .many .index (fam "$decision" [.var 0])
      (replaceAt (lift 4 condition) (.var 1) 0 (lift 4 goal)))
  let branches ← [0,1].mapM fun i => do
    let branch ← norm 96 (apps chooseM [intro "$bit" i [],intro "$decision" i []])
    let ctx := abstractAt lhs branch
    let t ← equationFold w other (.var 2) (← norm 96 (subst [rhs] ctx))
    return backward eq a ctx (.var 0) t
  let choice := elim "$decision" [[],[]] chooseM branches (.var 1)
  let body := Expr.split (.var 1) m (.split pair (lift 1 goal) choice)
  let f ← family w.d payload
  unless f.rows.all (·.fields.isEmpty) do throw "expected enumeration"
  let arms := f.rows.zipIdx.map fun (_,j) => replaceAt (.var 0) (intro payload j []) 0 body
  let result := elim payload (Selection.inspect.routes f)
    (lam .many .index (fam payload []) (abstractAt (.var 0) post)) arms (.var 0)
  receipt w name (closeLam g result)

end UKModel.Lower
