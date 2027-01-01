import Yuta.Kernel_Environment

namespace Yuta.Term
open Expr

-- A checked motive determines every branch type, including the indices.
-- Surface forms can supply only the bodies, in the generated local scopes.
inductive Selection where
  | inspect
  | recurse
  | selected (routes : List (List Bool))

def Selection.routes (choice : Selection) (f : Family) : List (List Bool) :=
  match choice with
  | .selected bits => bits
  | .inspect => f.rows.map fun row => row.fields.map fun _ => false
  | .recurse => f.rows.map fun row => row.fields.map fun
    | .child .. => true
    | .stored .. => false

structure Obligation where
  scope : Branch
  expected : Expr

def obligations (d : Env) (ctx : Ctx) (id : String) (choice : Selection)
    (m : Expr) : E (List Obligation) := do
  let f ← family d id
  same (← infer d 512 false ctx m).ty (motiveTy id f)
  let routes := choice.routes f
  unless routes.length == f.rows.length do throw "coverage"
  (f.rows.zipIdx.zip routes).mapM fun ((row,j),mask) => do
    let scope ← branchScope id row mask m
    return ⟨scope,scope.expected id j row m⟩

def derive (d : Env) (ctx : Ctx) (id : String) (choice : Selection)
    (m subject : Expr) (bodies : List Expr) : E Expr := do
  let goals ← obligations d ctx id choice m
  unless goals.length == bodies.length do throw "coverage"
  let arms ← (goals.zip bodies).mapM fun (goal,t) => do
    let arm := goal.scope.abstractBody t
    same (← infer d 512 true ctx arm).ty goal.expected
    return arm
  let result := elim id (choice.routes (← family d id)) m arms subject
  -- Branch checks alone cannot account for resources captured across branches.
  discard <| infer d 512 true ctx result
  return result

-- Generate the reflexive family at any closed small type. The constructor
-- has an index argument, never a second consuming copy of the witness.
def equality (d : Env) (name : String) (a : Expr) : E Env :=
  declare d name ⟨[a,lift 1 a],[⟨[.stored (.index a)],[.var 0,.var 0]⟩]⟩

def reflAt (name : String) (x : Expr) := intro name 0 [x]

-- Transport along a proof, for any closed small type family P.
def transportAlong (d : Env) (name : String) (a p : Expr) : E Expr := do
  same (← infer d 512 false [] p).ty (.pi .many .index a (.univ 0))
  let rel := fam name [.var 1,.var 0]
  let m := lam .many .index a (lam .many .index (lift 1 a)
    (lam .many .index rel (.pi .once lin (.app (lift 3 p) (.var 2))
      (.app (lift 4 p) (.var 2)))))
  let ctx : Ctx := [⟨lin,rel⟩,.index (lift 1 a),.index a]
  let b := lam .once lin (.app (lift 4 p) (.var 0)) (.var 0)
  let e ← derive d ctx name .inspect m (.var 0) [b]
  let term := lam .once .index a (lam .once .index (lift 1 a) (lam .once lin rel e))
  discard <| infer d 512 true [] term
  return term
end Yuta.Term
