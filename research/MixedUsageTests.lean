import research.TermTests
import research.RequestDerivation
namespace Yuta.Term.Mixed
open Expr Yuta.Term.Tests
open YutaUsage (Mode)

def erased := Mode.pass .erased
def shared := Mode.pass .reuse
def ghost := Mode.pass .ghostReuse
def fnTy := pi .many lin N N
def ident := lam .many lin N (.var 0)

-- The same variable at a call, inside a pair and inside a constructor
-- must have exactly the same logical and runtime charges.
def agreement (d : Env) (m : Mode) : E Unit := do
  let d ← declare d "Box" ⟨[],[⟨[.stored ⟨m,fnTy⟩],[]⟩]⟩
  let box := intro "Box" 0 [.var 0]
  let accept := lam .once m fnTy box
  let pair := pack (.sigma m lin fnTy N) (.var 0) z
  for t in [app accept (.var 0),pair,box] do
    let p ← infer d 256 true [⟨m,fnTy⟩] t
    for c in List.finRange 2 do
      unless (p.use 0).get c == m.weight.get c do throw "inconsistent charge"
    discard <| infer d 256 true [] (lam .once m fnTy t)
  let rebox := elim "Box" [[false]] (lam .many .index (.fam "Box" []) (.fam "Box" []))
    [accept] (.intro "Box" 0 [ident])
  same (← infer d 256 true [] rebox).ty (.fam "Box" [])
  same rebox (.intro "Box" 0 [ident])

def mixed (d : Env) : E Unit := do
  -- The second field's type depends on the first, non-consuming index.
  let fields : List Binder := [.index N,⟨lin,atN (.var 0)⟩,⟨erased,N⟩,
    ⟨shared,fnTy⟩,⟨ghost,fnTy⟩]
  let d ← declare d "Mixed" ⟨[N],[⟨fields.map Field.stored,[.var 4]⟩]⟩
  let check := infer d 256 true []
  let value := intro "Mixed" 0 [z,nilV,z,ident,ident]
  same (← check value).ty (.fam "Mixed" [z])
  let body := intro "Mixed" 0 [.var 4,.var 3,.var 2,.var 1,.var 0]
  let arm := fields.foldr (fun b t => lam .once b.mode b.ty t) body
  let motive := lam .many .index N (lam .many .index (.fam "Mixed" [.var 0])
    (.fam "Mixed" [.var 1]))
  let run := elim "Mixed" [[false,false,false,false,false]] motive [arm] value
  same (← check run).ty (.fam "Mixed" [z])
  same run value
  reject (check (intro "Mixed" 0 [s z,nilV,z,ident,ident])) "type mismatch"
  reject (check (intro "Mixed" 0 [nilV,nilV,z,ident,ident])) "type mismatch"
  reject (check (lam .once lin N (intro "Mixed" 0 [z,nilV,.var 0,ident,ident]))) "binder usage"
  reject (check (lam .once lin fnTy (intro "Mixed" 0 [z,nilV,z,.var 0,ident]))) "binder usage"
  reject (check (lam .once ghost fnTy (intro "Mixed" 0 [z,nilV,z,.var 0,ident]))) "binder usage"
  reject (declare d "Hidden" ⟨[],[⟨[.stored ⟨shared,N⟩],[]⟩]⟩) "sharing requires evidence"
  reject (declare d "Dup" ⟨[],[⟨[.child shared []],[]⟩]⟩) "sharing requires evidence"
  let pair := sigma .index lin N (atN (.var 0))
  let pairValue := pack pair z nilV
  let splitValue := split pairValue pair (pack pair (.var 1) (.var 0))
  same (← check splitValue).ty pair
  same splitValue pairValue
  reject (check (split pairValue N (.var 1))) "binder usage"

def recursive (d : Env) (mode : Mode) : E Unit := do
  let d ← declare d "Tree" ⟨[],[⟨[],[]⟩,⟨[.child mode []],[]⟩]⟩
  let tree := fam "Tree" []
  let leaf := intro "Tree" 0 []
  let node := fun x => intro "Tree" 1 [x]
  let m := lam .many .index tree tree
  let make := fun x => lam .once .index tree (lam .once mode tree (node x))
  let fold := fun a b => elim "Tree" [[],[true]] m [a,b] (node leaf)
  let check := infer d 256 true []
  let run := fold leaf (make (.var 0))
  same (← check run).ty tree
  same run (node leaf)
  let keep := elim "Tree" [[],[false]] m [leaf,lam .once mode tree (node (.var 0))] (node leaf)
  same (← check keep).ty tree
  same keep (node leaf)
  -- The leaf captures a runtime resource. It is unavailable on a path
  -- where the only recursive invocation is erased or index-only.
  let capture := lam .once lin tree (fold (.var 0) (make (.var 0)))
  if mode == lin then
    discard <| check capture
  else
    reject (check capture) "binder usage"
    reject (check (fold leaf (lam .once .index tree (lam .once mode tree (.var 0))))) "binder usage"
    reject (check (fold leaf (lam .once .index tree (lam .once lin tree (.var 0))))) "type mismatch"

def runAll : E Unit := do
  let d ← table
  for m in [.index,lin,erased,shared,ghost] do agreement d m
  mixed d
  for m in [.index,lin,erased] do recursive d m

#eval runAll
#guard runAll.isOk
#print axioms Yuta.Term.keepDemand
#print axioms Yuta.Term.erasedNoRuntime
#print axioms Yuta.Term.linearDescent
end Yuta.Term.Mixed
#print axioms Yuta.Term.noRuntimeFrom
