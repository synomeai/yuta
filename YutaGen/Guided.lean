import YutaGen.Search
import YutaGen.Relation

namespace YutaGen.Guided
open YutaCore YutaUsage YutaLang

-- Compare h's premise and conclusion at a neutral P. With index binders
-- and exactly one linear assumption, solve can only return that assumption.
private def equations (t : Term n) : Option (List (Term (n+8) × Term (n+8))) := do
  let .pi _ .index _ t := t | none
  let .pi _ .index _ t := t | none
  let .pi _ .index _ t := t | none
  let .pi _ .index _ t := t | none
  let .pi _ .index _ t := t | none
  let .pi _ .index _ t := t | none
  let .pi _ .index _ t := t | none
  let .pi _ (.pass .linear) h goal := t | none
  match wk h, goal with
  | .app (.app (.var i) a) b, .app (.app (.var j) c) d =>
    guard (i.val == 1 && j.val == 1)
    return [(a,c),(b,d)]
  | .app (.var i) a, .app (.var j) b =>
    guard (i.val == 1 && j.val == 1)
    return [(a,b)]
  | _, _ => none

private def normalize (fuel : Nat) (t : Term n) : Option (Term n) := do
  return (← (YutaCheck.norm fuel t).toOption).val

-- Give the suspended alternatives distinct free heads, raised over A,C,reply.
-- This is an analysis term only. It never crosses the checker boundary.
private def dependencies (fuel : Nat) (ty : Term 0) (law : Term 1) :
    Option (List Bool) := do
  let .pi k m a (.pi l b c (.pi j r u t)) := wk (wk ty) | none
  let hole := fun (i : Fin 5) =>
    Term.app (.app (.app (.var i) (.var 2)) (.var 1)) (.var 0)
  let op : Term 2 := .lam k m a (.lam l b c (.lam j r u
    (eta t (.app (.app (.app (.var 0) t) (hole 3)) (hole 4)))))
  let eqs ← equations (← normalize fuel (sub (fun _ => op) law))
  eqs.mapM fun (x,y) => do
    let uses := fun i => YutaLink.mentions x i || YutaLink.mentions y i
    guard (uses 8 != uses 9)
    return uses 8

structure Choice where
  handler : Term 3
  yes : Bool
  no : Bool

structure Batch where
  terms : List (Term 0)
  probes : Nat

-- One diagonal specialization per handler suffices for separated equations.
-- Unknown shape or exhausted analysis budget always returns to ordinary search.
def guide (fuel : Nat) (ty : Term 0) (law : Term 1) : Option Batch := do
  let nf ← normalize fuel ty
  let .pi k .index a (.pi l .index c (.pi j (.pass .linear) u t)) := nf | none
  guard (a == .univ 0 && c == .univ 0)
  let branch ← alternatives (wk u) t
  let ctx := Ctx.bind (.bind (.bind .nil .index a) .index c) (.pass .linear) u
  let handlers := solve 29 ctx branch []
  let deps ← dependencies fuel nf law
  let build := fun (x y : Term 3) => Term.lam k .index a (.lam l .index c
    (.lam j (.pass .linear) u (eta t (.app (.app (.app (.var 0) t) x) y))))
  let choices ← handlers.mapM fun h => do
    let eqs ← equations (← normalize fuel (inst law (build h h)))
    guard (eqs.length == deps.length)
    let ok := fun side => (deps.zip eqs).all fun (b,x,y) => b != side || x == y
    return Choice.mk h (ok true) (ok false)
  let pairs := Relation.certified choices choices Choice.yes Choice.no
  return ⟨pairs.map (fun z => build z.val.1.handler z.val.2.handler),handlers.length⟩

end YutaGen.Guided
