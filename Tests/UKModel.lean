import research.UKModel.Driver
import research.UKModel.View
import research.UKModel.Trace

namespace UKModel.Tests
open Lower UK2 YutaLang.Model
open YutaLang.Rows (Node)

def ring := include_str "../Examples/B63/Ring.yuta"
def fifo := include_str "../Examples/P1/FIFO.yuta"
def source := include_str "../Examples/P1/Proof.yuta"
def tree := include_str "../Examples/B64/Tree.yuta"

def mutate (src before after : String) : E String := do
  unless (src.splitOn before).length == 2 do throw s!"fixture drift: {before}"
  return src.replace before after

def model (spec := fifo) (impl := ring) (proof := source) : E World := do
  build (← readInput spec impl proof)

def treeModel (impl : String) : E World := do
  build (← readInput (include_str "../Examples/P1/Tree.yuta") impl
    (include_str "../Examples/P1/TreeProof.yuta"))

def initial (w : World) : E Part := do
  return (← simplify w "initial" (← unary w "initForm").part).part


-- Test the mathematical induction independently of resource admissibility.
-- Inactive inference is diagnostic only. The last line insists that the
-- ordinary receiver does not certify this invalid use of the original child.
def linearCounterexample (w : World) (put get : Part) : E Unit := do
  let claim ← target w "balance"
  let ([hist,bound],body) := openPi claim | throw "expected binary goal"
  let .fam k [] := hist.ty | throw "expected operations"
  let m := Expr.lam .many .index hist.ty body
  let f ← family w.d k
  let goals ← obligations w.d [bound] k .recurse m
  let modelFn ← symbol w "fifo"
  let arms ← (goals.zip f.rows.zipIdx).mapM fun (ob,row,j) => do
    let post ← computeAt 96 (ob.scope.goal k j row m)
    let width := ob.scope.ctx.length
    if width == 0 then return ← byConversion w post
    let n := Expr.var width
    let prev := UK2.apps modelFn [n,.var (width-1)]
    let (rule,args) := if width == 2 then (get,[prev]) else (put,[n,prev,.var 0])
    let ih := Expr.var (width-2)
    let ihTy ← computeAt 96 (← infer w.d 512 false (ob.scope.ctx ++ [bound]) ih).ty
    let ctx := (ob.scope.ctx ++ [bound]).zipIdx.map fun (b,i) =>
      if args.contains (.var i) then b else Binder.index b.ty
    -- Drop the old IH binder. The new premise is indexed by the retained value.
    let dropIH := mapVars (fun d j => if j < width-2 then .var (j+d)
      else if j == width-2 then .univ 0 else .var (j+d-1)) 0
    discard <| retainedStep w (ctx.eraseIdx (width-2)) (dropIH post) (dropIH ihTy)
      (dropIH prev) rule (args.map dropIH)
    let eq ← computeAt 96 (← specialize rule.expected args)
    let p ← conclude w [(eq,UK2.apps rule.term args),(ihTy,ih)] post
    return ob.scope.abstractBody p
  let t := closeLam [hist,bound] (.elim k (Selection.recurse.routes f) (lift 1 m) (arms.map (lift 1)) (.var 0))
  same (← infer w.d 512 false [] t).ty claim
  reject "active use of history index" "binder usage" (Lower.receipt w "balance" t)

def fromSource (w : World) (i : Input) (ps : Lemmas) (name : String) : E Part := do
  for cmd in i.evidence do
    if let .call "lemma" [.call key [],args,_,code] := cmd then
      if key == name then return (← generate w ps key args code).part
  throw s!"missing lemma {name}"

def closed (w : World) (i : Input) : E Unit := do
  unless w.goals.length == i.laws.length + i.evidence.countP (· matches .call "lemma" _) do throw "changed fixture"
  let init ← initial w
  discard <| inductionEq w "seedOK"
  discard <| indexedInduction w "first"
  let joint ← fromSource w i [] "joint"
  let get ← fromSource w i [] "getTotal"
  let put ← fromSource w i [("joint",joint)] "putTotal"
  linearCounterexample w put get
  let record ← fromSource w i [] "recordPair"
  let ledger ← fromSource w i [("recordPair",record),("joint",joint),("putTotal",put),("getTotal",get)] "ledger"
  discard <| fromSource w i [("ledger",ledger)] "balance"
  let mut accepted := [("initial",init.term)]
  for name in ["latePut","lateGet"] do
    accepted := (name,(← witness w name).part.term)::accepted
  reject "partial public coverage" "open goal history" (complete i accepted)
  for (name,n) in [("pushOK",1),("popOK",1),("simulation",3),("balance",3)] do
    let method ← reduceClaim w name
    unless method.premises.length == n do throw "unexpected methods"
  let rules ← ["readOK","eventsOK"].mapM fun n => do return (← projectInvariant w n).part
  let h ← consequence w "simulation" "history" rules
  let some cap := w.terms.lookup "cap" | throw "cap"
  let eq ← specialize (← target w "balance") [.app cap (.var 1),.var 0]
  let r ← consequence w "simulation" "resources" rules [eq]
  for (name,cond) in [("history",h),("resources",r)] do
    reject "conditional certificate as closed proof" "type mismatch" (Lower.receipt w name cond.part.term)
  let .fam k [] ← w.typeName "Ops" | throw "operations"
  discard <| induction w.d k
  let some events := w.terms.lookup "events" | throw "projection"
  reject "runtime field loss" "binder usage" (infer w.d 512 true [] events)

def path (w : World) (capacity : Nat) (steps : String) : E Unit := do
  let val := fun x => Node.call x []
  let c := Nat.repeat (fun t => Node.call "More" [t]) (capacity-1) (val "One")
  let arg ← lower w {} c
  let n ← computeAt 256 (← lower w {} (.call "cap" [c]))
  let mut p := val "start"
  for op in steps.toList ++ ['.'] do
    let history ← lower w {} p
    for law in ["history","resources","simulation"] do
      context law (instanceAt w law [arg,history])
    context "balance" (instanceAt w "balance" [n,history])
    if op == '.' then break
    let phase ← computeAt 512 (← lower w {} (.call "run" [.call "script" [c,p]]))
    let .intro _ _ [state] := phase | throw "expected live state"
    let m ← computeAt 512 (← lower w {} (.call "fifo" [.call "cap" [c],p]))
    if op == '-' then
      context "popOK" (instanceAt w "popOK" [n,state,m])
      p := .call "dequeue" [p]
    else
      let x := val (String.singleton op)
      context "pushOK" (instanceAt w "pushOK" [n,state,m,← lower w {} x])
      p := .call "enqueue" [p,x]

-- Positions differ between constructors. Neither the declaration owner,
-- the number of fields nor the observed type coincides with the queue.
def projectionOrder : E Unit := do
  let impl := "Spec Sample { inductive Shade { Dark; Pale; } inductive Flag { Off; On; }
    inductive Record { Before(Shade,Flag); After(Flag,Shade); }
    fn reuse keep(linear r: Record): Record; }
    Impl Direct : Spec.Sample { fn keep(r) { r } }"
  let spec := "Spec Sample { model; shape(Shade,Dark,Pale); shape(Flag,Off,On); shape(Record,Before(Shade,Flag),After(Flag,Shade)); operation(keep,Record,Record); field(color,Record,Shade);
    law(refl,keep,args(r(Record)),same(color(keep(r)),color(r))); }"
  let proof := "Proof Trivial : Spec.Sample for Impl.Direct { prove(refl,reflexive); }"
  let ⟨w,_,_⟩ ← verifyAll (← readInput spec impl proof)
  for (ctor,values,color) in [("Before",["Pale","On"],"Pale"),("After",["Off","Dark"],"Dark")] do
    let value := Node.call ctor (values.map fun x => .call x [])
    let actual ← lower w {} (.call "color" [.call "keep" [value]])
    same actual (← lower w {} (.call color []))

def negative (w : World) : E Unit := do
  let renamed ← model (fifo.replace "events" "recorded") ring (source.replace "events" "recorded")
  discard <| initial renamed
  let changed ← mutate fifo "same(events(init(c)),Nil)" "same(events(init(c)),Saved(Nil))"
  reject "false initial event" "type mismatch" (initial (← model changed))
  reject "unknown observation" "initial: unknown" (model (changed.replace "Saved(Nil)" "Unknown(Nil)"))
  let bad ← mutate ring "i,S(j),b,S(e),q,w,h" "i,j,b,S(e),q,w,h"
  reject "incorrect capacity" "type mismatch" (initial (← model fifo bad))
  let swap ← mutate tree "Done(Fork(l,r))" "Done(Fork(r,l))"
  reject "swapped children" "missing consequence" (inductionEq (← treeModel swap) "rebuild")
  let observation ← mutate fifo "pair(cat(items(q),items(w)),h))));" "pair(cat(items(w),items(q)),h))));"
  reject "changed observation" "type mismatch" (projectInvariant (← model observation) "readOK")
  reject "ambiguous field" "expected a unique" (model (fifo.replace "field(events,State,Log(Page))" "field(events,State,Count)"))
  reject "recursive call on parent" "items: unknown" (model (fifo.replace "items(t),singleton" "items(q),singleton"))
  let first ← mutate ring "First(Snoc(t,x),y)" "First(Snoc(t,y),x)"
  reject "wrong queue head" "missing consequence" (indexedInduction (← model fifo first) "first")
  let broken ← mutate ring "Live(s) => Invalid(s);" "Live(s) => Live(s);"
  reject "late operation" "constructor mismatch" (witness (← model fifo broken) "latePut")
  let wrong ← mutate ring "i,Z,b,e,Empty,w,Miss(h)" "i,Z,b,e,Empty,w,Saved(h)"
  reject "wrong transition" "popOK: type mismatch" (path (← model fifo wrong) 1 "-")
  let .fam k [] ← w.typeName "Ops" | throw "history family"
  let f ← family w.d k
  let d ← declare w.d "$fork" {f with rows := f.rows ++ [⟨[.child lin [],.child lin []],[]⟩]}
  reject "duplicated seed" "binder usage" (induction d "$fork")
  let d ← declare w.d "$skip" {f with rows := f.rows ++ [⟨[.child lin []],[]⟩]}
  discard <| induction d "$skip"

#eval show IO Unit from do
  IO.ofExcept operations
  IO.ofExcept projectionOrder
  let i ← IO.ofExcept (readInput fifo ring source)
  let w ← IO.ofExcept (build i)
  IO.ofExcept (closed w i)
  IO.ofExcept (roundtrip w i)
  let tr ← IO.ofExcept (readInput (include_str "../Examples/P1/Tree.yuta") tree
    (include_str "../Examples/P1/TreeProof.yuta"))
  let cert ← IO.ofExcept (inductionEq (← IO.ofExcept (build tr)) "rebuild")
  discard <| IO.ofExcept (complete tr [("rebuild",cert.part.term)])
  IO.println "Closed and conditional proofs checked"
  IO.ofExcept (negative w)
  IO.println "Mutation checks passed"
  for (cap,ops) in [(1,"-AB-B--"),(2,"ABC-A---")] do
    IO.ofExcept (path w cap ops)
    IO.println s!"Checked capacity {cap}, {ops.length + 1} prefixes"
end UKModel.Tests
