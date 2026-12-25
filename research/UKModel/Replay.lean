import research.UK35.Bridge
import research.UK2.Preserve

/- Experimental certificates, not a production acceptance path. No Model
   elaborator, generated Lean propositions or external proof search. -/
namespace UKModel
open UK2 UK2.Expr

def reject {α : Type} (label reason : String) (r : E α) : E Unit := do
  match r with
  | .ok _ => throw s!"{label}: accepted"
  | .error e => unless e.startsWith reason do throw s!"{label}: {e}"

-- A proof of equality between a fold and a closed reference function.
-- The candidate generator recognizes a single recursive successor. The
-- checker independently computes both branch goals from the supplied law.
def foldAgreement (d : Env) (key eqId : String) (out fn spec : Expr) : E Part := do
  let dom := fam key []
  let .lam _ _ _ (.elim _ [[],[true]] _ [_,stepFn] (.var 0)) := fn
    | throw "expected a unary fold"
  let base := intro key 0 []
  let mot := lam .many .index dom (fam eqId [app fn (.var 0),app spec (.var 0)])
  let stepCase := congruent eqId eqId out (fun y => apps stepFn [base,y]) (.var 0)
  let body ← derive d [⟨lin,dom⟩] key .recurse mot (.var 0)
    [reflAt eqId (.app spec base),stepCase]
  let goal := pi .once lin dom (.app mot (.var 0))
  let cert := lam .once lin dom body
  discard <| Request.fill ⟨[],goal⟩ d cert
  return ⟨goal,cert⟩

def project (source : String) : E UK35.Bridge.Project := do
  UK35.Bridge.compile (← YutaLang.Rows.parseRows source)

-- Two logical observations of the same state. The source equality is used
-- once. Each observation occurs only in a family index.
def projectBoth (a left right : Expr) (pr : Expr) : Expr :=
  let law := fun x y =>
    sigma lin lin (fam "LogEq" [app left x,app left y])
      (lift 1 (fam "ObsEq" [app right x,app right y]))
  let mot := lam .many .index a (lam .many .index a
    (lam .many .index (fam "InitEq" [.var 1,.var 0]) (law (.var 2) (.var 1))))
  let base := lam .once .index a (pack (law (.var 0) (.var 0))
    (reflAt "LogEq" (app left (.var 0))) (reflAt "ObsEq" (app right (.var 0))))
  elim "InitEq" [[false]] mot [base] pr

def fifo := include_str "../../Examples/P1/FIFO.yuta"

open YutaLang YutaLang.Rows Std.Internal.Parsec Std.Internal.Parsec.String in
def commands (spec : String) : UK2.E (List Node) := do
  let parser := do
    discard header
    kw "model"
    sym ";"
    let nodes ← many (nodeP <* sym ";")
    sym "}"
    return nodes.toList
  (ws *> parser <* eof).run spec

-- Fragment for first-order laws. Bindings are relative to the argument context.
-- The kernel checks the resulting goal and argument types, including indices.
open YutaLang.Rows in
partial def formula (d : Env) (g : Ctx) (symbols : List (String × Expr))
    (eqs : List (Expr × String)) (node : Node) : UK2.E Expr := do
  let .call name args := node
  let xs ← args.mapM (formula d g symbols eqs)
  let typeOf := fun x => do norm 96 (← infer d 512 false g x).ty
  match name,xs with
  | "both",[x,y] => return sigma lin lin x (lift 1 y)
  | "same",[x,y] =>
    let a ← typeOf x
    let some (_,key) := eqs.find? (·.1 == a) | throw "no equality family"
    return fam key [x,y]
  | "pair",[x,y] =>
    return pack (sigma lin lin (← typeOf x) (lift 1 (← typeOf y))) x y
  | _,_ =>
    let some (_,f) := symbols.find? (·.1 == name) | throw s!"unknown symbol {name}"
    return apps f xs

open YutaLang.Rows in
def unaryLaw (spec law op domain : String) : UK2.E (String × Node) := do
  let [.call _ [_,.call f [],.call "args" [.call x [.call a []]],body]] :=
      (← commands spec).filter (fun | .call n xs => n == "law" && xs.head? == some (.call law []))
    | throw "expected one unary law"
  unless f == op && a == domain do throw "law signature"
  return (x,body)

-- A fixture for the P1 observer, NOT a new primitive for the kernel.
def initial (spec : String) (env : Env) (cap state fn cert : Expr) : E Unit := do
  let .fam stateId [] := state | throw "state"
  let log := fam "Circular.Log(Page)" []
  let history := intro "Circular.Log(Page)" 0 []
  let q := "Circular.Queue(Page)"
  let page := fam "Circular.Page" []
  let d ← declare env "Contents" ⟨[],[⟨[],[]⟩,⟨[.stored ⟨lin,page⟩,.child lin []],[]⟩]⟩
  let list := fam "Contents" []
  let nil := intro "Contents" 0 []
  let cons := fun x y => intro "Contents" 1 [x,y]
  let a := sigma lin lin list log
  let d ← equality d "LogEq" log
  let d ← equality d "ObsEq" a
  let append := lam .once lin list (lam .once lin list
    (elim "Contents" [[],[false,true]] (lam .many .index list list)
      [.var 0,lam .once lin page (lam .once .index list
        (lam .once lin list (cons (.var 2) (.var 0))))] (.var 1)))
  let items := lam .once lin (fam q []) (elim q [[],[true,false]]
    (lam .many .index (fam q []) list) [nil,lam .once .index (fam q [])
      (lam .once lin list (lam .once lin page
        (apps append [.var 1,cons (.var 0) nil])))] (.var 0))
  discard <| Request.fill ⟨[],pi .once lin (fam q []) list⟩ d items
  let bits := [List.replicate 7 false]
  let [row] := (← family d stateId).rows | throw "one state constructor"
  let view ← branchScope stateId row (List.replicate 7 false) (lam .many .index state a)
  let read := fun out body => lam .once lin state (elim stateId bits
    (lam .many .index state out) [view.abstractBody body] (.var 0))
  let events := read log (.var 0)
  let observe := read a (pack a (apps append [app items (.var 2),app items (.var 1)]) (.var 0))
  reject "dropping linear state fields at runtime" "binder usage" (infer d 512 true [] events)
  let (x,body) ← unaryLaw spec "initial" "init" "Capacity"
  let saved := lam .once lin log (intro "Circular.Log(Page)" 1 [.var 0])
  let symbols := [("Saved",saved)] ++ [("init",fn),("events",events),("observe",observe),("nilList",nil),("Nil",history)]
  if symbols.any (·.1 == x) then throw "ambiguous argument"
  let goal := pi .once lin cap (← formula d [⟨lin,cap⟩] ((x,.var 0)::symbols)
    [(log,"LogEq"),(a,"ObsEq")] body)
  let term := lam .once lin cap (projectBoth state events observe (app cert (.var 0)))
  discard <| Request.fill ⟨[],goal⟩ d term
  discard <| replay d goal term 512

-- Independent receiver fixture for the formula in Proof.yuta/initForm.
def initForm (src : String) (spec : String := fifo) : E Unit := do
  let p ← project src
  let some op := p.exports.find? (·.name == "init") | throw "missing init"
  let c := op.input.label
  let s := op.output.label
  let count := "Circular.Count"
  let z := intro count 0 []
  let succ := fun a => intro count 1 [a]
  let nil := intro "Circular.Queue(Page)" 0 []
  let log := intro "Circular.Log(Page)" 0 []
  let cap := fam c []
  let ct := fam count []
  let pred := elim c [[],[true]] (lam .many .index cap ct)
      [z,lam .once .index cap (lam .once lin ct (succ (.var 0)))] (.var 0)
  let ref := lam .many lin cap (intro s 0 [z,pred,z,succ pred,nil,nil,log])
  let target := fam s []
  let d ← equality p.env "InitEq" target
  let fn := expanded p.env op.term
  let proof ← foldAgreement d c "InitEq" target fn ref
  checkProgram d [⟨Bridge.signature op.input op.output,fn⟩] [proof] 512
  discard <| replay d proof.expected proof.term 512
  initial spec d cap target fn proof.term
  reject "open induction is not conversion" "type mismatch"
    (same (app fn (.var 0)) (app ref (.var 0)))

-- Binary congruence by eliminating two equality witnesses, once each.
-- f and A are closed. u, v are the endpoints of the second proof.
def congr2 (key : String) (a f u v p q : Expr) : Expr :=
  let eq := fun x y => fam key [x,y]
  let op := fun x y => apps f [x,y]
  let motive := fun body => lam .many .index a (lam .many .index a
      (lam .many .index (eq (.var 1) (.var 0)) body))
  let outer := motive (eq (op (.var 2) (lift 3 u)) (op (.var 1) (lift 3 v)))
  let inner := motive (eq (op (.var 3) (.var 2)) (op (.var 3) (.var 1)))
  let diag := lam .once .index a (reflAt key (op (.var 1) (.var 0)))
  elim key [[false]] outer [lam .once .index a (elim key [[false]] inner [diag] (lift 1 q))] p

def treeLaw (src : String) : E Unit := do
  let p ← project src
  let [op] := p.exports | throw "one export"
  let key := op.input.label
  let tree := Bridge.ty op.input
  let result := Bridge.ty op.output
  let eq := "TreeEq"
  let d ← equality p.env eq result
  let fn := expanded p.env op.term
  let done := fun x => intro op.output.label 0 [x]
  let leaf := fun x => intro key 0 [x]
  let goal := fun x => fam eq [app fn x,done x]
  let m := lam .many .index tree (goal (.var 0))
  let .lam _ _ _ (.elim _ _ _ [_,join] _) := fn | throw "expected tree fold"
  let item := "Traversal.Item"
  let itemTy := fam item []
  -- A type-only mention of a linear payload cannot discharge its use.
  let naive := lam .once lin itemTy (reflAt eq (done (leaf (.var 0))))
  reject "unused leaf payload" "binder usage" (infer d 512 true [] naive)
  let colour := fun i => intro item i []
  let base := elim item [[],[]] (lam .many .index itemTy (goal (leaf (.var 0))))
    [reflAt eq (done (leaf (colour 0))),reflAt eq (done (leaf (colour 1)))] (.var 0)
  let dummy := leaf (colour 0)
  let combine := lam .once lin result (lam .once lin result
    (apps join [dummy,.var 1,dummy,.var 0]))
  let branch := congr2 eq result combine (app fn (.var 1)) (done (.var 1)) (.var 2) (.var 0)
  let proof ← derive d [⟨lin,tree⟩] key .recurse m (.var 0) [base,branch]
  let want := pi .once lin tree (goal (.var 0))
  let cert := lam .once lin tree proof
  discard <| Request.fill ⟨[],want⟩ d cert
  discard <| replay d want cert 512

def ring := include_str "../../Examples/B63/Ring.yuta"
def treeSource := include_str "../../Examples/B64/Tree.yuta"
end UKModel
