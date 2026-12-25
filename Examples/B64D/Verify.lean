import YutaLang.Induction

/- Application-level symbolic proof driver. No extra kernel or VM rules. -/
open YutaLang Rows Std.Internal.Parsec Std.Internal.Parsec.String
open Node
abbrev Bindings := List (String × Node)

def rulesP (owner : String) (names : List String) : Parser Bindings := do
  unless (← header) == owner do fail "wrong spec"
  let rules ← names.mapM fun n => do
    kw n
    sym "=>"
    let v ← nodeP
    sym ";"
    return (n,v)
  sym "}"
  return rules

def atom (x : String) := call x []
def z := atom "Z"
def inc (x : Node) := call "S" [x]
def word := call "word"
def yes := atom "true"
def truth (p : Bool) := if p then yes else atom "false"

-- Natural normal form: explicit successors over a sorted sum of unknowns.
partial def parts : Node → E (Nat × List String)
  | .call "Z" [] => pure (0,[])
  | .call "S" [x] => do
    let (n,xs) ← parts x
    return (n+1,xs)
  | .call x [] => if x.startsWith "#+" then pure (0,(x.drop 2).toString.splitOn "+")
                  else throw "expected natural"
  | _ => throw "expected natural"

def natSum (a b : Node) : E Node := do
  let (m,xs) ← parts a
  let (n,ys) ← parts b
  let vs := (xs ++ ys).mergeSort
  return Nat.repeat inc (m+n) (if vs.isEmpty then z else atom ("#+" ++ String.intercalate "+" vs))

def sizeOfWord (xs : List Node) := xs.foldlM (fun n x =>
  match x with
  | .call "#qs" [] => natSum n (atom "#+qs")
  | .call "#ws" [] => natSum n (atom "#+ws")
  | _ => pure (inc n)) z

partial def evaluateRule (env : Bindings) : Node → E Node
  | .call "either" [p,q] => do
    if (← evaluateRule env p) == yes then return yes
    evaluateRule env q
  | .call "choose" [p,a,b] => do
    let v ← evaluateRule env p
    unless v == yes || v == atom "false" do throw "expected decision"
    evaluateRule env (if v == yes then a else b)
  | .call f args => do
    if args.isEmpty then
      if let some x := env.lookup f then return x
    let xs ← args.mapM (evaluateRule env)
    match f,xs with
    | "size",[.call "word" w] => sizeOfWord w
    | "sum",[a,b] => natSum a b
    | "cat",[.call "word" a,.call "word" b] => return word (a ++ b)
    | "head",[.call "word" (a::_)] =>
      if [atom "#qs",atom "#ws"].contains a then throw "unknown head"
      return a
    | "tail",[.call "word" (a::b)] =>
      if [atom "#qs",atom "#ws"].contains a then throw "unknown tail"
      return word b
    | "same",[a,b] =>
      if a == b then return yes
      -- Only decide disjoint forms. Distinct symbolic names may coincide.
      match a,b with
      | .call "word" (x::_),.call "word" [] =>
        if [atom "#qs",atom "#ws"].contains x then throw "unknown emptiness"
        return truth false
      | _,_ =>
        let (m,u) ← parts a
        let (n,v) ← parts b
        unless (m < n && u.all (v.contains ·) && u.eraseDups == u) ||
               (n < m && v.all (u.contains ·) && v.eraseDups == v) do throw "undecided equality"
        return truth false
    | "both",_ => return truth (xs.all (· == yes))
    | "either",_ => return truth (xs.any (· == yes))
    | "Model",[_,_] | "Nil",[] | "Saved",[_] | "Miss",[_] | "Refused",[_,_]
    | "Read",[_,_] | "word",_ | "S",[_] | "Z",[] => return call f xs
    | _,_ => throw s!"invalid expression {f}"

def applyRule (rules env : Bindings) (name : String) : E Node := do
  let some body := rules.lookup name | throw name
  evaluateRule env body

def replay (op : Equation.Op) (input : Node) : E Node := do
  match (op input).run 65536 with
  | (.ok (v,false),_) => return v
  | (.ok (_,true),_) => throw "whole input unavailable"
  | (.error (.need x _),_) => throw s!"unresolved {x}"
  | (.error (.failed e),_) | (.error (.exhausted e),_) => throw e

def expect (label : String) (a b : Node) : E Unit := do
  unless a == b do throw s!"{label}: got {Symbolic.showNode a}, expected {Symbolic.showNode b}"

-- A queue atom denotes a whole segment, never an individual page.
partial def unpack (segments : Bindings) : Node → E Node
  | .call "Empty" [] => pure (word [])
  | .call "Snoc" [a,x] => do
    let .call "word" xs ← unpack segments a | throw "segment"
    return word (xs ++ [x])
  | .call x [] => do
    let some w := segments.lookup x | throw s!"unknown segment {x}"
    return w
  | _ => throw "invalid queue"

def relate (rules segments : Bindings) (n state expected : Node) : E Unit := do
  let .call "Ring" [i,j,b,e,q,w,h] := state | throw "missing Ring"
  let env := [("i",i),("j",j),("b",b),("e",e),("q",← unpack segments q),
              ("w",← unpack segments w),("h",h),("n",n)]
  expect "layout" (← applyRule rules env "valid") yes
  expect "observation" (← applyRule rules env "read") expected

def buildOps (cs : List Construction) (cuts : Equation.Env) : E Equation.Env := do
  let mut env := cuts
  for c in cs do
    if (cuts.lookup c.name).isSome then continue
    let op ← Equation.derive c env
    env := (c.name,op)::env
  return env

def invoke (env : Equation.Env) (name : String) (arg : Node) : E Node := do
  let some op := env.lookup name | throw name
  replay op arg

def checkStep (cs : List Construction) (rules : Bindings) (b e : Node)
    (qs ws : List Node) : E Unit := do
  let i ← natSum (← sizeOfWord ws) b
  let .call "S" [j] ← natSum (← sizeOfWord qs) e | throw "zero span"
  let n ← natSum i (inc j)
  let q := atom "#q"
  let w := atom "#w"
  let h := atom "#h"
  let x := atom "#x"
  let seg := [("#q",word qs),("#w",word ws),("#tail",word qs.tail)]
  let s := call "Ring" [i,j,b,e,q,w,h]
  let xs := word (qs ++ ws)
  relate rules seg n s (call "Model" [xs,h])
  let view := match qs with
    | [] => atom "None"
    | y::_ => call "First" [atom "#tail",y]
  let front : Equation.Op := fun a => do
    unless a == q do throw (.failed "front applied to unexpected queue")
    return (view,false)
  let ops ← buildOps cs [("front",front)]
  let env := [("n",n),("h",h),("xs",xs),("x",x)]
  relate rules seg n (← invoke ops "push" (call "Add" [s,x])) (← applyRule rules env "put")
  relate rules seg n (← invoke ops "pop" s) (← applyRule rules env "get")

def opaqueCall (name : String) : Equation.Op := fun x => pure (call ("#" ++ name) [x],false)

def scriptCheck (cs : List Construction) : E Unit := do
  let some c := cs.find? (·.name == "eval") | throw "eval"
  let tags := ["Begin","Grow","Put","Get"]
  unless c.dom.root.ctors == tags do throw "script cases"
  let ops ← buildOps cs (["init","push","pop","eval"].map fun f => (f,opaqueCall f))
  let branch := fun (i : Nat) (args : List Node) => do
    let op ← Equation.foldClause c ops i
    replay op (call tags[i]! args)
  let seed := fun n => call "Seed" [n]
  let live := fun s => call "Live" [s]
  let n := atom "#n"
  let s := atom "#s"
  let x := atom "#x"
  let start := call "#init" [n]
  expect "begin" (← branch 0 []) (seed (atom "One"))
  expect "grow" (← branch 1 [seed n]) (seed (call "More" [n]))
  expect "late grow" (← branch 1 [live s]) (call "Invalid" [s])
  for (p,t) in [(seed n,start),(live s,s)] do
    expect "finish" (← invoke ops "finish" p) (live t)
    expect "put" (← branch 2 [p,x]) (live (call "#push" [call "Add" [t,x]]))
    expect "get" (← branch 3 [p]) (live (call "#pop" [t]))
  let runOps ← buildOps cs [("eval",opaqueCall "eval"),("finish",opaqueCall "finish")]
  let p := atom "#script"
  expect "run" (← invoke runOps "run" p) (call "#finish" [call "#eval" [p]])

def verifyRing (src publicSpec layout : String) : E Nat := do
  let publicRules ← (ws *> rulesP "FIFO" ["initial","put","get"] <* eof).run publicSpec
  let privateRules ← (ws *> rulesP "Layout" ["valid","read"] <* eof).run layout
  -- The state generator is complete only for this particular invariant.
  let layoutBasis ← (ws *> rulesP "Layout" ["valid","read"] <* eof).run
    "Spec Layout { valid => both(same(n,sum(i,S(j))),same(sum(size(w),b),i),same(sum(size(q),e),S(j)),either(same(w,word),same(e,Z))); read => Model(cat(q,w),h); }"
  unless privateRules == layoutBasis do throw "unsupported layout for this case split"
  let rules := publicRules ++ privateRules
  let f ← parseRows src
  let shapeP : Parser (List DataDecl × List Signature) := do
    let _ ← header
    let types ← many dataP
    let sigs ← many signatureP
    sym "}"
    return (types.toList,sigs.toList)
  let (types,sigs) ← (ws *> shapeP <* eof).run (include_str "Shape.yuta.in")
  let dataShape := fun (t : DataDecl) => (t.name,t.params,t.ctors)
  let signature := fun (t : Signature) => (t.fn,t.input,t.output)
  unless f.exports == ["init","run"] && f.types.map dataShape == types.map dataShape &&
      f.allSigs.map signature == sigs.map signature do throw "unexpected interface"
  let cs := (← elaborate 256 f).constructions
  discard <| Induction.cached
    "Spec Circular { law init : Capacity => State equals Ring(Z,k,Z,S(k),Empty,Empty,Nil) where k : Count { One => Z; More(x) => S(x); } }" src none
  discard <| Induction.cached
    "Spec Circular { law front : Queue(Page) => View preserves Page { Empty => word; Snoc(q,x) => word(q,x); None => word; First(t,y) => word(y,t); } }" src none
  let k := atom "#+k"
  let empty := atom "Empty"
  relate rules [] (inc k) (call "Ring" [z,k,z,inc k,empty,empty,atom "Nil"])
    (← applyRule rules [] "initial")
  let mut count := 0
  for b in [z,inc (atom "#+b")] do
    for e in [z,inc z,inc (inc (atom "#+e"))] do
      for qs in [[],[atom "#a"],[atom "#a",atom "#d",atom "#qs"]] do
        for ws in [[],[atom "#r",atom "#ws"]] do
          if (e == z && qs.isEmpty) || (e != z && !ws.isEmpty) then continue
          checkStep cs rules b e qs ws
          count := count + 1
  scriptCheck cs
  return count

def main (args : List String) : IO Unit := do
  let [src,p,l] := args | throw (IO.userError "expected Ring, FIFO, Layout")
  let n ← IO.ofExcept (verifyRing (← IO.FS.readFile src) (← IO.FS.readFile p) (← IO.FS.readFile l))
  IO.println s!"init/front verified; {n} symbolic layouts x put/get; script induction equations verified"
