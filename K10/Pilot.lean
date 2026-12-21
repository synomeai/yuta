import K10.Routing

-- Research inputs only. The ordinary check/run grammar stays closed.
namespace Yuta.K10.Pilot
open Std.Internal.Parsec Std.Internal.Parsec.String Routing

private def join (xs : List String) := String.intercalate ", " xs
private def ppTy : Ty → String
  | .leaf x => x
  | .pair a b => "(" ++ ppTy a ++ ", " ++ ppTy b ++ ")"
  | .arrow a b => ppTy a ++ " -> " ++ ppTy b
private def ppExpr : Expr → String
  | .var x => x
  | .pair a b => "(" ++ ppExpr a ++ ", " ++ ppExpr b ++ ")"
  | .call f a => f ++ "(" ++ ppExpr a ++ ")"
private def ppBody : Body → String
  | .ret v => ppExpr v
  | .split p x y b => "split " ++ p ++ " as (" ++ x ++ ", " ++ y ++ ") { " ++ ppBody b ++ " }"
private def params (s : Signature) := join (s.params.map fun p =>
  match p.ty with
  | none => p.name ++ ": Type"
  | some ty => "linear " ++ p.name ++ ": " ++ ppTy ty)
private def ppSpec (s : Signature) (l : Law) :=
  "Spec " ++ s.spec ++ " {\n    fn " ++ s.op ++ "(" ++ params s ++ "): " ++ ppTy s.result ++
  ";\n    fn " ++ l.name ++ ": Eq(" ++ s.op ++ ", fn (" ++ join l.args ++ ") { " ++
  ppBody l.rhs ++ " });\n}"
private def ppImpl (s : Signature) (i : String) (xs : List String) (b : Body) :=
  "Impl " ++ i ++ " : Spec." ++ s.spec ++ " {\n    fn " ++ s.op ++ "(" ++
  join xs ++ ") { " ++ ppBody b ++ " }\n}"

private def recheck (text : String) : Except String String := do
  let _ ← build text
  return text

-- b: preserve the author-supplied bytes, including the actual Impl body.
def prove (text : String) : Except String String := do
  let (s,some law,i) ← (do
    let (s,l) ← specification
    kw "Impl"
    let i ← name
    return (s,l,i) : Parser _).run text | throw "expected an Eq law"
  let proof := "Witness_" ++ s.spec ++ "_" ++ i
  recheck (text.trimAsciiEnd.toString ++ "\n\nProof " ++ proof ++ " : Impl." ++ i ++
    " {\n    fn " ++ law.name ++ " { refl }\n}")

-- a: one witness already present in the reference equation.
def implement (text : String) : Except String String := do
  let (s,some l) ← (specification <* eof).run text | throw "missing reference law"
  prove (text.trimAsciiEnd.toString ++ "\n\n" ++ ppImpl s ("From_" ++ s.spec) l.args l.rhs)

-- c–e: one erased carrier and a nonempty flat list of linear inputs.
private def inputs (ps : List Param) : Except String (String × List String) := do
  let ⟨a,none⟩::rest := ps | throw "expected a type parameter"
  if rest.isEmpty || !(ps.map (·.name)).Nodup then throw "invalid input names"
  for p in rest do
    let some (.leaf t) := p.ty | throw "expected atomic inputs"
    if t != a then throw "expected one shared carrier"
  return (a,rest.map (·.name))

private def analyze (a : String) (xs : List String) : Expr → Except String (Ty × List Nat)
  | .var x => do
    let i := xs.idxOf x
    unless i < xs.length do throw s!"unknown input '{x}'"
    return (.leaf a,[i])
  | .pair x y => do
    let (u,p) ← analyze a xs x
    let (v,q) ← analyze a xs y
    return (.pair u v,p ++ q)
  | .call .. => throw "calls are outside the routing fragment"

private def returnExpr : Body → Except String Expr
  | .ret v => .ok v
  | .split .. => .error "split is outside the routing fragment"

private def perm (n : Nat) (p : List Nat) : Except String Unit := do
  unless p.mergeSort == List.range n do throw "each input must occur once"

private def populate (a : String) : Ty → List String → Except String (Expr × List String)
  | .leaf t,x::xs => if a == t then .ok (.var x,xs) else .error "carrier mismatch"
  | .pair l r,xs => do
    let (u,ys) ← populate a l xs
    let (v,zs) ← populate a r ys
    return (.pair u v,zs)
  | _,_ => .error "output shape does not fit the inputs"

private def specialize (s : Signature) (field : String) (p : List Nat) : Except String String := do
  let (a,xs) ← inputs s.params
  perm xs.length p
  let some ys := route xs p | throw "slot out of range"
  let (v,[]) ← populate a s.result ys | throw "missing output slots"
  return ppSpec s ⟨field,xs,.ret v⟩

private structure Inferred where
  spec : Signature
  order : List Nat
  text : String

private def inspectImpl (text : String) : Except String Inferred := do
  let (i,f,ps,b) ← (do
    ws; kw "Impl"; let i ← name; sym "{"; kw "fn"; let f ← name
    let ps ← argsOf param
    sym "{"; let b ← bodyP; sym "}"; sym "}"; eof
    return (i,f,ps,b) : Parser _).run text
  let (a,xs) ← inputs ps
  let (ty,p) ← analyze a xs (← returnExpr b)
  perm xs.length p
  let s : Signature := ⟨"Observed_" ++ i,f,ps,ty⟩
  let inferred ← specialize s ("routes_" ++ f) p
  let out ← prove (inferred ++ "\n\n" ++ ppImpl s i xs b)
  return ⟨s,p,out⟩

def inferSpec (text : String) := (inspectImpl text).map (·.text)

-- d: select one refinement; other legal routes need not satisfy its Eq.
def move (text : String) : Except String String := do
  let (s,field) ← (do
    let s ← signature
    kw "fn"; let f ← name; sym ":"; kw "NoFixedPoint"; sym "("
    let op ← name
    if s.op != op then fail "wrong operation in relation"
    sym ")"; sym ";"; sym "}"; eof
    return (s,f) : Parser _).run text
  let (a,xs) ← inputs s.params
  let p := (List.range xs.length).rotateLeft 1
  unless free p do throw "no fixed-point-free permutation of one slot"
  let out ← implement (← specialize s field p)
  let generated ← source.run out
  let (_,actual) ← analyze a generated.args (← returnExpr generated.body)
  unless actual == p && free actual do throw "generated route violates relation"
  return out

-- e: the consumer takes the flattened provider result in order.
def requireSpec (goal client : String) : Except String String := do
  let (s,some l) ← (specification <* eof).run goal | throw "missing end-to-end goal"
  let _ ← implement goal
  let c ← inspectImpl client
  let (a,xs) ← inputs s.params
  let (shape,want) ← analyze a l.args (← returnExpr l.rhs)
  let (carrier,_) ← inputs c.spec.params
  let (clientShape,[]) ← populate carrier c.spec.result xs | throw "client arity mismatch"
  let (goalShape,[]) ← populate a shape xs | throw "goal arity mismatch"
  unless ppExpr clientShape == ppExpr goalShape do throw "client output shape mismatch"
  let ids := List.range xs.length
  let inv := ids.map fun j => c.order.idxOf j
  unless route c.order inv == some ids do throw "consumer has no inverse"
  let some p := route want inv | throw "invalid goal"
  unless route p c.order == some want do throw "contract does not establish goal"
  let out ← specialize {s with spec := "Required_" ++ s.spec} ("requires_" ++ s.op) p
  let witness ← source.run (← implement out)
  let (_,actual) ← analyze a witness.args (← returnExpr witness.body)
  unless actual == p do throw "provider contract changed during emission"
  return out
end Yuta.K10.Pilot
