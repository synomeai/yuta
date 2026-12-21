import Std.Internal.Parsec.String
namespace Yuta.K10
open Std.Internal.Parsec Std.Internal.Parsec.String

inductive Tree (α : Type) where
  | leaf (x : α)
  | pair (l r : Tree α)
  deriving Repr, Inhabited

inductive Ty where
  | leaf (x : String)
  | pair (a b : Ty)
  | arrow (a b : Ty)
  deriving Inhabited

inductive Expr where
  | var (x : String)
  | pair (a b : Expr)
  | call (fnName : String) (x : Expr)
  deriving Inhabited

inductive Body where
  | ret (v : Expr)
  | split (p x y : String) (body : Body)
  deriving Inhabited

structure Param where
  name : String
  ty : Option Ty -- none binds an erased type parameter

structure Law where
  name : String
  args : List String
  rhs : Body

structure Source where
  spec : String
  op : String
  params : List Param
  result : Ty
  impl : String
  args : List String
  body : Body
  law : Option Law
  proofOnly : Bool
  proofName : Option String

def sym (s : String) : Parser Unit := skipString s *> ws
private def part (c : Char) := c.isAlphanum || c == '_'
def kw (s : String) : Parser Unit :=
  attempt (skipString s *> notFollowedBy (satisfy part)) *> ws
def name : Parser String := do
  let c ← satisfy fun c => c.isAlpha || c == '_'
  let s := String.singleton c ++ (← manyChars (satisfy part))
  if ["Spec","Impl","Proof","fn","linear","Type","split","as","Eq","refl"].contains s then
    fail s!"reserved name '{s}'"
  ws
  return s

def argsOf (p : Parser α) : Parser (List α) := do
  sym "("
  let x ← p
  let xs ← many (sym "," *> p)
  sym ")"
  return x :: xs.toList

private partial def tree (p : Parser α) : Parser (Tree α) := do
  if (← peek?) == some '(' then
    sym "("
    let l ← tree p
    sym ","
    let r ← tree p
    sym ")"
    return .pair l r
  return .leaf (← p)

def argument := ws *> tree (digits <* ws) <* eof

private partial def tyP : Parser Ty := do
  let t ← if (← peek?) == some '(' then do
    sym "("
    let a ← tyP
    sym ","
    let b ← tyP
    sym ")"
    pure (Ty.pair a b)
  else pure (Ty.leaf (← name))
  if (← peek?) == some '-' then
    sym "->"
    return .arrow t (← tyP)
  return t

private partial def exprP : Parser Expr := do
  if (← peek?) == some '(' then
    sym "("
    let a ← exprP
    sym ","
    let b ← exprP
    sym ")"
    return .pair a b
  let f ← name
  if (← peek?) == some '(' then
    sym "("
    let a ← exprP
    sym ")"
    return .call f a
  return .var f

def param : Parser Param := do
  let linear ← (kw "linear" *> pure true) <|> pure false
  let x ← name
  sym ":"
  if linear then return ⟨x,some (← tyP)⟩
  kw "Type"
  return ⟨x,none⟩

partial def bodyP : Parser Body := do
  if ← (kw "split" *> pure true) <|> pure false then
    let p ← name
    kw "as"
    sym "("
    let x ← name
    sym ","
    let y ← name
    sym ")"
    sym "{"
    let b ← bodyP
    sym "}"
    return .split p x y b
  return .ret (← exprP)

private def lawP (op : String) : Parser Law := do
  kw "fn"
  let law ← name
  if law == op then fail "duplicate Spec member"
  sym ":"
  kw "Eq"
  sym "("
  let lhs ← name
  if lhs != op then fail s!"expected law about '{op}'"
  sym ","
  kw "fn"
  let xs ← argsOf name
  sym "{"
  let b ← bodyP
  sym "}"
  sym ")"
  sym ";"
  return ⟨law,xs,b⟩

def target (role expected : String) : Parser Unit := do
  sym ":"
  kw role
  sym "."
  let x ← name
  if x != expected then fail s!"unknown {role}.{x}"

structure Signature where
  spec : String
  op : String
  params : List Param
  result : Ty

def signature : Parser Signature := do
  ws
  kw "Spec"
  let s ← name
  sym "{"
  kw "fn"
  let op ← name
  let ps ← argsOf param
  sym ":"
  let result ← tyP
  sym ";"
  return ⟨s,op,ps,result⟩

def specification : Parser (Signature × Option Law) := do
  let d ← signature
  let op := d.op
  let law ← if (← peek?) == some '}' then pure none else some <$> lawP op
  sym "}"
  return (d,law)

def source : Parser Source := do
  let (⟨s,op,ps,result⟩,law) ← specification
  let proofOnly ← (kw "Proof" *> pure true) <|> (kw "Impl" *> pure false)
  let i ← name
  target "Spec" s
  sym "{"
  kw "fn"
  let fnName ← name
  if fnName != op then fail s!"expected implementation of '{op}'"
  let xs ← argsOf name
  sym "{"
  let b ← bodyP
  sym "}"
  sym "}"
  let proofName ← if let some l := law then do
    if proofOnly then fail "an implementation law requires Impl"
    kw "Proof"
    let proof ← name
    if proof == s || proof == i then fail "duplicate Proof name"
    target "Impl" i
    sym "{"
    kw "fn"
    let field ← name
    if field != l.name then fail s!"expected proof of '{l.name}'"
    sym "{"
    kw "refl"
    sym "}"
    sym "}"
    pure (some proof)
  else pure none
  eof
  return ⟨s,op,ps,result,i,xs,b,law,proofOnly,proofName⟩
end Yuta.K10
