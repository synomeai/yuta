import Std.Internal.Parsec.String
namespace Yuta.K10
open Std.Internal.Parsec Std.Internal.Parsec.String

inductive Tree (α : Type) where
  | leaf (x : α)
  | pair (l r : Tree α)
  deriving Repr, Inhabited

abbrev Ty := Tree String
inductive Body where
  | ret (v : Tree String)
  | split (p x y : String) (body : Body)
  deriving Inhabited

structure Param where
  name : String
  ty : Option Ty -- none binds an erased type parameter

structure Source where
  spec : String
  op : String
  params : List Param
  result : Ty
  impl : String
  args : List String
  body : Body

private def sym (s : String) : Parser Unit := skipString s *> ws
private def part (c : Char) := c.isAlphanum || c == '_'
private def kw (s : String) : Parser Unit :=
  attempt (skipString s *> notFollowedBy (satisfy part)) *> ws
private def name : Parser String := do
  let c ← satisfy fun c => c.isAlpha || c == '_'
  let s := String.singleton c ++ (← manyChars (satisfy part))
  if ["Spec","Impl","Proof","fn","linear","Type","split","as"].contains s then
    fail s!"reserved name '{s}'"
  ws
  return s

private def argsOf (p : Parser α) : Parser (List α) := do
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

private def param : Parser Param := do
  let linear ← (kw "linear" *> pure true) <|> pure false
  let x ← name
  sym ":"
  if linear then return ⟨x,some (← tree name)⟩
  kw "Type"
  return ⟨x,none⟩

private partial def bodyP : Parser Body := do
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
  return .ret (← tree name)

def source : Parser Source := do
  ws
  kw "Spec"
  let s ← name
  sym "{"
  kw "fn"
  let op ← name
  let ps ← argsOf param
  sym ":"
  let result ← tree name
  sym ";"
  sym "}"
  kw "Impl"
  let i ← name
  sym ":"
  kw "Spec"
  sym "."
  let target ← name
  if target != s then fail s!"unknown Spec.{target}"
  sym "{"
  kw "fn"
  let fnName ← name
  if fnName != op then fail s!"expected implementation of '{op}'"
  let xs ← argsOf name
  sym "{"
  let b ← bodyP
  sym "}"
  sym "}"
  eof
  return ⟨s,op,ps,result,i,xs,b⟩
end Yuta.K10
