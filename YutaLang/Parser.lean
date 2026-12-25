import Std.Internal.Parsec.String
import YutaUsage.Mode

namespace YutaLang
open YutaUsage Std.Internal.Parsec Std.Internal.Parsec.String

abbrev E := Except String

def unique (label : String) (xs : List String) : E Unit := do
  unless xs.Nodup do throw s!"duplicate {label}"

inductive Expr where
  | ref (name : String)
  | univ (i : Nat)
  | bind (lam : Bool) (calls : Calls) (mode : Mode) (x : String) (a t : Expr)
  | sig (b c : Mode) (x : String) (a t : Expr)
  | app (f x : Expr)
  | pack (s x y : Expr)
  | split (p : Expr) (whole : String) (m : Expr) (x y : String) (t : Expr)
  deriving Inhabited

structure Param where
  calls : Calls
  mode : Mode
  name : String
  ty : Expr

def bindParams (lam : Bool) (ps : List Param) (t : Expr) : Expr :=
  ps.foldr (fun p r => .bind lam p.calls p.mode p.name p.ty r) t

structure Field where
  name : String
  mode : Option Mode
  params : List Param
  ty : Expr
  value : Option Expr

structure Body where
  name : String
  args : List String
  value : Expr

inductive Role | impl | proof deriving DecidableEq, Repr

structure Provider where
  role : Role
  name : String
  target : String
  uses : List String
  bodies : List Body

inductive Block where
  | spec (name : String) (fields : List Field)
  | provider (p : Provider)

def sym (s : String) : Parser Unit := skipString s *> ws
private def part (c : Char) := c.isAlphanum || c == '_'
def kw (s : String) : Parser Unit :=
  attempt (skipString s *> notFollowedBy (satisfy part)) *> ws

private def word : Parser String := do
  let c ← satisfy fun c => c.isAlpha || c == '_'
  let x := String.singleton c ++ (← manyChars (satisfy part))
  ws
  return x

private def univIndex (s : String) := if s.startsWith "U" then (s.drop 1).toString.toNat? else none
def ident : Parser String := do
  let x ← word
  if (univIndex x).isSome || ["Spec","Impl","Proof","fn","for","pack","split","sig","lam","pi",
    "once","many","index","erase","linear","ghost","reuse"].contains x then fail s!"reserved {x}"
  return x

private def mode : Parser Mode :=
  (kw "index" *> pure .index) <|> (kw "linear" *> pure (.pass .linear)) <|>
  (kw "erase" *> pure (.pass .erased)) <|> (kw "reuse" *> pure (.pass .reuse)) <|>
  (kw "ghost" *> pure (.pass .ghostReuse))

private def calls : Parser Calls :=
  (kw "many" *> pure .many) <|> (kw "once" *> pure .once) <|> pure .once

def args (p : Parser α) : Parser (List α) := do
  if (← peek?) != some '(' then return []
  sym "("
  let x ← p
  let xs ← many (sym "," *> p)
  sym ")"
  return x :: xs.toList

partial def expr : Parser Expr := do
  let head ← if (← optional (kw "pack")).isSome then do
    sym "("
    let s ← expr
    sym ","
    let a ← expr
    sym ","
    let b ← expr
    sym ")"
    pure (Expr.pack s a b)
  else if (← optional (kw "split")).isSome then do
    sym "("
    let p ← expr
    sym ","
    let w ← ident
    sym ":"
    let m ← expr
    sym ","
    let x ← ident
    sym ","
    let y ← ident
    if x == y then fail "duplicate split field"
    sym ","
    let t ← expr
    sym ")"
    pure (Expr.split p w m x y t)
  else if (← optional (kw "sig")).isSome then do
    let b ← mode
    let c ← mode
    let x ← ident
    sym ":"
    let a ← expr
    sym "."
    pure (Expr.sig b c x a (← expr))
  else do
    let binder ← optional ((kw "lam" *> pure true) <|> (kw "pi" *> pure false))
    if let some l := binder then
      let k ← calls
      let b ← mode
      let x ← ident
      sym ":"
      let a ← expr
      sym "."
      pure (Expr.bind l k b x a (← expr))
    else if (← peek?) == some '(' then
      sym "("
      let x ← expr
      sym ")"
      pure x
    else
      let x ← word
      pure ((univIndex x).map Expr.univ |>.getD (.ref x))
  return (← args expr).foldl Expr.app head

private def param : Parser Param := do
  let k ← calls
  let b ← mode
  let x ← ident
  sym ":"
  return ⟨k,b,x,← expr⟩

private def field : Parser Field := do
  kw "fn"
  let m ← optional mode
  let x ← ident
  let ps ← args param
  sym ":"
  let a ← expr
  let v ← optional (sym "=" *> expr)
  sym ";"
  return ⟨x,m,ps,a,v⟩

private def body : Parser Body := do
  kw "fn"
  let x ← ident
  let ps ← args ident
  sym "{"
  let v ← expr
  sym "}"
  return ⟨x,ps,v⟩

private def providerRef : Parser String := do
  let role ← (kw "Impl" *> pure "Impl.") <|> (kw "Proof" *> pure "Proof.")
  sym "."
  return role ++ (← ident)

private def block : Parser Block := do
  if (← optional (kw "Spec")).isSome then
    let x ← ident
    sym "{"
    let fs ← many field
    sym "}"
    return .spec x fs.toList
  let r ← (kw "Impl" *> pure Role.impl) <|> (kw "Proof" *> pure Role.proof)
  let x ← ident
  sym ":"
  kw "Spec"
  sym "."
  let s ← ident
  let usingImpl ← if (← optional (kw "for")).isSome then do
    let i ← providerRef
    let more ← many (sym "," *> providerRef)
    pure (i :: more.toList)
  else pure []
  sym "{"
  let bs ← many body
  sym "}"
  return .provider ⟨r,x,s,usingImpl,bs.toList⟩

def parse (src : String) : Except String (List Block) :=
  (ws *> many block <* eof).run src |>.map Array.toList

end YutaLang

namespace YutaLang
open Std.Internal.Parsec Std.Internal.Parsec.String

def parseFile (file src : String) : Except String (List Block) :=
  match (ws *> many block <* eof) ⟨src, src.startPos⟩ with
  | .success _ bs => .ok bs.toList
  | .error it e =>
    let lines := (it.1.sliceTo it.2).toString.splitOn "\n"
    .error s!"{file}:{lines.length}:{(lines.getLast?.getD "").length+1}: {e}"

end YutaLang
