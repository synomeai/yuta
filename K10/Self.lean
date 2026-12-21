import K10.Parser
import K7

/- Experimental spelling of K7 terms. Definitions are closed, transparent and
   available in source order. No primitives for the subjects of the examples. -/
namespace Yuta.K10.Self
open Std.Internal.Parsec Std.Internal.Parsec.String K7 Mixed

inductive RawF (ρ : Type) where
  | ref (x : String)
  | bind (lam : Bool) (calls : Calls) (mode : ρ) (x : String) (a b : RawF ρ)
  | sig (u v : ρ) (x : String) (a b : RawF ρ)
  | app (f a : RawF ρ)
  | pack (s a b : RawF ρ)
  | split (p result : RawF ρ) (x y : String) (body : RawF ρ)
  deriving Inhabited

abbrev Raw := RawF Mode

def ident : Parser String := do
  let x ← name
  if ["pi","lam","sig","pack","U0","U1","U2"].contains x then fail "reserved"
  return x

def mode : Parser Mode :=
  (kw "linear" *> pure .linear) <|> (kw "erase" *> pure .erased) <|>
  (kw "reuse" *> pure .reuse) <|> (kw "ghost" *> pure .ghostReuse)

partial def parseExpr {ρ : Type} (readMode : Parser ρ) : Parser (RawF ρ) := do
  if (← optional (kw "pack")) |>.isSome then
    sym "("
    let a ← parseExpr readMode
    sym ","
    let b ← parseExpr readMode
    sym ","
    let c ← parseExpr readMode
    sym ")"
    return .pack a b c
  if (← optional (kw "split")) |>.isSome then
    sym "("
    let t ← parseExpr readMode
    sym ","
    let r ← parseExpr readMode
    sym ","
    let x ← ident
    sym ","
    let y ← ident
    if x == y then fail "duplicate field"
    sym ","
    let b ← parseExpr readMode
    sym ")"
    return .split t r x y b
  let k ← optional ((kw "lam" *> pure true) <|> (kw "pi" *> pure false))
  if let some lam := k then
    let c ← (kw "once" *> pure Calls.once) <|> (kw "many" *> pure Calls.many)
    let u ← readMode
    let x ← ident
    sym ":"
    let a ← parseExpr readMode
    sym "."
    return .bind lam c u x a (← parseExpr readMode)
  if (← optional (kw "sig")) |>.isSome then
    let u ← readMode
    let v ← readMode
    let x ← ident
    sym ":"
    let a ← parseExpr readMode
    sym "."
    return .sig u v x a (← parseExpr readMode)
  let x ← name
  let args ← if (← peek?) == some '(' then argsOf (parseExpr readMode) else pure []
  return args.foldl RawF.app (.ref x)

structure DeclF (ρ : Type) where
  label : String
  ty : RawF ρ
  body : RawF ρ

inductive Role | spec | impl | proof deriving DecidableEq, Repr

def taggedWith {ρ : Type} (readMode : Parser ρ) : Parser (List (Role × DeclF ρ)) := do
  ws
  let blocks ← many do
    let role ← (kw "Spec" *> pure Role.spec) <|> (kw "Impl" *> pure Role.impl) <|>
      (kw "Proof" *> pure Role.proof)
    sym "{"
    let ds ← many do
      kw "fn"
      let x ← ident
      sym ":"
      let a ← parseExpr readMode
      sym "="
      let b ← parseExpr readMode
      sym ";"
      pure (DeclF.mk x a b)
    sym "}"
    if ds.isEmpty then fail "empty block"
    pure (ds.toList.map fun d => (role,d))
  eof
  if blocks.isEmpty then fail "no declarations"
  return blocks.toList.flatten

def sourceWith {ρ : Type} (readMode : Parser ρ) : Parser (List (DeclF ρ)) :=
  (fun ds => ds.map Prod.snd) <$> taggedWith readMode

abbrev Decl := DeclF Mode
def expr := parseExpr mode
def source := sourceWith mode

abbrev Defs := List (String × Term 0)

def lower (ds : Defs) (xs : List String) (n : Nat) : Raw → Except String (Term n)
  | .ref "U0" => pure (.univ 0)
  | .ref "U1" => pure (.univ 1)
  | .ref "U2" => pure (.univ 2)
  | .ref x => do
    let i := xs.idxOf x
    if h : i < n then return .var ⟨i,h⟩
    let some t := ds.lookup x | throw s!"unknown {x}"
    return ren Fin.elim0 t
  | .bind lam c u x a b => do
    let A ← lower ds xs n a
    let B ← lower ds (x::xs) (n+1) b
    return if lam then .lam c u A B else .pi c u A B
  | .sig u v x a b => do
    return .sigma u v (← lower ds xs n a) (← lower ds (x::xs) (n+1) b)
  | .app f a => do return .app (← lower ds xs n f) (← lower ds xs n a)
  | .pack s a b => do return .pack (← lower ds xs n s) (← lower ds xs n a) (← lower ds xs n b)
  | .split p r x y b => do
    return .split (← lower ds xs n p) (ren Fin.succ (← lower ds xs n r))
      (← lower ds (y::x::xs) (n+2) b)

def add (ds : Defs) (d : Decl) : Except String Defs := do
  if (ds.lookup d.label).isSome then throw "duplicate"
  let a ← lower ds [] 0 d.ty
  let t ← lower ds [] 0 d.body
  let view : View := fun x => reduce 64 x
  let some (.univ _) := view <$> inferWith view .nil a | throw "expected type"
  unless contracts view a do throw "contract"
  let some (actual,_) := check 64 .nil t | throw "K7 rejected term"
  unless view actual = view a do throw "signature mismatch"
  return (d.label,t)::ds

def load (s : String) (ds : Defs := []) : Except String Defs := do
  let decls ← source.run s
  decls.foldlM (fun acc d => (add acc d).mapError (fun e => s!"{d.label}: {e}")) ds

end Yuta.K10.Self
