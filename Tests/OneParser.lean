import Yuta.Surface.Link

/-! The parsers written in yuta (`Examples/Parser`) must build the programs that
`Surface.parse` builds. yuta proves, for every grammar that one token decides,
that a parser gives the meaning of a text exactly when the grammar has a tree
for it; this checks that the grammar and the meaning written in yuta are those
of the Lean version. -/
namespace Tests.OneParser
open Surface UK2 UK2.Expr
open Machine (Value)
open YutaUsage (Mode)

deriving instance Repr for Syn, Param
deriving instance Repr for Ctor
deriving instance Repr for DataDecl
deriving instance Repr for FnDecl
deriving instance Repr for Item
deriving instance Repr for Module

/-- The family and the tag of each constructor, by its name in the source. -/
abbrev Names := List (String × String × Nat)

private def make (n : Names) (c : String) (xs : List Expr) : E Expr := do
  let some (k,j) := n.lookup c | throw s!"no constructor {c}"
  return .intro k j xs

private def title (n : Names) : Value → E (String × List Value)
  | .node k j xs => do
    let some (c,_) := n.find? (·.2 == (k,j)) | throw "unknown constructor"
    return (c,xs)
  | _ => throw "expected data"

private partial def place (n : Names) (i : Nat) : E Expr := do
  if i == 0 then make n "Null" [] else
  make n (if i % 2 == 0 then "Even" else "Odd") [← place n (i/2)]

private partial def index (n : Names) (v : Value) : E Nat := do
  match ← title n v with
  | ("Null",[]) => return 0
  | ("Even",[r]) => return 2 * (← index n r)
  | ("Odd",[r]) => return 2 * (← index n r) + 1
  | _ => throw "expected a place"

private def signs : List (String × String) :=
  [("{","BraceL"),("}","BraceR"),("(","ParenL"),(")","ParenR"),("[","BrackL"),("]","BrackR"),(",","Comma"),
   (";","Semi"),(":","Colon"),("=","Equal"),("==","Same"),("=>","Arm"),("->","Arrow"),("<-","Back"),
   ("data","Data"),("type","Kept"),("fn","Fn"),("law","Law"),("use","Use"),("match","Match"),("as","As"),("let","Let"),
   ("rewrite","Rewrite"),("Spec","Contract"),("Library","Role"),("Impl","Filler"),("Proof","Prover"),("_","Under")] ++
  usages.map (fun (x,_) => (x,"Usage")) ++ builtin.map (·,"Own")

private def kind (t : Tok) (after : Tok) : String :=
  if t.text == "?" then
    if after.word && after.pos.line == t.pos.line && after.pos.col == t.pos.col+1 then "AskNear" else "Ask"
  else match signs.lookup t.text with
    | some k => k
    | none => if isNumeral t.text then "Number" else
      (if isUpper t.text then "Big" else "Small") ++ (if t.text.contains '.' then "From" else "")

/-! The program that the parser returns, with its tokens looked up. What the
grammar reads but means nothing is refused here. The one check that is left to
Lean is that a list or a pattern does not introduce a name twice. -/
section
variable (n : Names) (toks : Array Tok)

private def bad : E α := throw "refused"

private def distinct (xs : List String) : E Unit :=
  let xs := xs.filter (· != "")
  if xs.eraseDups.length == xs.length then return else bad

private def tok (v : Value) : E Tok := do
  let ("Token",[_,i]) ← title n v | throw "expected a token"
  let t := toks[← index n i]?.getD default
  if versioned t.text then return t else bad

private def may (item : Value → E α) (v : Value) : E (Option α) := do
  match ← title n v with
  | ("With",[x]) => some <$> item x
  | _ => return none

private partial def many (item : Value → E α) (v : Value) : E (List α) := do
  match ← title n v with
  | ("Cons",[x,r]) => return (← item x) :: (← many item r)
  | _ => return []

private def text (v : Value) : E String := return (← tok n toks v).text

/-- Only introductions need a fresh name. References keep their version. -/
private def newName (v : Value) : E Tok := do
  let t ← tok n toks v
  if t.text.contains '@' then bad else return t

private def variable_ (v : Value) : E String := return (match (← newName n toks v).text with | "_" => "" | x => x)
private def usage (v : Value) : E (Option Mode) := return (← may n (text n toks) v).bind (usages.lookup ·)

private partial def pat (v : Value) : E Pat := do
  match ← title n v with
  | ("Any",[t]) => return .wild (← tok n toks t).pos
  | ("Var",[t]) => let t ← newName n toks t; return .var t.pos t.text
  | ("Make",[t,ps]) => let t ← tok n toks t; return .ctor t.pos t.text (← many n pat ps)
  | ("Both",[t,a,b]) => return .tuple (← tok n toks t).pos (← pat a) (← pat b)
  | _ => throw "expected a pattern"

mutual
private partial def syn (v : Value) : E Syn := do
  let (c,xs) ← title n v
  let t::xs := xs | throw "expected a term"
  let t ← tok n toks t
  match c,xs with
  | "Named",[ts] => return .name t.pos t.text (← many n syn ts)
  | "Call",[f,xs] => return .call t.pos (← syn f) (← many n syn xs)
  | "Equation",[a,b] => return .same t.pos (← syn a) (← syn b)
  | "Function",[w,ps,b] => return .arrow t.pos (← may n (tok n toks) w).isSome (← params ps) (← syn b)
  | "Tuple",[p,b] => return .tuple t.pos (← param p) (← syn b)
  | "Lambda",[ps,b] => return .lam t.pos (← params ps) (← syn b)
  | "Cases",[x,e,r] =>
    let e := (← may n (variable_ n toks) e).getD ""
    let r ← many n (fun v => do
      let ("Case",[q,b]) ← title n v | throw "expected a case"
      return (← pat n toks q,← syn b)) r
    r.forM fun (q,_) => distinct (e :: q.binds)
    return .cases t.pos (← syn x) e r
  | "Bind",[u,q,a,x,b] =>
    let q ← pat n toks q
    distinct q.binds
    let u ← usage n toks u
    if u.isSome && !(q matches .var .. | .wild _) then bad
    return .bind t.pos u q (← may n syn a) (← syn x) (← syn b)
  | "Replace",[d,e,b] => return .rewrite t.pos (← may n (tok n toks) d).isSome (← syn e) (← syn b)
  | "Hole",[x] => return .hole t.pos ((← may n (variable_ n toks) x).getD "")
  | "Wrong",[] => bad
  | _,_ => throw "expected a term"

private partial def param (v : Value) : E Param := do
  let ("Param",[t,u,x,a]) ← title n v | throw "expected a parameter"
  return .mk (← tok n toks t).pos (← usage n toks u) ((← may n (variable_ n toks) x).getD "") (← may n syn a)

/-- Parameters, which introduce their names together. -/
private partial def params (v : Value) : E (List Param) := do
  let ps ← many n param v
  distinct (ps.map (·.name))
  return ps
end

private def ctor (v : Value) : E Ctor := do
  let ("Ctor",[t,ps,r,a]) ← title n v | throw "expected a constructor"
  let t ← newName n toks t
  return ⟨t.pos,t.text,← params n toks ps,← may n (syn n toks) r,(← may n (text n toks) a).bind (·.toNat?)⟩

private def item (fillingVersion : Bool) (v : Value) : E Item := do
  let (c,xs) ← title n v
  let itemName := if fillingVersion then tok n toks else newName n toks
  let types := fun v => do
    let ts ← many n (fun x => Tok.text <$> newName n toks x) v
    distinct ts
    return ts
  match c,xs with
  | "Using",[t] => let t ← tok n toks t; return .use t.pos t.text
  | "Type",[k,t,ts,ps,cs] =>
    let t ← itemName t
    let ps ← params n toks ps
    if ps.any (·.usage.isSome) then bad
    return .data ⟨t.pos,t.text,(← text n toks k) == "data",← types ts,ps,← may n (many n (ctor n toks)) cs⟩
  | "Def",[k,t,ts,ps,r,b] =>
    let t ← itemName t
    return .fn ⟨t.pos,t.text,(← text n toks k) == "law",← types ts,← params n toks ps,← may n (syn n toks) r,← may n (syn n toks) b⟩
  | _,_ => throw "expected a declaration"

private def module (v : Value) : E Module := do
  let ("Module",[k,x,o,b,is,a]) ← title n v | throw "expected a module"
  let k ← tok n toks k
  let role := (([("Spec",.spec),("Impl",.impl),("Proof",.proof)] : List (String × Role)).lookup k.text).getD .library
  let adoption ← may n (fun v => do
    let ("Adopt",[t,i,e]) ← title n v | throw "expected an adoption"
    let evidence ← may n (text n toks) e
    return (⟨(← tok n toks t).pos,← text n toks i,evidence.map fun x => if isUpper x then x else "?" ++ x⟩ : Adoption)) a
  let target ← may n (text n toks) o
  let items ← many n (item n toks (target.any (·.contains '@'))) is
  return ⟨k.pos,role,(← newName n toks x).text,target,← may n (text n toks) b,items,adoption⟩
end

/-- The parser `by_` with the grammar of yuta. Its laws are checked by `yuta`. -/
def load (by_ : String) : IO World := do
  let mut all : List Module := []
  for f in ["Grammar","Action","Sets","Lookahead","Spec","Yuta","YutaSets","Syntax","YutaAction",by_] do
    let path := s!"Examples/Parser/{f}.yuta"
    all := all ++ (← IO.ofExcept (Surface.parse path (← IO.FS.readFile path)))
  let r : Err Built := build (all.map fun m => {m with items := m.items.filter fun
    | .fn f => !f.law
    | _ => true})
  return (← IO.ofExcept r).world

inductive Answer where
  | program (ms : List Module)
  /-- Where the text stops following the grammar. -/
  | stop (p : Pos)
  | refused

def read (w : World) (n : Names) (parser : Expr) (toks : Array Tok) : E Answer := do
  let ts ← (toks.toList.dropLast.zipIdx).foldrM (fun (t,i) r => do
    make n "Next" [← make n "Token" [← make n (kind t (toks[i+1]?.getD default)) [],← place n i],r]) (← make n "End" [])
  match ← title n (← Machine.load w.env [] (.app parser ts)) with
  | ("Good",[v]) => match ← title n v with
    | ("Program",[ms]) => match many n (module n toks) ms with
      | .ok ms => return .program ms
      | .error "refused" => return .refused
      | .error e => throw e
    -- The empty text.
    | _ => return .program []
  | ("Bad",[r]) => match ← title n r with
    | ("Next",[t,_]) => return .stop (← tok n toks t).pos
    | _ => return .stop toks.back!.pos
  | _ => throw "expected a result"

/-- Whether the text is a program, for both. -/
def compare (w : World) (n : Names) (parser : Expr) (file src : String) : IO Bool := do
  let .ok toks := lex file src | return false
  let lean := Surface.parse file src
  let differ := fun (why : String) => throw (IO.userError s!"{file}: {why}\n{src.take 300}")
  match read w n parser toks,lean with
  | .error e,_ => differ e
  | .ok (.program a),.ok b =>
    unless reprStr a == reprStr b do discard <| differ s!"the programs differ\n{reprStr a}\n{reprStr b}"
    return true
  | .ok (.stop p),.error e =>
    -- Lean may complain earlier of something that the grammar allows.
    if ["must name the Spec","cannot have","the last part of a pair","duplicate binder","has a meaning of its own","is a name of another version"].any fun m => (e.splitOn m).length > 1 then return false
    unless e.startsWith (p.show ++ ":") do discard <| differ s!"stopped at {p.show}, but Lean says {e}"
    return false
  | .ok .refused,.error _ => return false
  | .ok (.program _),.error e => differ s!"only Lean refuses: {e}"
  | .ok (.stop p),.ok _ => differ s!"only yuta refuses, at {p.show}"
  | .ok .refused,.ok _ => differ "only yuta refuses"

/-- Programs with one token left out, doubled, or exchanged with the next. -/
def broken (toks : Array Tok) (count : Nat) : List String := Id.run do
  let text := fun (ts : List Tok) => " ".intercalate (ts.map (·.text))
  let all := toks.toList.dropLast
  let mut seed := 7
  let mut out := []
  for i in List.range count do
    seed := (seed * 1103515245 + 12345) % 2147483648
    let at_ := seed / 65536 % all.length
    let (a,b) := (all.take at_,all.drop at_)
    out := text (match i % 3,b with
      | 0,_::r => a ++ r
      | 1,x::r => a ++ x::x::r
      | _,x::y::r => a ++ y::x::r
      | _,_ => a) :: out
  return out

def run (by_ : String) : IO Unit := do
  let w ← load by_
  let names : Names := w.insts.flatMap fun i => i.ctors.map fun (c,j) => (c,i.family,j)
  let some parser := w.defs.lookup s!"{by_}.parse" <|> w.defs.lookup "Parser.parse" | throw (IO.userError "the parser is missing")
  let mut programs := 0
  for path in ← System.FilePath.walkDir "Examples" do
    unless path.extension == some "yuta" do continue
    unless ← compare w names parser path.toString (← IO.FS.readFile path) do throw (IO.userError s!"{path} is refused")
    programs := programs+1
  IO.println s!"{by_}: {programs} programs, the same as in Lean"
  let mut (good,bad) := (0,0)
  for file in ["Pairs","Words","Local","Laws","Queue/Spec","Handler","Format/Draft"] do
    let path := s!"Examples/{file}.yuta"
    for s in broken (← IO.ofExcept (lex path (← IO.FS.readFile path))) 60 do
      if ← compare w names parser path s then good := good+1 else bad := bad+1
  -- Where an arrow stands behind `==` or `match`.
  for t in ["x == a -> B","x == (a) -> B","x == (a, b) -> B","x == (a: A) -> B","x == ((a) -> B)","match (A) -> B { }",
      "((A) -> B) -> C","type (once x: A) -> B","() -> A","() -> A == A == A","(A) -> A == A == A","type A","type (A -> B)","type A -> B -> C","A -> type B -> C","type A == B -> C",
      "A == type B -> C","A == (type B -> C)","type (A, B) -> C","type ((A, B)) -> C","type type A -> B -> C","match type A -> B { }","match (type A -> B) { }","()","(x: A)","f(x): A","(f(x): A, B)","(_: A, B)","(_, B)",
      "match e { refl => t; }","match e { refl(x) => t; }","match e { (refl, a) => t; }","match e { S(refl) => t; refl => u; }","match e { M.refl => t; }","let refl = e; t"] do
    if ← compare w names parser t s!"Library L \{ law l: {t}; }" then good := good+1 else bad := bad+1
  -- A number with a module in front of it is a name.
  for t in ["fn f: B { A.0 }","fn f: B { A.0(x) }","fn f(b: B): B { match b { A.0 => 1; A.1(x) => x; } }","data D { A.0; }","fn A.0: B { x }",
      "data D { K = A.0; }","fn f: A.0 { x }","fn f(A.0: B): B { x }"] do
    if ← compare w names parser t s!"Library L \{ {t} }" then good := good+1 else bad := bad+1
  -- Versioned references are allowed, including the names of holes being filled.
  for t in ["Spec S { data B { L@2; } }", "Spec S { data B { L(x@2: T); } }",
      "Spec S { fn f[A@2](x: A): A; }", "Spec S { fn f(x@2): T; }",
      "Library M { fn f { let L(x@2) = a; x } }", "Library M { fn f { match a as e@2 { L => a; } } }",
      "Library M { use S@2; fn f: B@2 { L@2 } }", "Proof P : S@2 { law a@2 { refl } }"] do
    if ← compare w names parser t t then good := good+1 else bad := bad+1
  -- What names a module.
  for t in ["Spec S@2 {}","Spec S { fn f@2: T; }","Library l { }","Library L { use m; }","Library L { use M; }","Impl i : S { }","Impl I : s { }","Impl I : S { }",
      "Proof P : S(i) { }","Proof P : S(I) { }","Library refl { }","Library L { use M.N; }",
      "Spec (Chain, InOrder) : Queue { }","Spec (Chain, ?order) : Queue { }","Spec Chain : Queue { }",
      "Spec (I, ) : S { }","Spec (I, ? q) : S { }","Spec (I, Q) S { }","Proof P : S() { }",
      "Proof P : S for I { }","Library L { use S = I; }","Impl I : S for J { }","Library L for I { }"] do
    if ← compare w names parser t t then good := good+1 else bad := bad+1
  IO.println s!"{by_}: {good+bad} changed programs, the same, {bad} of them refused by both"

end Tests.OneParser

def main (args : List String) : IO Unit := (if args.isEmpty then ["Descent","Machine"] else args).forM Tests.OneParser.run
