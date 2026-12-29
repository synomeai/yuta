import Yuta.Surface.Syntax

namespace Surface
open YutaUsage (Mode)

abbrev Err := Except String

def fail (p : Pos) (msg : String) : Err α := .error s!"{p.show}: {msg}"

structure Tok where
  pos : Pos
  text : String
  word : Bool := false
  deriving Inhabited, Repr

private def symbols := ["==","=>","->","<-"]

/-- Letters of names: Latin, small Greek, kana, Han and Hangul. Signs and
combining marks are left out, since equal looking names would differ. -/
def letter (c : Char) : Bool :=
  let within := fun (a b : Nat) => a ≤ c.toNat && c.toNat ≤ b
  c.isAlpha || (within 0xC0 0x24F && c != '×' && c != '÷') || within 0x3B1 0x3C9 ||
    within 0x3041 0x3096 || within 0x30A1 0x30FA || c == 'ー' || c == '々' ||
    within 0x4E00 0x9FFF || within 0xAC00 0xD7A3

/-- What may follow the first letter of a name. The number of a version stands
after `@`, and `sideBySide` alone makes such names. -/
def inName (c : Char) : Bool := letter c || c.isDigit || c == '_' || c == '\'' || c == '@'

/-- Why a word that starts with a digit is no number. -/
def misspelt (w : List Char) : Option String :=
  if !(w.headD 'a').isDigit then none
  else if !w.all (·.isDigit) then some s!"{String.ofList w} is neither a number nor a name"
  else if w.length > 1 && w.head? == some '0' then some s!"write {(String.ofList w).toNat?.getD 0} without zeros in front"
  else none

partial def lex (file src : String) : Err (Array Tok) :=
  go src.toList {file, line := 1, col := 1} #[]
where
  go : List Char → Pos → Array Tok → Err (Array Tok)
    | [],p,out => .ok (out.push ⟨p,"",false⟩)
    | '\n'::cs,p,out => go cs {p with line := p.line+1, col := 1} out
    | '/'::'/'::cs,p,out => go (cs.dropWhile (· != '\n')) p out
    | c::cs,p,out =>
      if c.isWhitespace then go cs {p with col := p.col+1} out
      else if letter c || c == '_' then
        let one := fun (cs : List Char) => cs.takeWhile inName
        let w := one (c::cs)
        -- `Talk.next`, `Talk.0`: a name of the module in front of the dot.
        let own := match (c::cs).drop w.length with
          | '.'::d::rest => if c.isUpper && (letter d || d.isDigit) then one (d::rest) else []
          | _ => []
        if let some why := misspelt own then fail {p with col := p.col+w.length+1} why else
        let w := if own.isEmpty then w else w ++ '.'::own
        go ((c::cs).drop w.length) {p with col := p.col+w.length} (out.push ⟨p,String.ofList w,true⟩)
      else if c.isDigit then
        let w := (c::cs).takeWhile inName
        if let some why := misspelt w then fail p why else
        go ((c::cs).drop w.length) {p with col := p.col+w.length} (out.push ⟨p,String.ofList w,true⟩)
      else match cs with
        | d::rest =>
          let two := String.ofList [c,d]
          if symbols.contains two then go rest {p with col := p.col+2} (out.push ⟨p,two,false⟩)
          else one c cs p out
        | [] => one c cs p out
  one (c : Char) (cs : List Char) (p : Pos) (out : Array Tok) : Err (Array Tok) :=
    if "{}()[],;:=?".contains c then go cs {p with col := p.col+1} (out.push ⟨p,c.toString,false⟩)
    else fail p s!"unexpected character '{c}'"

abbrev P := StateT (Array Tok × Nat) Err

private def peekAt (k : Nat) : P Tok := do
  let (ts,i) ← get
  return ts[i+k]?.getD ts.back!
private def peek : P Tok := peekAt 0
private def next : P Tok := do
  let t ← peek
  modify fun (ts,i) => (ts,i+1)
  return t
private def is (s : String) : P Bool := return (← peek).text == s
private def eat (s : String) : P Bool := do
  if ← is s then discard next; return true
  return false
private def describe (t : Tok) := if t.text == "" then "the end of the file" else s!"'{t.text}'"
private def want (s : String) : P Unit := do
  unless ← eat s do
    let t ← peek
    fail t.pos s!"expected '{s}' before {describe t}"

def usages : List (String × Mode) := [("once",.pass .linear),("reuse",.pass .reuse),
  ("index",.index),("erase",.pass .erased),("ghost",.pass .ghostReuse)]

private def keywords := ["data","type","fn","law","use","match","as","let","rewrite","Spec","Impl",
  "Proof","Library"] ++ usages.map Prod.fst

/-- Whether an `@` stands only in front of the 2 of a second version, once in a name. -/
def versioned (x : String) : Bool := (x.splitOn ".").all fun w => match w.splitOn "@" with
  | [_] => true
  | [n,v] => n != "" && v == "2"
  | _ => false

/-- A name, with or without its module in front. -/
private def reference (blank := false) : P (Pos × String) := do
  let t ← next
  unless versioned t.text do fail t.pos s!"{t.text} is no name; only @2 can follow a name, for the second of two versions"
  unless t.word && !keywords.contains t.text && !isNumeral t.text do fail t.pos s!"expected a name before {describe t}"
  if t.text == "_" && !blank then fail t.pos "_ stands for no name; write a name here"
  return (t.pos,t.text)

private def ident (blank := false) : P (Pos × String) := do
  let (p,x) ← reference blank
  if x.contains '.' then fail p s!"{x} is a name of another module; write a name without a dot here"
  return (p,x)

/-- A name or a number. -/
private def nameOrNumeral (blank := false) : P (Pos × String) := do
  let t ← peek
  if t.word && isNumeral t.text then discard next; return (t.pos,t.text)
  reference blank

/-- Names with a meaning of their own in expressions. Nothing else can have them. -/
def builtin := ["refl"]

private def notBuiltin (p : Pos) (x : String) : P Unit := do
  if builtin.contains x then fail p s!"{x} has a meaning of its own; choose another name"

private def noVersion (p : Pos) (x : String) : Err Unit := do
  if x.contains '@' then fail p s!"{x} is a name of another version; write a new name without @ here"

/-- A name that is introduced here. -/
private def newName (blank := false) : P (Pos × String) := do
  let (p,x) ← ident blank
  notBuiltin p x
  noVersion p x
  return (p,x)

/-- A capital letter or a digit in front says type or constructor, so no variable
can hide one. A number is read as constructors, which it does not name. -/
private def small (p : Pos) (x : String) : P Unit := do
  if !x.isEmpty && isUpper x then fail p s!"variable {x} must start with a small letter"

/-- A new variable. Without a name, which is written `_`, it is empty. -/
private def variable_ : P (Pos × String) := do
  let (p,x) ← newName true
  small p x
  return (p,if x == "_" then "" else x)

private partial def sepBy (close : String) (item : P α) : P (List α) := do
  -- Neither an empty list nor a comma at the end says anything.
  let t ← peek
  if t.text == close then fail t.pos s!"nothing stands before '{close}'; leave out an empty list and a ',' at the end"
  let x ← item
  if ← eat close then return [x]
  want ","
  return x :: (← sepBy close item)

/-- Only names introduced together compete. Outer scopes and other arms
are independent. Anonymous types and `_` have no name. -/
private def distinctBinders (sites : List (Pos × String)) : P Unit := do
  let mut seen : List (String × Pos) := []
  for (p,x) in sites do
    if x.isEmpty then continue
    if let some first := seen.lookup x then
      fail p s!"duplicate binder {x}, first bound at {first.show}"
    seen := (x,p) :: seen

private def checkParams (ps : List Param) : P Unit := do
  -- A name without a type was read as a type.
  for a in ps do
    notBuiltin a.pos a.name
    noVersion a.pos a.name
    small a.pos a.name
    if a.name.contains '.' then fail a.pos s!"{a.name} is a name of another module; write a name without a dot here"
  distinctBinders (ps.map fun a => (a.pos,a.name))

/-- Where a parameter without a name is a type, `_` is none. -/
private def typed (ps : List Param) : P Unit := do
  for a in ps do if a.ty.isNone then fail a.pos "_ stands for no name; write a type here"

private partial def pattern : P Pat := do
  if ← is "(" then
    let p := (← next).pos
    let rec nest : List Pat → P Pat
      | [] => fail p "the last part of a pair has no name and no usage"
      | [a] => return a
      | a::ps => return .tuple p a (← nest ps)
    return ← nest (← sepBy ")" pattern)
  let (p,x) ← nameOrNumeral true
  if x == "_" then return .wild p
  -- The one case of an equation.
  if x == "refl" then return .ctor p x []
  unless isUpper x do
    notBuiltin p x
    noVersion p x
    if x.contains '.' then fail p s!"{x} is not a constructor"
    return .var p x
  let args ← if ← eat "(" then sepBy ")" pattern else pure []
  return .ctor p x args

/-- A name with a small letter in front, right after the question mark at `p`. -/
private def holeName (p : Pos) (why : String) : P String := do
  let t ← peek
  unless t.word && t.pos.line == p.line && t.pos.col == p.col+1 do fail p why
  let (q,x) ← ident
  unless !isUpper x && !builtin.contains x do fail q why
  noVersion q x
  return x

private def usage : P (Option Mode) := do
  match usages.lookup (← peek).text with
  | some m => discard next; return some m
  | none => return none

mutual
/-- `==` binds tighter than an arrow, with or without parentheses: `x == (a) -> B`
is `(x == a) -> B`. So a list of parameters stands only in front of all. `type` in front of an arrow says that the function is a resource: it is
called once, and may hold others. -/
partial def expr : P Syn := do
  let once ← eat "type"
  let t ← peek
  let a ← if t.text != "(" then sum else
    let ps ← parens
    if ← eat "->" then
      checkParams ps
      return .arrow t.pos once ps (← expr)
    grouped t.pos ps
  let e ← peek
  let a ← if ← eat "==" then pure (.same e.pos a (← sum)) else pure a
  let t ← peek
  if once then want "->" else unless ← eat "->" do return a
  return .arrow t.pos once [.mk a.pos none "" (some a)] (← expr)

partial def sum : P Syn := do
  let t ← peek
  match t.text with
  | "match" =>
    discard next
    let x ← sum
    let eq ← if ← eat "as" then do
        let (p,e) ← variable_
        if e.isEmpty then fail p "'as _' names nothing; leave it out"
        pure (some (p,e))
      else pure none
    want "{"
    return .cases t.pos x (eq.map Prod.snd |>.getD "") (← arms eq)
  | "{" => block
  | "fn" =>
    discard next
    want "("
    let ps ← sepBy ")" (param true)
    checkParams ps
    return .lam t.pos ps (← block)
  | "(" => grouped t.pos (← parens)
  | "?" =>
    let p := (← next).pos
    let t ← peek
    let near := t.word && t.pos.line == p.line && t.pos.col == p.col+1
    return .hole p (← if near then holeName p "a hole is named like a variable, as in '?rest'" else pure "")
  | _ =>
    let (p,x) ← nameOrNumeral
    let ts ← if ← eat "[" then sepBy "]" expr else pure []
    let mut f := Syn.name p x ts
    while (← is "(") do
      let q := (← next).pos
      f := .call q f (← sepBy ")" expr)
    return f

/-- What stands between parentheses. Before an arrow it is a parameter list. -/
partial def parens : P (List Param) := do
  discard next
  let ps ← sepBy ")" (param false)
  typed ps
  return ps

/-- `(a, b)` is a pair or a pair type, by the type expected of it. -/
partial def grouped (p : Pos) : List Param → P Syn
  | [.mk _ none "" (some a)] => return a
  | a::(ps@(_::_)) => return .tuple p a (← grouped p ps)
  | _ => fail p "the last part of a pair has no name and no usage"

/-- **The name of a parameter, read here and nowhere else.** With a colon the
name is in front of it. Without one, a lone small name is the parameter where a
body follows (`body`), and anything else is its type. Such a parameter has no
name: one is never made from the type. -/
partial def param (body := false) : P Param := do
  let u ← usage
  let p := (← peek).pos
  if (← peek).word && (← peekAt 1).text == ":" then
    let (_,x) ← variable_
    want ":"
    return .mk p u x (some (← expr))
  if ← eat "_" then return .mk p u "" none
  let e ← expr
  if body then if let .name _ x [] := e then if !isUpper x then return .mk p u x none
  return .mk p u "" (some e)

partial def arms (eq : Option (Pos × String)) : P (List (Pat × Syn)) := do
  if ← eat "}" then return []
  let q ← pattern
  distinctBinders (eq.toList ++ q.bindingSites)
  want "=>"
  let b ← body
  unless ← is "}" do want ";"
  return (q,b) :: (← arms eq)

partial def block : P Syn := do
  want "{"
  let b ← body
  want "}"
  return b

partial def body : P Syn := do
  let t ← peek
  match t.text with
  | "let" =>
    discard next
    let u ← usage
    let q ← pattern
    if u.isSome && !(q matches .var .. | .wild _) then
      fail q.pos "'let' says how one name is used; the parts of a pattern are used as their type says"
    distinctBinders q.bindingSites
    let ty ← if ← eat ":" then some <$> expr else pure none
    want "="
    let x ← expr
    want ";"
    return .bind t.pos u q ty x (← body)
  | "rewrite" =>
    discard next
    let back ← eat "<-"
    let e ← expr
    want ";"
    return .rewrite t.pos back e (← body)
  | _ => expr
end

private def tparams : P (List String) := do
  unless ← eat "[" do return []
  let sites ← sepBy "]" newName
  for (p,x) in sites do unless isUpper x do fail p s!"type parameter {x} must start with a capital letter"
  distinctBinders sites
  return sites.map Prod.snd

private partial def ctors : P (List Ctor) := do
  if ← eat "}" then return []
  let (p,x) ← nameOrNumeral
  if x.contains '.' then fail p s!"{x} is a name of another module; write a name without a dot here"
  unless isUpper x do fail p s!"constructor {x} must start with a capital letter"
  noVersion p x
  let fields ← if ← eat "(" then sepBy ")" (param false) else pure []
  typed fields
  checkParams fields
  let result ← if ← eat ":" then some <$> expr else pure none
  let adds ← if ← eat "=" then
      let t ← next
      let some n := if isNumeral t.text then t.text.toNat? else none | fail t.pos "expected a number"
      if isNumeral x then fail p s!"the name {x} is already its number"
      pure (some n)
    else pure none
  want ";"
  return ⟨p,x,fields,result,adds⟩ :: (← ctors)

/-- A module, where it is declared and where it is named. No other name of a
declaration can stand in front of a dot. -/
private def moduleName : P String := do
  let (p,x) ← ident
  unless isUpper x do fail p s!"module {x} must start with a capital letter"
  return x

private def item : P Item := do
  let t ← next
  match t.text with
  | "use" => let p := (← peek).pos; let x ← moduleName; want ";"; return .use p x
  | "data" | "type" =>
    let (p,x) ← ident
    unless isUpper x do fail p s!"type {x} must start with a capital letter"
    let ts ← tparams
    let ix ← if ← eat "(" then sepBy ")" (param true) else pure []
    checkParams ix
    for a in ix do if a.usage.isSome then fail a.pos s!"an index of {x} stands only in types; write it without how it is used"
    let cs ← if ← eat ";" then pure none else want "{"; some <$> ctors
    return .data ⟨p,x,t.text == "data",ts,ix,cs⟩
  | "fn" | "law" =>
    let (p,x) ← ident
    notBuiltin p x
    if isUpper x then fail p s!"function {x} must start with a small letter"
    let ts ← tparams
    let ps ← if ← eat "(" then sepBy ")" (param true) else pure []
    checkParams ps
    let out ← if ← eat ":" then some <$> expr else pure none
    let b ← if ← eat ";" then pure none else some <$> block
    return .fn ⟨p,x,t.text == "law",ts,ps,out,b⟩
  | _ => fail t.pos s!"expected data, type, fn, law or use before {describe t}"

private partial def items : P (List Item) := do
  if ← eat "}" then return []
  let x ← item
  return x :: (← items)

private def evidence : P String := do
  let t ← peek
  unless ← eat "?" do return ← moduleName
  return "?" ++ (← holeName t.pos "expected a proof hole such as '?order'")

private def moduleP : P Module := do
  let t ← next
  let role ← match t.text with
    | "Spec" => pure Role.spec
    | "Impl" => pure .impl
    | "Proof" => pure .proof
    | "Library" => fail t.pos "Library was removed; write a Spec, put implementations in an Impl and proofs in a Proof"
    | _ => fail t.pos s!"expected Spec, Impl or Proof before {describe t}"
  let (x,adoption) ← if role == .spec && (← is "(") then do
      let p ← next
      let impl ← moduleName
      want ","
      let proof ← evidence
      want ")"
      want ":"
      pure (← moduleName, some (⟨p.pos,impl,some proof⟩ : Adoption))
    else do
      let p := (← peek).pos
      let x ← moduleName
      if role == .spec && (← is ":") then
        discard next
        pure (← moduleName,some ⟨p,x,none⟩)
      else pure (x,none)
  let fills := role == .impl || role == .proof
  let named := fun (may : Bool) (word : String) => do
    unless ← is word do return none
    unless may do fail t.pos s!"{t.text} {x} cannot have '{word}'"
    discard next
    some <$> moduleName
  let of ← named fills ":"
  let via ← if role == .proof && (← is "(") then do
      discard next
      let i ← moduleName
      want ")"
      pure (some i)
    else pure none
  if fills && of.isNone then
    fail t.pos s!"{t.text} {x} must name the Spec it fills, as in '{t.text} {x} : Name'"
  want "{"
  return ⟨t.pos,role,x,of,via,← items,adoption⟩

private partial def modules : P (List Module) := do
  if (← peek).text == "" then return []
  let m ← moduleP
  return m :: (← modules)

/-- Read what was printed. It may be a version. -/
def reparse (file src : String) : Err (List Module) := do
  (·.1) <$> modules.run (← lex file src,0)

/-- Read what somebody wrote. Only what fills a Spec of the second version has
the names of its holes. -/
def parse (file src : String) : Err (List Module) := do
  let ms ← reparse file src
  for m in ms do
    noVersion m.pos m.name
    unless m.of.any (·.contains '@') do
      for i in m.items do unless i matches .use .. do noVersion i.pos i.name
  return ms

def parseTerm (src : String) : Err Syn := do
  let (e,ts,i) ← expr.run (← lex "input" src,0)
  let t := ts[i]?.getD ts.back!
  unless t.text == "" do fail t.pos s!"unexpected {describe t}"
  return e

end Surface
