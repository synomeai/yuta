import Tests.ClosedCode

/-! The lexer written in yuta (`Examples/Lexer`) must read every text as
`Surface.lex` does: the same tokens at the same places, or the same complaint.
yuta proves that its way of cutting the text is the only one its rules allow;
this checks that the rules are those of the Lean version. -/
namespace Tests.OneLexer
open Surface Yuta.Term Yuta.Term.Expr
open Machine (Value)

/-- The family and the tag of each constructor, by its name in the source. -/
abbrev Names := List (String × String × Nat)

private def make (n : Names) (c : String) (xs : List Value) : E Value := do
  let some (k,j) := n.lookup c | throw s!"no constructor {c}"
  return .node k j xs

private def title (n : Names) : Value → E (String × List Value)
  | .node k j xs => do
    let some (c,_) := n.find? (·.2 == (k,j)) | throw "unknown constructor"
    return (c,xs)
  | _ => throw "expected data"

private partial def num (n : Names) (i : Nat) : E Value := do
  if i == 0 then make n "Null" [] else
  make n (if i % 2 == 0 then "Even" else "Odd") [← num n (i/2)]

private partial def nat (n : Names) (v : Value) : E Nat := do
  match ← title n v with
  | ("Null",[]) => return 0
  | ("Even",[r]) => return 2 * (← nat n r)
  | ("Odd",[r]) => return 2 * (← nat n r) + 1
  | _ => throw "expected a number"

private def signs : List (Char × String) :=
  [('\n',"Line"),('=',"Equal"),('-',"Dash"),('<',"Less"),('>',"Greater"),('/',"Slash"),('.',"Dot")]

private def kind (c : Char) : String :=
  if c.isUpper then "Capital" else if letter c then "Letter" else if c.isDigit || "_'@".contains c then "Digit"
  else if c.isWhitespace then "Blank" else if "{}()[],;:?".contains c then "Mark" else "Strange"

private def quote (n : Names) (c : Char) : E Value := do
  match signs.lookup c with
  | some s => make n s []
  | none => make n (kind c) [← num n c.toNat]

private def text (n : Names) (s : String) : E Value := do
  s.toList.foldrM (fun c r => do make n "Put" [← quote n c,r]) (← make n "End" [])

private def char (n : Names) (v : Value) : E Char := do
  match ← title n v with
  | (s,[]) => match signs.find? (·.2 == s) with | some (c,_) => pure c | none => throw s!"unknown sign {s}"
  | (_,[k]) => return Char.ofNat (← nat n k)
  | _ => throw "expected a character"

private partial def chars (n : Names) (v : Value) : E (List Char) := do
  match ← title n v with
  | ("End",[]) => return []
  | ("Put",[c,r]) => return (← char n c) :: (← chars n r)
  | _ => throw "expected text"

/-- The tokens, or the first piece that no program may contain. -/
private partial def tokens (n : Names) (file : String) (out : Array Tok) (v : Value) : E (Err (Array Tok)) := do
  match ← title n v with
  | ("Last",[l,c]) => return .ok (out.push ⟨⟨file,← nat n l,← nat n c⟩,"",false⟩)
  | ("More",[t,r]) =>
    let ("Token",[l,c,d,w]) ← title n t | throw "expected a token"
    let p : Pos := ⟨file,← nat n l,← nat n c⟩
    let (d,w,(k,_)) := (← char n d,← chars n w,← title n d)
    -- yuta cuts a number as a word. What a number looks like is for its reader.
    let all := d::w
    let own := (all.dropWhile (· != '.')).drop 1
    if k == "Capital" && all.contains '.' && !(letter (own.headD ' ') || (own.headD ' ').isDigit) then
      return fail {p with col := p.col + (all.takeWhile (· != '.')).length} "unexpected character '.'"
    if let some why := misspelt all then return fail p why
    if k == "Capital" then if let some why := misspelt own then
      return fail {p with col := p.col + all.length - own.length} why
    if k == "Strange" || k == "Dot" || "'@".contains d || (w.isEmpty && ["Dash","Less","Greater","Slash"].contains k) then
      return fail p s!"unexpected character '{d}'"
    tokens n file (out.push ⟨p,String.ofList all,["Capital","Letter","Digit"].contains k⟩) r
  | _ => throw "expected tokens"

private def same : Err (Array Tok) → Err (Array Tok) → Bool
  | .ok a,.ok b => a.size == b.size && (a.zip b).all fun (x,y) => x.pos == y.pos && x.text == y.text && x.word == y.word
  | .error a,.error b => a == b
  | _,_ => false

def load : IO World := do
  let mut all : List Spec := []
  for f in ["Spec","Direct"] do
    let path := s!"Examples/Lexer/{f}.yuta"
    all := all ++ (← IO.ofExcept (parse path (← IO.FS.readFile path)))
  let r : Err World := build all
  return (← IO.ofExcept r).core

def compare (n : Names) (cut : Value) (file src : String) : IO Bool := do
  let made : E Bool := do
    let mine ← tokens n file #[] (← Machine.enter (Machine.evalAt limit) cut (← text n src))
    -- Lean says more of a sign that there was once.
    let lean := (lex file src).mapError (·.replace "write 'type A -> B' instead of 'A -o B'" "unexpected character '-'")
    return same mine lean
  match made with
  | .ok true => return (lex file src).isOk
  | .ok false => throw (IO.userError s!"{file}: the two lexers differ on {(repr src).pretty.take 200}")
  | .error e => throw (IO.userError s!"{file}: {e}")

/-- Short texts, most of them with signs that touch. -/
def noise (count : Nat) : List String := Id.run do
  let from_ := "ooabAB10'@_=-<>//\n\n  {:?...+é漢×".toList
  let mut seed := 7
  let mut all := []
  for i in List.range count do
    let mut s := []
    for _ in List.range (i % 13) do
      seed := (seed * 1103515245 + 12345) % 2147483648
      s := (from_[seed / 65536 % from_.length]?.getD 'o') :: s
    all := String.ofList s :: all
  return all

def run : IO Unit := do
  let w ← load
  let names : Names := w.insts.flatMap fun i => i.ctors.map fun (c,j) => (c,i.family,j)
  let some cut := w.defs.lookup "Lexer.lex" | throw (IO.userError "the lexer is missing")
  let cut ← IO.ofExcept (do ClosedCode.eval (← ClosedCode.table w.env) cut)
  let mut (files,size) := (0,0)
  for path in ← System.FilePath.walkDir "Examples" do
    unless path.extension == some "yuta" do continue
    let src ← IO.FS.readFile path
    discard <| compare names cut path.toString src
    (files,size) := (files+1,size+src.length)
  let mut (read,refused) := (0,0)
  let dots := ["A.b","A.B c","Ab1.o(","A.","A.\n","A..b","A.b.c","A.1","A._","A.'","a.b","_.b","1.b",".b","A .b","A. b","é.b","A@2.b","A.0","A.250","A.01","A.1a","A.0.1","A'.0"]
  for s in dots ++ noise 5000 do
    if ← compare names cut "noise" s then read := read+1 else refused := refused+1
  IO.println s!"{files} files, {size} characters: the lexer in yuta and the one in Lean agree"
  IO.println s!"{read+refused} short texts: the same, {refused} of them refused at the same place"

end Tests.OneLexer

def main : IO Unit := Tests.OneLexer.run
