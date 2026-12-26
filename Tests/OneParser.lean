import Surface.Link

/-! The parser written in yuta (`Examples/One/Parser`) must build the trees that
`Surface.parse` builds. yuta proves, for every grammar, that the parser returns
only trees of the grammar and finds each of them; this checks that the grammar
written in yuta is the one of the Lean version. -/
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
   (";","Semi"),(":","Colon"),("=","Equal"),("==","Same"),("=>","Arm"),("->","Arrow"),("-o","Arrow"),("<-","Back"),
   ("data","Data"),("type","Data"),("fn","Fn"),("law","Law"),("use","Use"),("match","Match"),("as","As"),("let","Let"),
   ("rewrite","Rewrite"),("Spec","Role"),("Impl","Role"),("Proof","Role"),("Library","Role"),("for","For")] ++
  usages.map fun (x,_) => (x,"Usage")

private def kind (t : Tok) (after : Tok) : String :=
  if t.text == "?" then
    if after.word && after.pos.line == t.pos.line && after.pos.col == t.pos.col+1 then "AskNear" else "Ask"
  else match signs.lookup t.text with
    | some k => k
    | none => if t.text == "_" then "Under" else if isUpper t.text then "Big" else "Small"

/-! Trees of the grammar, as the parser returns them. -/

inductive Tree where
  | leaf (t : Tok)
  | node (ts : List Tree)
  deriving Inhabited

private partial def trees (n : Names) (ts : Array Tok) (v : Value) : E (List Tree) := do
  match ← title n v with
  | ("Done",[]) => return []
  | ("Leaf",[t,r]) =>
    let ("Token",[_,i]) ← title n t | throw "expected a token"
    return .leaf (ts[← index n i]?.getD default) :: (← trees n ts r)
  | ("Node",[c,r]) => return .node (← trees n ts c) :: (← trees n ts r)
  | _ => throw "expected trees"

/-- The tree that the Lean parser makes of them. What it refuses beyond the
grammar is refused here: empty parentheses, small and capital letters, and a
name introduced twice in one list or one pattern. -/
private def bad : Err α := .error "refused"

private def distinct (xs : List String) : Err Unit :=
  let xs := xs.filter (· != "")
  if xs.eraseDups.length == xs.length then return else bad

private def bound (q : Pat) : List String := match q with
  | .wild _ => []
  | .var _ x => [x]
  | .ctor _ _ qs => (qs.attach.map fun ⟨q,_⟩ => bound q).flatten
  | .tuple _ a b => bound a ++ bound b

private def lone : Param → String
  | .mk _ _ "" (some (.name _ x [])) => x
  | .mk _ _ x _ => x

private def mode (t : Tree) : Err (Option Mode) :=
  match t with
  | .node [] => return none
  | .node [.leaf t] => return usages.lookup t.text
  | _ => bad

private partial def many (item : Tree → Err α) : List Tree → Err (List α)
  | [.leaf _] => return []
  | [x,.node (.leaf _ :: [])] => return [← item x]
  | [x,.node [.leaf _,.node r]] => return (← item x) :: (← many item r)
  | _ => bad

private def name : Tree → Err String | .leaf t => return t.text | _ => bad

private partial def pattern : Tree → Err Pat
  | .node [.leaf p,.node ps] => do
    if p.text == "(" then
      let rec nest : List Pat → Err Pat
        | [] => bad
        | [a] => return a
        | a::r => return .tuple p.pos a (← nest r)
      return ← nest (← many pattern ps)
    match ps with
    | [] => return .ctor p.pos p.text []
    | [.leaf _,.node xs] => return .ctor p.pos p.text (← many pattern xs)
    | _ => bad
  | .node [.leaf x] => return if x.text == "_" then .wild x.pos else .var x.pos x.text
  | _ => bad

mutual
private partial def expr : Tree → Err Syn
  | .node [a,.node s,.node r] => do
    let a ← sum a
    let a ← match s with
      | [] => pure a
      | [.leaf e,b] => return ← arrow (.same e.pos a (← sum b)) r
      | _ => bad
    arrow a r
  | _ => bad

private partial def arrow (a : Syn) : List Tree → Err Syn
  | [] => return a
  | [.leaf t,b] => return .arrow t.pos (t.text == "-o") [.mk a.pos none "" (some a)] (← expr b)
  | _ => bad

private partial def sum : Tree → Err Syn
  | .node [.leaf t,x,.node e,.leaf _,.node r] => do
    let e ← match e with | [_,.leaf e] => pure e.text | _ => pure ""
    let r ← arms r
    r.forM fun (q,_) => distinct (e :: bound q)
    return .cases t.pos (← sum x) e r
  | .node [b@(.node _)] => block b
  | .node [.leaf t,.leaf _,.node ps,b] => do
    let ps ← many param ps
    distinct (ps.map lone)
    return .lam t.pos ps (← block b)
  | .node [.leaf p] => return .hole p.pos ""
  | .node [.leaf p,.leaf x] => return .hole p.pos x.text
  | .node [.leaf t,.node ps,.node r] => do
    if t.text == "(" then
      let ps ← many param ps
      match r with
      | [.leaf a,b] =>
        distinct (ps.map (·.name))
        return .arrow t.pos (a.text == "-o") ps (← expr b)
      | _ =>
        let rec nest : List Param → Err Syn
          | [.mk _ none "" (some a)] => return a
          | a::ps => return .tuple t.pos a (← nest ps)
          | [] => bad
        return ← nest ps
    let ts ← match ps with | [] => pure [] | [_,.node ts] => many expr ts | _ => bad
    calls (.name t.pos t.text ts) r
  | _ => bad

private partial def calls (f : Syn) : List Tree → Err Syn
  | [] => return f
  | [.leaf q,.node xs,.node r] => do calls (.call q.pos f (← many expr xs)) r
  | _ => bad

private partial def param : Tree → Err Param
  | .node xs => do
    let (u,b) ← match xs with
      | [.leaf u,.node b] => pure (some u,b)
      | [.node b] => pure (none,b)
      | _ => bad
    let m := u.bind fun u => usages.lookup u.text
    match b with
    | [.leaf x,_,t] => return .mk x.pos m x.text (some (← expr t))
    | [t] =>
      let t' ← expr t
      return .mk (start t).pos m "" (some t')
    | _ => bad
  | _ => bad

private partial def start : Tree → Tok
  | .leaf t => t
  | .node ts => (ts.head?.map start).getD default

private partial def arms : List Tree → Err (List (Pat × Syn))
  | [.leaf _] => return []
  | [q,_,b,_,.node r] => return (← pattern q,← body b) :: (← arms r)
  | _ => bad

private partial def block : Tree → Err Syn
  | .node [_,b,_] => body b
  | _ => bad

private partial def body : Tree → Err Syn
  | .node [.leaf t,u,q,.node ty,_,x,_,b] => do
    let ty ← match ty with | [_,t] => some <$> expr t | _ => pure none
    let q ← pattern q
    distinct (bound q)
    return .bind t.pos (← mode u) q ty (← expr x) (← body b)
  | .node [.leaf t,.node back,e,_,b] => return .rewrite t.pos (!back.isEmpty) (← expr e) (← body b)
  | .node [e] => expr e
  | _ => bad
end

private def declared (t : Tree) : Err Param := do
  let .mk p u x t ← param t
  match x,t with
  | "",some (.name _ y []) => if isUpper y then return .mk p u x t else return .mk p u y none
  | _,_ => return .mk p u x t

private def may (item : Tree → Err α) : Tree → Err (List α)
  | .node [_,.node r] => many item r
  | .node [] => return []
  | _ => bad

/-- A list that introduces its names together. -/
private def together (item : Tree → Err α) (name : α → String) (t : Tree) : Err (List α) := do
  let xs ← may item t
  distinct (xs.map name)
  return xs

private def out : Tree → Err (Option Syn)
  | .node [] => return none
  | .node [_,t] => some <$> expr t
  | _ => bad

private partial def ctors : List Tree → Err (List Ctor)
  | [.leaf _] => return []
  | [.leaf x,ps,t,.node a,_,.node r] => do
    -- The grammar reads any big name after `=`. Only a number has a meaning there.
    let adds ← match a with
      | [_,.leaf n] => if isNumeral n.text && !isNumeral x.text then pure n.text.toNat? else bad
      | _ => pure none
    return ⟨x.pos,x.text,← together param (·.name) ps,← out t,adds⟩ :: (← ctors r)
  | _ => bad

private def item : Tree → Err Item
  | .node [_,.leaf x,.leaf _] => return .use x.pos x.text
  | .node [.leaf t,.leaf x,ts,ps,.node b] => do
    let cs ← match b with | [_,.node r] => some <$> ctors r | _ => pure none
    return .data ⟨x.pos,x.text,t.text == "data",← together name id ts,← together declared (·.name) ps,cs⟩
  | .node [.leaf t,.leaf x,ts,ps,o,.node b] => do
    let b ← match b with | [b@(.node _)] => some <$> block b | _ => pure none
    return .fn ⟨x.pos,x.text,t.text == "law",← together name id ts,← together declared (·.name) ps,← out o,b⟩
  | _ => bad

private partial def items : List Tree → Err (List Item)
  | [.leaf _] => return []
  | [x,.node r] => return (← item x) :: (← items r)
  | _ => bad

private partial def modules : Tree → Err (List Module)
  | .node [] => return []
  | .node [.leaf t,.leaf x,.node o,.node v,_,.node is,r] => do
    let role := (([("Spec",.spec),("Impl",.impl),("Proof",.proof)] : List (String × Role)).lookup t.text).getD .library
    let last := fun (ts : List Tree) => match ts with | [_,.leaf x] => some x.text | _ => none
    if (role == .impl || role == .proof) && o.isEmpty then bad
    return ⟨t.pos,role,x.text,last o,last v,← items is⟩ :: (← modules r)
  | _ => bad

/-- The parser with the grammar of yuta. Its laws are checked by `yuta`. -/
def load : IO World := do
  let mut all : List Module := []
  for f in ["Grammar","Yuta","Spec","Direct"] do
    let path := s!"Examples/One/Parser/{f}.yuta"
    all := all ++ (← IO.ofExcept (Surface.parse path (← IO.FS.readFile path)))
  let r : Err Built := build (all.map fun m => {m with items := m.items.filter fun
    | .fn f => !f.law
    | _ => true})
  return (← IO.ofExcept r).world

inductive Answer where
  | trees (ms : List Module)
  /-- Where the text stops following the grammar. -/
  | stop (p : Pos)
  | refused

def read (w : World) (n : Names) (parser : Expr) (toks : Array Tok) : E Answer := do
  let ts ← (toks.toList.dropLast.zipIdx).foldrM (fun (t,i) r => do
    make n "Next" [← make n "Token" [← make n (kind t (toks[i+1]?.getD default)) [],← place n i],r]) (← make n "End" [])
  let mut fuel ← make n "Zero" []
  for _ in List.range (10*toks.size+20) do fuel ← make n "Suc" [fuel]
  let goal ← make n "Then" [← make n "Read" [← make n "File" []],← make n "None" []]
  match ← title n (← Machine.load w.env [] (.app (.app (.app parser fuel) goal) ts)) with
  | ("Good",[t,_]) =>
    let [t] ← trees n toks t | throw "expected one tree"
    return match modules t with | .ok ms => .trees ms | .error _ => .refused
  | ("Bad",[r]) =>
    match ← title n r with
    | ("Next",[t,_]) =>
      let ("Token",[_,i]) ← title n t | throw "expected a token"
      return .stop (toks[← index n i]?.getD default).pos
    | _ => return .stop toks.back!.pos
  | _ => throw "the number was too small"

/-- Whether the text is a program, for both. -/
def compare (w : World) (n : Names) (parser : Expr) (file src : String) : IO Bool := do
  let .ok toks := lex file src | return false
  let lean := Surface.parse file src
  let differ := fun (why : String) => throw (IO.userError s!"{file}: {why}\n{src.take 300}")
  match read w n parser toks,lean with
  | .error e,_ => differ e
  | .ok (.trees a),.ok b =>
    unless reprStr a == reprStr b do discard <| differ s!"the trees differ\n{reprStr a}\n{reprStr b}"
    return true
  | .ok (.stop p),.error e =>
    -- Lean may complain earlier of something that the grammar allows.
    if ["must name the Spec","empty parentheses","duplicate binder"].any fun m => (e.splitOn m).length > 1 then return false
    unless e.startsWith (p.show ++ ":") do discard <| differ s!"stopped at {p.show}, but Lean says {e}"
    return false
  | .ok .refused,.error _ => return false
  | .ok (.trees _),.error e => differ s!"only Lean refuses: {e}"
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

def run : IO Unit := do
  let w ← load
  let names : Names := w.insts.flatMap fun i => i.ctors.map fun (c,j) => (c,i.family,j)
  let some parser := w.defs.lookup "Direct.parse" <|> w.defs.lookup "Parser.parse" | throw (IO.userError "the parser is missing")
  let mut programs := 0
  let mut other := 0
  for path in ← System.FilePath.walkDir "Examples" do
    unless path.extension == some "yuta" do continue
    if ← compare w names parser path.toString (← IO.FS.readFile path) then programs := programs+1 else other := other+1
  IO.println s!"{programs} programs and {other} files of the earlier language: the parser in yuta and the one in Lean agree"
  let mut (good,bad) := (0,0)
  for file in ["Pairs","Words","Local","Laws","Queue/Spec","Handler","Format/Draft"] do
    let path := s!"Examples/One/{file}.yuta"
    for s in broken (← IO.ofExcept (lex path (← IO.FS.readFile path))) 60 do
      if ← compare w names parser path s then good := good+1 else bad := bad+1
  IO.println s!"{good+bad} changed programs: the same, {bad} of them refused by both"

end Tests.OneParser

def main : IO Unit := Tests.OneParser.run
