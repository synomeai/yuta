import research.B61.Transfer
namespace B61
open YutaLang.Rows
open Std.Internal.Parsec Std.Internal.Parsec.String

def natural := include_str "../../Examples/Data/Nat.yuta"
def lists := include_str "../../Examples/Data/List.yuta"
def trees := include_str "../../Examples/Data/Tree.yuta"
def spec := include_str "../../Examples/B60/Spec.yuta"
def impl := include_str "../../Examples/B60/Impl.yuta"

def read (s : String) := (nodeP <* eof).run s
def find (cs : List Construction) (name : String) : Result Construction := do
  let some c := cs.find? (·.name == name) | throw "missing stage"
  return c

def checkSample (src : String) (samples : List (String × String × String × Bool)) : Result Unit := do
  let (p,cs) ← inspectProject 256 (← parseRows src)
  let env ← link cs (cs.map (·.name))
  let mut ops : Providers := []
  for c in cs do
    if let .ok op := transfer c ops then ops := (c.name,c.stage.dom,op)::ops
  for (fn,x,y,can) in samples do
    let some f := env.lookup fn | throw "unknown entry"
    let a ← read x
    let b ← read y
    unless (← f a) == b && (← read (← invoke 256 1024 p fn x)) == b do throw s!"disagreement: {fn}"
    let c ← find cs fn
    if let some (_,op) := ops.lookup fn then
      unless can do throw s!"unexpected transfer: {fn}"
      differential c op a b
    else if can then throw s!"missing transfer: {fn}"

def queue (code : String) (mutated : Bool) : Result Unit := do
  let s ← YutaLang.Laws.readSpec spec
  let f ← (YutaLang.Laws.implP s <* eof).run code
  let (p,cs) ← inspectProject 256 f
  let some op := (← link cs ["step"]).lookup "step" | throw "step"
  let mut failed := []
  for law in s.laws do
    if (← op law.lhs) != law.rhs then failed := law.name::failed
  unless s.laws.length == 12 && failed == (if mutated then ["take1"] else []) do throw "laws"
  let want := if mutated then "Taken(One0(B), C)" else "Taken(One0(C), B)"
  unless (← invoke 256 1024 p "step" "Pop(Full1(C, B))") == want do throw "wrong tag"
  if (transfer (← find cs "step") []).isOk then throw "unexpected translation"

-- Colliding terms under an enumeration encoding cannot be used as
-- nominal link keys. The current product rejects this handoff.
def collision : Result Unit := do
  let (_,xs) ← inspectProject 256 (← parseRows lists)
  let (_,ys) ← inspectProject 256 (← parseRows (lists.replace "Bit" "Flag"))
  let x ← find xs "mark"
  let y ← find ys "mark"
  if (connect x.stage y.stage).isOk then throw "nominal collision"
  unless (← transfer x []) == (← transfer y []) do throw "encoding changed"

-- A negative control: deliberately replace an earlier definition while
-- retaining a later client. Its recorded stage must not be equated with
-- a replay resolved only by names against the mixed list.
def mixed : Result Unit := do
  let (p,xs) ← inspectProject 256 (← parseRows natural)
  let (_,ys) ← inspectProject 256 (← parseRows (natural.replace "Succ(Succ(doubled))" "Succ(doubled)"))
  let replacement ← find ys "twice"
  let e ← link (xs.map fun c => if c.name == "twice" then replacement else c) ["oddNumber"]
  let some f := e.lookup "oddNumber" | throw "entry"
  let x := "Succ(Zero)"
  unless (← f (← read x)) == (← read "Succ(Succ(Zero))") do throw "mixing test"
  unless (← invoke 256 1024 p "oddNumber" x) == "Succ(Succ(Succ(Zero)))" do throw "old stage"

def test : Result Unit := do
  collision
  mixed
  checkSample natural [("twice","Succ(Zero)","Succ(Succ(Zero))",true),
    ("oddNumber","Succ(Zero)","Succ(Succ(Succ(Zero)))",true),
    ("predecessor","Succ(Zero)","Zero",true)]
  checkSample lists [("mark","Cons(Off, Nil)","Cons(On, Cons(Off, Nil))",true),
    ("swapFirst","Cons(Off, Cons(On, Nil))","Cons(On, Cons(Off, Nil))",false)]
  checkSample trees [("mirror","Node(Node(Empty, On, Empty), Off, Empty)",
    "Node(Empty, Off, Node(Empty, On, Empty))",true),
    ("mirrorBack","Node(Empty, On, Empty)","Node(Empty, On, Empty)",true),
    ("rotateRight","Node(Node(Empty, Off, Empty), On, Empty)",
    "Node(Empty, Off, Node(Empty, On, Empty))",false)]
  let (_,cs) ← inspectProject 256 (← parseRows natural)
  let e ← link cs ["oddNumber"]
  unless e.length == 1 && (e.lookup "twice").isNone do throw "private leak"
  let some f := e.lookup "oddNumber" | throw "export"
  unless (← f (← read "Zero")) == (← read "Succ(Zero)") do throw "private unavailable"
  if (link cs.reverse ["oddNumber"]).isOk then throw "order"
  queue impl false
  queue (impl.replace "Taken(One0(a), b)" "Taken(One0(b), a)") true
#guard test.isOk
end B61
