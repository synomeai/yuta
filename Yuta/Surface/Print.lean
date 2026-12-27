import Yuta.Surface.Parse

/-! Writing a program back as source. What a command makes is printed, read
again and checked as a file, so a mistake here cannot make anything pass. What
the parser gives is read back as it was (`Tests/RoundTrip.lean`), and a command
prints no file that would not be (`printed` in `Main.lean`). -/
namespace Surface
open YutaUsage (Mode)

private def usageText : Option Mode → String
  | none => ""
  | some m => ((usages.find? (·.2 == m)).map (·.1 ++ " ")).getD ""

def Pat.text : Pat → String
  | .wild _ => "_"
  | .var _ x => x
  | .ctor _ c [] => c
  | .ctor _ c xs => c ++ "(" ++ ", ".intercalate (xs.attach.map fun ⟨x,_⟩ => x.text) ++ ")"
  | .tuple _ a b => "(" ++ a.text ++ ", " ++ b.text ++ ")"

/-- Whether an expression is a small name and nothing else. -/
private def Syn.small : Syn → Bool
  | .name _ x [] => !isUpper x
  | _ => false

private def indent (n : Nat) : String := "".pushn ' ' n

mutual
/-- An expression, on lines that start `n` spaces in where it needs several. -/
partial def Syn.text (n : Nat := 0) : Syn → String
  | .known t => ref t
  | .name _ x ts => x ++ targs (ts.map (Syn.text n))
  | .call _ f xs => f.text n ++ "(" ++ ", ".intercalate (xs.map (Syn.text n)) ++ ")"
  | .same _ a b => side n a ++ " == " ++ side n b
  | .arrow _ once ps t =>
    let from_ := match ps with
      | [.mk _ none "" (some a)] => match a with
        | .arrow .. | .tuple .. => "(" ++ a.text n ++ ")"
        | _ => a.text n
      | _ => "(" ++ ", ".intercalate (ps.map (Param.text n ·)) ++ ")"
    (if once then "type " else "") ++ from_ ++ " -> " ++ t.text n
  | .tuple _ a b => "(" ++ ", ".intercalate (Param.text n a :: parts n b) ++ ")"
  | .lam _ ps b => "fn(" ++ ", ".intercalate (ps.map (Param.text n · true)) ++ ") { " ++ b.body n ++ " }"
  | .cases _ x e arms =>
    let rows := arms.map fun (p,b) => p.text ++ " => " ++ b.body (n+2) ++ ";"
    let head := "match " ++ side n x ++ (if e == "" then "" else " as " ++ e) ++ " {"
    let flat := head ++ String.join (rows.map (" " ++ ·)) ++ " }"
    if flat.length + n ≤ 96 && !flat.contains '\n' then flat else
      head ++ String.join (rows.map ("\n" ++ indent (n+2) ++ ·)) ++ "\n" ++ indent n ++ "}"
  | e@(.bind ..) | e@(.rewrite ..) => "{ " ++ e.body n ++ " }"
  | .hole _ x => "?" ++ x

/-- An expression where statements may stand in front. -/
partial def Syn.body (n : Nat := 0) : Syn → String
  | .bind _ u p t x b => "let " ++ usageText u ++ p.text ++ ((t.map (": " ++ Syn.text n ·)).getD "") ++
      " = " ++ x.text n ++ ";" ++ rest n b
  | .rewrite _ back e b => "rewrite " ++ (if back then "<- " else "") ++ e.text n ++ ";" ++ rest n b
  | e => e.text n

/-- What follows a statement, on a new line unless all of it is short. -/
partial def rest (n : Nat) (b : Syn) : String :=
  let t := b.body n
  if t.length + n ≤ 60 && !t.contains '\n' then " " ++ t else "\n" ++ indent n ++ t

partial def side (n : Nat) (e : Syn) : String := match e with
  | .same .. | .arrow .. => "(" ++ e.text n ++ ")"
  | _ => e.text n

partial def parts (n : Nat) : Syn → List String
  | .tuple _ a b => Param.text n a :: parts n b
  | e => [e.text n]

partial def targs (xs : List String) : String :=
  if xs.isEmpty then "" else "[" ++ ", ".intercalate xs ++ "]"

partial def ref : TRef → String
  | .mk k as => (k.splitOn ".").getLast! ++ targs (as.map ref)
  | .pair _ _ x y => s!"({ref x}, {ref y})"
  | .fn once _ x y =>
    let from_ := match x with | .pair .. => s!"({ref x})" | _ => ref x
    s!"({if once then "type " else ""}{from_} -> {ref y})"

/-- With a body behind it (`body`), a small name alone is the name of a
parameter, so a type like that has `_` in front. -/
partial def Param.text (n : Nat) (a : Param) (body := false) : String := match a with
  | .mk _ u x t => usageText u ++ (match x,t with
    | "",some t => (if body && t.small then "_: " else "") ++ t.text n
    | "",none => "_"
    | x,some t => x ++ ": " ++ t.text n
    | x,none => x)
end

private def params (ps : List Param) (body := false) : String :=
  if ps.isEmpty then "" else "(" ++ ", ".intercalate (ps.map (Param.text 4 · body)) ++ ")"

def Item.text : Item → String
  | .use _ x => s!"use {x};"
  | .data d =>
    let head := (if d.info then "data " else "type ") ++ d.name ++ targs d.tparams ++ params d.indices true
    match d.ctors with
    | none => head ++ ";"
    | some cs =>
      let rows := cs.map fun c => c.name ++ params c.fields ++ ((c.result.map (": " ++ Syn.text 4 ·)).getD "") ++ ((c.adds.map (s!" = {·}")).getD "") ++ ";"
      let flat := head ++ " {" ++ String.join (rows.map (" " ++ ·)) ++ " }"
      if flat.length ≤ 96 then flat else head ++ " {" ++ String.join (rows.map ("\n    " ++ ·)) ++ "\n  }"
  | .fn d =>
    let head := (if d.law then "law " else "fn ") ++ d.name ++ targs d.tparams ++ params d.params true ++
      ((d.out.map (": " ++ Syn.text 4 ·)).getD "")
    match d.body with
    | none => head ++ ";"
    | some b =>
      let b := b.body 4
      if !b.contains '\n' && head.length + b.length ≤ 90 then head ++ " { " ++ b ++ " }"
      else head ++ " {\n    " ++ b ++ "\n  }"

def Module.text (m : Module) : String :=
  let said := fun
    | .use p x => match m.picks.find? fun k => k.pos == p && k.spec == x with
      | some k => s!"use {x} = {k.impl};"
      | none => s!"use {x};"
    | i => i.text
  let role := match m.role with
    | .spec => "Spec" | .impl => "Impl" | .proof => "Proof" | .library => "Library"
  s!"{role} {m.name}" ++ ((m.of.map (" : " ++ ·)).getD "") ++ ((m.via.map (" for " ++ ·)).getD "") ++
    " {\n" ++ String.join (m.items.map fun i => "  " ++ said i ++ "\n") ++ "}\n"

/-! Changing names and holes in a whole tree. -/

mutual
/-- Apply `name` to every name, bound or free, and `hole` to every hole. -/
partial def Syn.map (name : String → String) (hole : Pos → String → Syn) (e : Syn) : Syn :=
  let go := Syn.map name hole
  let ps := (List.map (Param.map name hole) ·)
  match e with
  | .known t => .known t
  | .name p x ts => .name p (name x) (ts.map go)
  | .call p f xs => .call p (go f) (xs.map go)
  | .same p a b => .same p (go a) (go b)
  | .arrow p o xs t => .arrow p o (ps xs) (go t)
  | .tuple p a b => .tuple p (a.map name hole) (go b)
  | .lam p xs b => .lam p (ps xs) (go b)
  | .cases p x e arms => .cases p (go x) (name e) (arms.map fun (q,b) => (q.map name,go b))
  | .bind p u q t x b => .bind p u (q.map name) (t.map go) (go x) (go b)
  | .rewrite p k e b => .rewrite p k (go e) (go b)
  | .hole p x => hole p x

partial def Param.map (name : String → String) (hole : Pos → String → Syn) : Param → Param
  | .mk p u x t => .mk p u (name x) (t.map (Syn.map name hole))

partial def Pat.map (name : String → String) : Pat → Pat
  | .wild p => .wild p
  | .var p x => .var p (name x)
  | .ctor p c xs => .ctor p (name c) (xs.map (Pat.map name))
  | .tuple p a b => .tuple p (a.map name) (b.map name)
end

def Item.map (name : String → String) (hole : Pos → String → Syn := .hole) : Item → Item
  | .use p x => .use p x
  | .data d => .data {d with
      name := name d.name, tparams := d.tparams.map name, indices := d.indices.map (·.map name hole)
      ctors := d.ctors.map (·.map fun c => {c with
        name := name c.name, fields := c.fields.map (·.map name hole), result := c.result.map (·.map name hole)})}
  | .fn d => .fn {d with
      name := name d.name, tparams := d.tparams.map name, params := d.params.map (·.map name hole)
      out := d.out.map (·.map name hole), body := d.body.map (·.map name hole)}

end Surface
