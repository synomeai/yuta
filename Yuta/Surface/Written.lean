import Yuta.Surface.World
import Yuta.Surface.Resolve

/-! Short forms, written out. `Word.B(x)` is `B(x)` at a type of `Word`. `S` alone stands for `fn(x) { S(x) }`, `Cons(a)`
for `fn(r) { Cons(a, r) }`, and `250` for the constructors of a number. Which one
is meant depends on the type, so the elaborator records it. From here on the
program is read as if it had been written in full, and neither the meaning of a
program nor the kernel knows of short forms. What was recorded is not trusted:
only the shape of a function can be recorded, and a number is counted again from
the declarations as written. -/
namespace Surface

/-- Names for the fields that are still missing. No source can write them. -/
def missingNames (n : Nat) : List String := (List.range n).map fun i => s!"field {i+1}"

/-- `c(xs)` with `n` fields missing. -/
def restOf (p : Pos) (c : Syn) (xs : List Syn) (n : Nat) : Syn :=
  if n == 0 then if xs.isEmpty then c else .call p c xs else
  let ys := missingNames n
  .lam p (ys.map (.mk p none · none)) (.call p c (xs ++ ys.map fun y => .name p y []))

def patternOf : Syn → Option Pat
  | .name p c [] => some (.ctor p c [])
  | .call _ (.name p c []) xs => return .ctor p c (← xs.attach.mapM fun ⟨x,_⟩ => patternOf x)
  | _ => none

/-- The name of a type without arguments. -/
private def Syn.head : Syn → Option String
  | .name _ x [] => some x
  | _ => none

local instance : Monad List where
  pure x := [x]
  bind xs f := xs.flatMap f

/-- How many values a type without type arguments has, from the declarations
alone: nothing if it goes on without an end. Modules that do not see each other
can declare the same name, so there can be several answers. -/
partial def sizesOf (types : List DataDecl) (above : List String) (x : String) : List Nat :=
  if above.contains x then [] else (types.filter (·.name == x)).flatMap (fun d =>
    (d.ctors.getD []).foldl (fun all c => do
      let n ← all
      let m ← c.fields.foldl (fun all f => do return (← all) * (← ((f.ty.bind Syn.head).map (sizesOf types (x::above))).getD [])) [1]
      return n+m) [0]) |>.eraseDups

/-- The numbers that `t` can be, read from the declarations alone. -/
partial def numbersOf (types : List DataDecl) : Syn → List Nat
  | .name _ c [] => of c []
  | .call _ (.name _ c []) xs => of c xs
  | _ => []
where
  of (c : String) (xs : List Syn) : List Nat := List.eraseDups do
    let k ← types.flatMap fun d => (d.ctors.getD []).filter fun k => k.name == c && k.fields.length == xs.length
    -- What the first field is worth does not ask for how many values it has.
    let n ← (xs.zip k.fields).zipIdx.foldl (fun all ((x,f),i) => do
      return (← all) * (← if i == 0 then [1] else ((f.ty.bind Syn.head).map (sizesOf types [])).getD []) + (← numbersOf types x)) [0]
    return (← k.least.toList) + n

/-- Whether `t` is the number `n`. -/
def counts (all : List Module) (n : Nat) (t : Syn) : Bool :=
  (numbersOf (all.flatMap fun m => m.items.filterMap fun | .data d => some d | _ => none) t).contains n

mutual
partial def Syn.written (short : Pos → Option Short) (e : Syn) : Syn :=
  let go := Syn.written short
  let ps := List.map (Param.written short)
  let made := fun (p q : Pos) (c : String) (ts xs : List Syn) =>
    let xs := xs.map go
    match if isUpper c then short q else none with
    | some (.function n) => restOf p (.name q (lastName c) ts) xs n
    | some (.number t) => if xs.isEmpty then t else e
    | none => if e matches .name .. then .name q c ts else .call p (.name q c ts) xs
  match e with
  | .known t => .known t
  | .name p c ts => made p p c (ts.map go) []
  | .call p (.name q c ts) xs => made p q c (ts.map go) xs
  | .call p f xs => .call p (go f) (xs.map go)
  | .same p a b => .same p (go a) (go b)
  | .arrow p o xs t => .arrow p o (ps xs) (go t)
  | .tuple p a b => .tuple p (a.written short) (go b)
  | .lam p xs b => .lam p (ps xs) (go b)
  | .cases p x e arms => .cases p (go x) e (arms.map fun (q,b) => (q.written short,go b))
  | .bind p u q t x b => .bind p u (q.written short) (t.map go) (go x) (go b)
  | .rewrite p k e b => .rewrite p k (go e) (go b)
  | .hole p x => .hole p x

partial def Param.written (short : Pos → Option Short) : Param → Param
  | .mk p u x t => .mk p u x (t.map (Syn.written short))

partial def Pat.written (short : Pos → Option Short) : Pat → Pat
  | .ctor p c xs => match short p with
    | some (.number t) => if xs.isEmpty then (patternOf t).getD (.ctor p c []) else .ctor p c xs
    | some (.function _) => .ctor p (lastName c) (xs.map (Pat.written short))
    -- The type of the value says whose it is, also where nothing was recorded.
    | none => .ctor p (lastName c) (xs.map (Pat.written short))
  | .tuple p a b => .tuple p (a.written short) (b.written short)
  | q => q
end

def Item.written (short : Pos → Option Short) : Item → Item
  | .use p x => .use p x
  | .data d => .data {d with
      indices := d.indices.map (·.written short)
      ctors := d.ctors.map (·.map fun c => {c with fields := c.fields.map (·.written short), result := c.result.map (·.written short)})}
  | .fn d => .fn {d with params := d.params.map (·.written short), out := d.out.map (·.written short), body := d.body.map (·.written short)}

/-- The numbers of an expression, where they are written. -/
partial def Syn.numerals : Syn → List (Pos × Nat)
  | .name p x _ => if isNumeral x then [(p,x.toNat?.getD 0)] else []
  | .call _ f xs => f.numerals ++ xs.flatMap numerals
  | .same _ a b | .rewrite _ _ a b => a.numerals ++ b.numerals
  | .arrow _ _ ps t | .lam _ ps t => of ps ++ t.numerals
  | .tuple _ a b => of [a] ++ b.numerals
  | .cases _ x _ arms => x.numerals ++ arms.flatMap fun (q,b) => pat q ++ b.numerals
  | .bind _ _ q t x b => pat q ++ (t.map numerals).getD [] ++ x.numerals ++ b.numerals
  | .known _ | .hole .. => []
where
  of (ps : List Param) : List (Pos × Nat) := ps.flatMap fun a => (a.ty.map numerals).getD []
  pat : Pat → List (Pos × Nat)
    | .ctor p c xs => (if isNumeral c then [(p,c.toNat?.getD 0)] else []) ++ xs.flatMap pat
    | .tuple _ a b => pat a ++ pat b
    | _ => []

def Item.numerals : Item → List (Pos × Nat)
  | .use .. => []
  | .data d => Syn.numerals.of (d.indices ++ (d.ctors.getD []).flatMap (·.fields)) ++
      (d.ctors.getD []).flatMap fun c => (c.result.map Syn.numerals).getD []
  | .fn d => Syn.numerals.of d.params ++ (d.out.map Syn.numerals).getD [] ++ (d.body.map Syn.numerals).getD []

/-- The modules without short forms, as the world `w` understood them. The types
of the numbers are declared in `known`. -/
def World.writtenFrom (w : World) (all known : List Module) : Err (List Module) := do
  for m in all do for i in m.items do for (p,n) in i.numerals do
    if let some (.number t) := w.shorts.get? p then
      unless counts known n t do fail p s!"{n} was understood as another number"
  return all.map fun m => {m with items := m.items.map (·.written w.shorts.get?)}

def World.written (w : World) (all : List Module) (known := all) :=
  w.writtenFrom (oneName all) known

end Surface
