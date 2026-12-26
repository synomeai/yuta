import Surface.World

/-! Short forms, written out. `S` alone stands for `fn(x) { S(x) }`, `Cons(a)`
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
  let ys := missingNames n
  .lam p (ys.map fun y => .mk p none "" (some (.name p y []))) (.call p c (xs ++ ys.map fun y => .name p y []))

def patternOf : Syn → Option Pat
  | .name p c [] => some (.ctor p c [])
  | .call _ (.name p c []) xs => return .ctor p c (← xs.attach.mapM fun ⟨x,_⟩ => patternOf x)
  | _ => none

/-- `n` in `k` digits, the highest first. -/
def inDigits (base k n : Nat) : Option (List Nat) :=
  if n < base^k then some ((List.range k).reverse.map fun i => n / base^i % base) else none

/-- Whether `t` is the number `n`, read from the declarations alone. -/
def counts (all : List Module) (n : Nat) (t : Syn) : Bool :=
  let types := all.flatMap fun m => m.items.filterMap fun | .data d => some d | _ => none
  match t with
  | .call _ (.name _ c []) xs =>
    let digits := xs.filterMap fun | .name _ x [] => if isNumeral x then x.toNat? else none | _ => none
    let bases := types.filterMap fun d => match d.ctors with
      | some [k] => do
        guard (k.name == c && k.fields.length == xs.length && digits.length == xs.length)
        let .name _ x [] ← (← k.fields.head?).ty | none
        guard (k.fields.all fun f => f.ty matches some (.name _ _ []) && (f.ty.bind head) == some x)
        types.findSome? fun e => if e.name == x then digitsIn ((e.ctors.getD []).map fun c => (c.name,c.fields.length)) else none
      | _ => none
    bases.any (fun b => digits.all (· < b) && digits.foldl (fun a d => a*b+d) 0 == n) || unary types c n t
  | _ => false
where
  head : Syn → Option String
    | .name _ x _ => some x
    | _ => none
  unary (types : List DataDecl) (c : String) (n : Nat) (t : Syn) : Bool :=
    types.any (fun d => match d.ctors with
      | some [a,b] => let (z,s) := if a.name == "0" then (a,b) else (b,a)
        z.name == "0" && z.fields.isEmpty && s.name == c && s.fields.length == 1 && s.fields.all fun f => f.ty.bind head == some d.name
      | _ => false) && steps c n t
  steps (c : String) : Nat → Syn → Bool
    | 0,.name _ "0" [] => true
    | n+1,.call _ (.name _ d []) [x] => d == c && steps c n x
    | _,_ => false

mutual
partial def Syn.written (short : Pos → Option Short) (e : Syn) : Syn :=
  let go := Syn.written short
  let ps := List.map (Param.written short)
  let made := fun (p q : Pos) (c : String) (ts xs : List Syn) =>
    let xs := xs.map go
    match if isUpper c then short q else none with
    | some (.function n) => restOf q (.name q c ts) xs n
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
    | _ => .ctor p c (xs.map (Pat.written short))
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
def World.written (w : World) (all : List Module) (known := all) : Err (List Module) := do
  if w.shorts.isEmpty then return all
  for m in all do for i in m.items do for (p,n) in i.numerals do
    if let some (.number t) := w.shorts.get? p then
      unless counts known n t do fail p s!"{n} was understood as another number"
  return all.map fun m => {m with items := m.items.map (·.written w.shorts.get?)}

end Surface
