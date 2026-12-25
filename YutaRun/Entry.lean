import YutaLang.Open
import YutaRun.Machine

namespace YutaRun.Entry
open YutaCore YutaUsage

inductive Shape where
  | byte
  | pair (a b : Shape)
  | hidden

-- Only explicitly selected type binders denote host bytes. A field or
-- a value binder cannot become a byte type by having a matching depth.
def shape (types : List Bool) : Term n → E Shape
  | .var i => if types[i.val]? == some true then .ok .byte else .error "unmapped type"
  | .sigma a b x y => do
    let l ← if a.live then shape types x else pure .hidden
    let r ← if b.live then shape (false::types) y else pure .hidden
    return .pair l r
  | _ => throw "expected byte or pair"

inductive Arg where
  | fixed (c : Code)
  | data (s : Shape) (live : Bool)

structure Interface where
  args : List Arg
  result : Shape

def signature (ds : YutaLang.Defs) (types : List Bool) (args : List String)
    (t : Term n) : E Interface := do
  match args with
  | [] => return ⟨[],← shape types t⟩
  | x::xs =>
    let .pi _ m a b := t | throw "too many entry arguments"
    let arg ← show E Arg from do
      match x with
      | "byte" =>
        unless m == .index && a == .univ 0 do throw "byte expects index U0"
        return .fixed .absent
      | "input" | "erased" =>
        unless m != .index && m.live == (x == "input") do throw s!"wrong mode for {x}"
        -- Never synthesize evidence hidden inside an external pair.
        let s ← shape types a
        if hasHidden s then throw "hidden input field"
        return .data s m.live
      | _ =>
        unless m.live do throw "expected explicit byte or erased binding"
        let some v := ds.lookup x | throw s!"unknown argument {x}"
        let ty ← close a
        let plan ← (YutaCheck.check 32 .nil v ty).mapError fun e => s!"{x}: {repr e}"
        let some code := emit plan | throw "missing argument plan"
        return .fixed code
    let rest ← signature ds ((x == "byte")::types) xs b
    return {rest with args := arg::rest.args}
where
  hasHidden : Shape → Bool
    | .hidden => true
    | .pair a b => hasHidden a || hasHidden b
    | .byte => false
  close (a : Term n) : E (Term 0) := do
    let candidate := sub (fun _ => .univ 0) a
    unless ren Fin.elim0 candidate == a do throw "dependent fixed argument"
    return candidate

structure Program extends Interface where
  op : Code

def compile (spec : YutaLang.OpenSpec) (out : YutaLang.Output)
    (name : String) (args : List String) : E Program := do
  let slots := (List.finRange spec.tel.n).reverse.map spec.tel.slots
  let expected ← YutaLang.lower spec.defs [] 0 (YutaLang.bundle slots).1
  unless out.ty == expected do throw "entry contract differs from linked bundle"
  let some s := slots.find? (·.name == name) | throw s!"unknown entry {name}"
  unless s.mode.live do throw "erased entry"
  for other in slots do
    if other.name != name && other.mode == .pass .linear then throw "unused linear export"
  unless args.length == s.params.length do throw s!"expected {s.params.length} entry arguments"
  let ty ← YutaLang.lower spec.defs [] 0 s.signature
  let normal ← (YutaCheck.norm 32 ty).mapError reprStr
  let iface ← signature spec.defs [] args normal.val
  let some bundle := emit out.plan | throw "incomplete execution plan"
  return ⟨iface,← selectOp name slots bundle⟩
where
  selectOp (key : String) : List YutaLang.Slot → Code → E Code
    | [a,b], .pair x y => if a.name == key then pure x else if b.name == key then pure y else throw "unknown entry"
    | a::rest, .pair x y => if a.name == key then pure x else selectOp key rest y
    | _, _ => throw "invalid export bundle"

def readData (xs : Array String) (i : Nat) : Shape → E (Value × Nat)
  | .byte => do
    let some x := xs[i]? | throw s!"missing byte #{i+1}"
    let some v := x.toNat? | throw s!"invalid byte #{i+1}"
    if v > 255 then throw s!"byte #{i+1} outside 0..255"
    return (.atom (.input i) v.toUInt8, i+1)
  | .pair a b => do
    let (x,j) ← readData xs i a
    let (y,k) ← readData xs j b
    return (.pair x y,k)
  | .hidden => throw "missing evidence"

def render : Shape → Value → E String
  | .byte,.atom (.input _) b => pure (toString b)
  | .hidden,.absent => pure "_"
  | .pair a b,.pair x y => return s!"({← render a x}, {← render b y})"
  | _,_ => throw "unexpected output shape"

def execute (p : Program) (xs : Array String) : E String := do
  let mut call := p.op
  let mut env := #[]
  let mut i := 0
  for arg in p.args do
    match arg with
    | .fixed c => call := .app call c
    | .data s live =>
      let (v,j) ← readData xs i s
      i := j
      call := .app call (if live then .slot env.size else .absent)
      if live then env := env.push v
  unless i == xs.size do throw s!"unexpected byte #{i+1}"
  render p.result (← eval 256 env.toList call)

end YutaRun.Entry
