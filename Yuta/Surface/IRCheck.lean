import Yuta.Surface.Rows
import Yuta.Surface.DeepCheck

namespace Surface.Wasm.IR

/-- Erasure is projection. The original evaluator and its lemmas see exactly
the old word language, including simultaneous assignment and case order. -/
structure Typed where
  info : Info
  erase : Fn

namespace Check

structure Context where
  unreachable : Bool := false
  shapes : Shapes
  signatures : Array Sig
  info : Info
  arms : List (Operand × Nat) := []
  tags : List (Nat × Operand) := []
  checked : List (Nat × Exp) := []
  pairs : List (Operand × Operand) := []

def numeric : Kind → Bool
  | .num | .byte => true
  | _ => false

def has (c : Context) (k : Kind) : Operand → Bool
  | .var v => c.info.locals.lookup v == some k
  | .const x => match k with
    | .byte => x < 256
    | .num => x < wordSize
    | .data key _ => (c.shapes.lookup key).bind (·[x]?) == some []
    | .beginRow .. | .endRow => x == 0
    | .clo _ => false

def accepts (c : Context) (ks : List Kind) (xs : List Operand) : Bool :=
  ks.length == xs.length && (ks.zip xs).all (fun (k,x) =>
    has c k x || (k == .num && has c .byte x && match x with
      | .var v => c.info.widened.contains v
      | _ => false)) &&
  (ks.zipIdx.all fun (k,i) => match k with
    | .beginRow _ => ks[i+1]? == some .endRow &&
      (c.pairs.contains (xs.getD i default,xs.getD (i+1) default) ||
       (xs[i]? == some (.const 0) && xs[i+1]? == some (.const 0)))
    | .endRow => i > 0 && (ks[i-1]?.any fun k => k matches .beginRow _)
    | _ => true)

/-- Passing an exclusive slice transfers both endpoints. A shared slice
can be copied. In particular a consumed head cannot survive a join. -/
def transfer (c : Context) (ks : List Kind) (xs : List Operand) : Except String Context := do
  unless accepts c ks xs do throw s!"operands {repr xs} expected {repr ks}"
  let mut pairs := c.pairs
  for (k,x) in ks.zip xs do
    if k == .beginRow true && x != .const 0 then
      unless pairs.any (·.1 == x) do throw "duplicate exclusive row"
      pairs := pairs.filter (·.1 != x)
  return {c with pairs}

def bind (c : Context) (ds : List Nat) (ks : List Kind) : Except String Context := do
  unless ds.length == ks.length && (ds.zip ks).all (fun (v,k) => c.info.locals.lookup v == some k) do
    throw s!"bindings {ds} expected {repr ks}"
  let pairs := (ks.zipIdx.filterMap fun (k,i) => do
    guard (k matches .beginRow _)
    guard (ks[i+1]? == some .endRow)
    return (Operand.var (← ds[i]?),Operand.var (← ds[i+1]?)))
  return {c with pairs := pairs ++ c.pairs}

def input (c : Context) : Input → Bool
  | .widen x => has c .byte x
  | .word x => has c .num x

def load (c : Context) (v : Nat) (k : Kind) (p : Operand) (off unit : Nat) : Bool := Id.run do
  if let some t := c.info.tables.lookup v then
    return t == (off,unit) && (k != .byte || unit == 1) && (has c .num p || has c .byte p)
  if let some (tag,j,i) := c.info.fields.lookup v then
    let some key := c.info.matchesData.lookup tag | return false
    return c.arms.lookup (.var tag) == some j && c.tags.lookup tag == some p &&
      off == 8*(i+1) && unit == 8 &&
      (((c.shapes.lookup key).bind (·[j]?)).bind (·[i]?)) == some k
  if p == .var 0 && c.info.sig.role == .closure && unit == 8 && off ≥ 8 && off%8 == 0 &&
      c.info.sig.captures[off/8-1]? == some k then return true
  return c.info.rows.any fun r =>
    p == r.start && match c.arms.lookup r.selector with
    | some 1 => unit == 8 && [(r.cell,0,Kind.byte),(r.cell+1,8,.beginRow r.exclusive),(r.cell+2,16,.endRow)].contains (v,off,k)
    | some 2 => v == r.piece && unit == 1 && off == 0 && k == .byte
    | _ => false

/-- Check the expansion of a declared row case, including the distinction
between a linked cell and a contiguous byte. -/
def rowCase (c : Context) (r : RowMatch) : Bool := Id.run do
  let es := selectorCode r.first r.start r.stop
  return r.selector == .var (r.first+es.length-1) &&
    es.zipIdx.all fun (e,i) => c.checked.lookup (r.first+i) == some e

def assignment (c : Context) (v : Nat) (e : Exp) : Except String Context := do
  let some k := c.info.locals.lookup v | throw s!"missing local {v}"
  let ok : Bool → Except String Context := fun (b : Bool) => do
    unless b do throw s!"local {v} {repr k}: {repr e}"
    pure c
  match e with
  | .tag x =>
    let some key := c.info.matchesData.lookup v | throw "unmarked tag"
    unless k == .num && (has c (.data key true) x || has c (.data key false) x) do throw "tag type"
    return {c with tags := (v,x)::c.tags}
  | .make (.const j::xs) (some key) =>
    let some row := (c.shapes.lookup key).bind (·[j]?) | throw "invalid constructor"
    let _ ← ok (c.info.cells.lookup v == some (key,j,xs.length+1) && !row.isEmpty &&
      (k == .data key true || k == .data key false))
    transfer c row xs
  | .make (.const j::xs) none =>
    let some f := c.signatures[j]? | throw "invalid closure"
    let _ ← ok (c.info.closures.lookup v == some j && f.role == .closure &&
      f.args.head? == some k)
    transfer c f.captures xs
  | .make .. => throw "untyped cell"
  | .load p off | .load8 p off =>
    let unit := if e matches .load8 .. then 1 else 8
    let _ ← ok (load c v k p off unit)
    if k == .endRow then
      unless v > 0 && off ≥ 8 && unit == 8 &&
          (c.info.locals.lookup (v-1)).any (fun t => t matches .beginRow _) &&
          c.checked.lookup (v-1) == some (.load p (off-8)) do throw "unrelated row fields"
      return {c with pairs := (.var (v-1),.var v)::c.pairs}
    return c
  | .bin o x y =>
    if let .beginRow exclusive := k then
      let some r := c.info.rows.find? (fun a => a.piece+1 == v) | throw "unmarked advance"
      unless c.arms.lookup r.selector == some 2 && x == r.start && r.exclusive == exclusive &&
          y == .const 1 && o == (if exclusive then .step else .add) do throw "advance"
      return {c with pairs := (.var v,r.stop)::c.pairs}
    let some (a,b) := c.info.arithmetic.lookup v | throw "unmarked arithmetic"
    let endpoints := o == .ne && c.info.rows.any fun r =>
      (r.start == x && r.stop == y) || (r.stop == x && y == .const 0)
    ok (a.erase == x && b.erase == y && arithmetic k o y &&
      ((input c a && input c b) || endpoints))

def call (c : Context) (ds : List Nat) (xs : List Operand) (f : Sig) : Except String Context := do
  bind (← transfer c f.args xs) ds f.result

/-- Only the actual non-returning placeholder can inhabit a byte slot
without a byte value. An unrelated dead trap may disappear in pruning. -/
def checkBytes (c : Context) (ks : List Kind) (xs : List Operand) : Except String Unit := do
  for (k,x) in ks.zip xs do
    if k == .byte && !has c .byte x then
      let .var v := x | throw "byte constant out of range"
      unless c.checked.lookup v == some (.bin .addTrap (.const (wordSize-1)) (.const 1)) do
        throw "unverified byte"

mutual
def code (c : Context) : List Ins → Except String Context
  | [] => pure c
  | ins::rest => do
    let next ← match ins with
      | .set v e => do
        let t ← assignment c v e
        -- A trap can be pruned. It does not license unchecked declarations
        -- for the rest of the block.
        let trap := e == .bin .addTrap (.const (wordSize-1)) (.const 1)
        pure {t with checked := (v,e)::t.checked, unreachable := t.unreachable || trap}
      | .call ds j xs => do
        if j == Helper.near.id || j == Helper.cons.id then
          let own := j == Helper.near.id
          let row := [Kind.beginRow own,.endRow]
          unless !own || xs[3]? == some (.const 0) do throw "initial byte handoff"
          call c ds xs {args := [.byte] ++ row ++ (if own then [.num] else []), result := row}
        else
          let some sig := c.signatures[j]? | throw "missing function"
          call c ds xs sig
      | .callPtr ds p xs => do
        let some sig := c.info.calls.lookup p | throw "missing indirect signature"
        unless sig.role == .closure && (sig.args.head?.any fun k => k matches .clo _) &&
            c.signatures.all (fun f => f.role != .closure || f.args.head? != sig.args.head? ||
              (f.args == sig.args && f.result == sig.result)) do throw "closure signature"
        call c ds (p::xs) sig
      | .switch w cs ds => do
        if let .var v := w then
          if let some key := c.info.matchesData.lookup v then
            unless (c.shapes.lookup key).any (·.length == cs.length) do throw "constructor cases"
        unless has c .num w || has c .byte w do throw "non-numeric selector"
        let c ← match c.info.rows.find? (·.selector == w) with
          | none => pure c
          | some view => do
            unless cs.length == 3 && rowCase c view do throw "row selector"
            transfer c [.beginRow view.exclusive,.endRow] [view.start,view.stop]
        let some ks := ds.mapM (fun v => c.info.joins.lookup v) | throw "missing join"
        let pairs ← casesOf c w ds ks 0 cs
        bind {c with pairs} ds ks
    code next rest
def casesOf (c : Context) (w : Operand) (ds : List Nat) (ks : List Kind) (j : Nat) :
    List (List Ins × List Operand) → Except String (List (Operand × Operand))
  | [] => pure c.pairs
  | (is,xs)::cs => do
    let t ← code {c with arms := (w,j)::c.arms} is
    let padding := ds.map (fun d => c.info.padding.contains (d,j))
    unless ks.length == xs.length && (padding.zip xs).all (fun (pad,x) => !pad || x == .const 0) do
      throw "invalid erased component"
    let keep := padding.map (!·)
    let rest ← casesOf c w ds ks (j+1) cs
    if t.unreachable then
      checkBytes t ks xs
      return rest
    let t ← transfer t (kept keep ks) (kept keep xs)
    return rest.filter t.pairs.contains
end

def body (shapes : Shapes) (sigs : Array Sig) (p : Typed) : Except String Unit := do
  let f := p.erase
  let sig := p.info.sig
  unless f.results == sig.result.length && (sig.role != .closure ||
    (sig.args.head?.any fun k => k matches .clo _)) do throw "signature"
  unless Deep.Check.locals f.plain && decide (p.info.locals.map Prod.fst).Nodup &&
      p.info.locals.all (·.1 < f.locals) do throw "scope"
  let c ← bind {shapes, signatures := sigs, info := p.info} (List.range f.params) sig.args
  let c ← code c f.code
  if c.unreachable then checkBytes c sig.result f.rets
  else discard (transfer c sig.result f.rets)

def program (shapes : Shapes) (infos : Array Info) (fs : Array Fn) : Except String Unit := do
  unless fs.size == infos.size && decide (shapes.map Prod.fst).Nodup do throw "Check: declarations"
  let sigs := infos.map (·.sig)
  for (f,i) in fs.toList.zipIdx do
    if let .error why := body shapes sigs ⟨infos[i]!,f⟩ then throw s!"Check: function {i}: {why}"

end Check
end Surface.Wasm.IR
