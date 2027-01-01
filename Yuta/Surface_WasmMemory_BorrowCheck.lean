import Yuta.Surface_IRCheck

namespace Surface.Wasm.Memory.Path.LinearIR.Rows.Multi.Borrow
open IR

-- Run the original checker on straight-line code (including nested
-- joins), then check the control flow introduced by tail lowering.
def ending (c : Check.Context) : Nat → Last → Except String Unit
  | 0, _ => throw "depth"
  | n+1, e => do
    let ret := c.info.sig.result
    match e with
    | .give xs => discard (Check.transfer c ret xs)
    | .again xs => discard (Check.transfer c c.info.sig.args xs)
    | .call j xs =>
      let some f := c.signatures[j]? | throw "tail target"
      unless f.result == ret do throw "tail result"
      discard (Check.transfer c f.args xs)
    | .callPtr p xs =>
      let some sig := c.info.calls.lookup p | throw "indirect signature"
      unless sig.role == .closure && sig.result == ret &&
          (sig.args.head?.any fun k => k matches .clo _) &&
          c.signatures.all (fun f => f.role != .closure || f.args.head? != sig.args.head? ||
            (f.args == sig.args && f.result == sig.result)) do throw "tail closure type"
      discard (Check.transfer c sig.args (p::xs))
    | .switch w cs =>
      unless Check.has c .num w || Check.has c .byte w do throw "selector"
      if let .var v := w then
        if let some key := c.info.matchesData.lookup v then
          unless (c.shapes.lookup key).any (·.length == cs.length) do throw "case count"
      for ((code,last),j) in cs.zipIdx do
        ending (← Check.code {c with arms := (w,j)::c.arms} code) n last

mutual
def supported : List Ins → Bool
  | [] => true
  | i::is => (match i with
    | .set _ (.make xs _) => decide (xs.length < 2^32)
    | .set _ (.load8 ..) => false
    | .switch _ cs _ => branches cs
    | _ => true) && supported is
def branches : List (List Ins × List Operand) → Bool
  | [] => true
  | (code,_)::rest => supported code && branches rest
end

mutual
def ordinary : Last → Bool
  | .switch _ cs => blocks cs
  | _ => true
def blocks : List (List Ins × Last) → Bool
  | [] => true
  | (code,e)::rest => supported code && ordinary e && blocks rest
end

def check (shapes : IR.Shapes) (signatures : Array Sig) (info : Info)
    (f : Body) : Except String Unit := do
  unless Deep.Check.locals f && decide (info.locals.map Prod.fst).Nodup &&
      info.locals.all (·.1 < f.locals) do throw "scope"
  unless info.rows.isEmpty && info.tables.isEmpty && supported f.code && ordinary f.last do
    throw "unsupported memory operation"
  unless f.results == info.sig.result.length && (info.sig.role != .closure ||
      (info.sig.args.head?.any fun k => k matches .clo _)) do throw "signature"
  let c ← Check.bind {shapes, signatures, info} (List.range f.params) info.sig.args
  ending (← Check.code c f.code) 128 f.last

end Surface.Wasm.Memory.Path.LinearIR.Rows.Multi.Borrow
