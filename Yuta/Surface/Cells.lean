import Yuta.Surface.Rows

/- One private cell per activation of a tail loop. This pass sees the final
   code after sharing and pruning. In particular it never writes an incoming
   argument: even a type argument can be shared by the caller. -/
namespace Surface.Wasm.Reuse

/-- A read may carry a field, but not the address of the outer cell.
No calls, allocations or intermediate joins in a candidate block. -/
def reads (p : Nat) : Ins → Bool
  | .set _ (.load ..) | .set _ (.tag _) => true
  | .set _ (.make _ _) => false
  | .set _ e => !(e.operands.contains (.var p))
  | _ => false

/-- Collect allocation widths. Every back edge must put exactly one new
cell in p, with no other use of either the old or the new address. A return
can publish p: there will be no more writes in this activation. -/
def privateEdges (info : IR.Info) (params p : Nat) : Nat → List Ins → Last → Option (List Nat)
  | 0,_,_ => none
  | fuel+1,code,last => do
    match last with
    | .again ys =>
      let some (.set v (.make xs (some key))) := code.getLast? | none
      let (k,_,size) ← info.cells.lookup v
      guard (key == k && xs.length == size && (info.sig.args[p]?.bind IR.Kind.root) == some k)
      guard (v ≥ params && ys.length == params && ys[p]? == some (.var v))
      guard (ys.count (.var v) == 1 && !ys.contains (.var p))
      guard (!xs.isEmpty && !xs.contains (.var p) && !xs.contains (.var v))
      guard (code.dropLast.all (reads p))
      return [8*size]
    | .switch w cs =>
      guard (w != .var p && code.all (reads p))
      return (← cs.mapM fun (c,e) => privateEdges info params p fuel c e).flatten
    | _ =>
      guard (code.all (reads p))
      return []

structure Plan where
  param : Nat
  width : Nat
  deriving Repr

def plan (f : Body) (info : IR.Info) : Option Plan :=
  info.sig.args.zipIdx.findSome? fun (arg,p) => do
    guard (arg.mode == .own)
    guard (p < f.params)
    let n::ns ← privateEdges info f.params p 1000 f.code f.last | none
    guard (ns.all (· == n))
    return ⟨p,n⟩

end Surface.Wasm.Reuse
