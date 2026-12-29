import Yuta.Surface.PoolCheck
open Surface.Wasm Memory Memory.Path LinearIR LinearIR.Rows LinearIR.Rows.Multi

namespace Scale
def nested : Nat → Last
  | 0 => .give [.var 0]
  | n+1 => .switch (.var 0) [([],.give [.const 0]),([],nested n)]

def sample (kind : String) (n : Nat) : PoolCheck.Input :=
  let ids := (List.range n).map (·+1)
  let seq := kind == "seq"
  let deep := kind == "deep"
  let code := if deep then [] else ids.map fun d =>
    if seq then Ins.switch (.var (d-1)) [([],[.const 0]),([],[.const 1])] [d]
    else .set d (.bin .add (.var (d-1)) (.const 1))
  let f : Body := ⟨1,1,n+1,code,if deep then nested n else .give [.var n]⟩
  let locals := (0::ids).map fun i => (i,IR.Kind.num)
  let info : IR.Info := {
    sig := {role := .entry,args := [.num],result := [.num]}
    locals
    joins := if seq then locals.tail else []}
  ⟨#[f],[("test",0)],#[info],[]⟩

def bytes (r : Pool.Report) := Surface.Wasm.binary r.bodies [("test",0)] ⟨8,ByteArray.empty⟩ (pools := r.plans)

def run (kind : String) (n : Nat) (compare : Bool) : IO Unit := do
  let x := sample kind n
  let r ← IO.ofExcept (Pool.specialize x.fs x.exports x.infos x.layouts)
  let f := x.fs[0]!
  let l := tasks (f.code,f.last)
  let m := PoolCheck.image x r
  let t ← IO.monoNanosNow
  let v := PoolCheck.inspect x r
  unless v.accepted && PoolCheck.validates m v .all do
    throw (IO.userError s!"rejected {v.errors.toList}")
  let u ← IO.monoNanosNow
  -- Exercise the worker rules directly as well. Pool's separate path
  -- quota would reject long sequences before reaching these rules.
  unless nonemptyBranches (budget f) l && Workers.checkFlow m.w m.env 0 (budget f) l do
    throw (IO.userError "flow")
  let _ ← IO.ofExcept (Coverage.synth m.w.abi (m.w.types 0) [] (budget f) {} [] l)
  let z ← IO.monoNanosNow
  if compare then
    let s ← IO.ofExcept (PoolCheck.select x)
    unless s.verdict.accepted && PoolCheck.included s #[] 0 && bytes r == bytes s.report do
      throw (IO.userError "selection changed output")
  IO.println s!"{kind} {n} {u-t} {z-u}"

-- A real owned suffix, including its numbering and allocation plan.
-- A one-way switch avoids the independent path quota in localPlan.
def ownLast : Nat → Last
  | 0 => .give [.var 1]
  | n+1 => .switch (.var 0) [([],.give [.var 1]),([],ownLast n)]

def worker (kind : String) (n : Nat) : IO Unit := do
  let k := IR.Kind.data "B" true
  let api : IR.Sig := {role := .entry,args := [.num,k],result := [k]}
  let args := [(0,IR.Kind.num),(1,k)]
  let vars := (List.range n).map fun i => (i+2,IR.Kind.num)
  let seq := kind == "seq"
  let deep := kind == "deep"
  let code := if deep then [] else vars.map fun (v,_) =>
    if seq then Ins.switch (.var 0) [([],[.const 1])] [v]
    else .set v (.bin .add (.var 0) (.const v))
  let fs : Array Body := #[⟨2,1,2,[],.call 1 [.var 0,.var 1]⟩,
    ⟨2,1,n+2,code,if deep then ownLast n else .give [.var 1]⟩]
  let infos : Array IR.Info := #[{sig := api, locals := args},
    {sig := {api with role := .internal}, locals := args ++ vars, joins := if seq then vars else []}]
  let x : PoolCheck.Input := ⟨fs,[("test",0)],infos,[("B",[[]])]⟩
  let before ← IO.ofExcept (Pool.specialize fs x.exports infos x.layouts)
  let s ← IO.ofExcept (PoolCheck.select x)
  unless before.bodies.size == 3 && s.verdict.accepted && s.removed.isEmpty &&
      PoolCheck.included s #[] 0 && bytes before == bytes s.report do
    throw (IO.userError s!"worker {kind} {s.removed.toList} {s.verdict.errors.toList}")

end Scale

def main (args : List String) : IO Unit := do
  match args with
  | [kind,n] => Scale.run kind n.toNat! false
  | _ => for k in ["seq","deep","linear"] do
    Scale.run k 160 true
    Scale.worker k 160
