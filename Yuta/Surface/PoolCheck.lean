import Std.Data.TreeMap.Basic
import Yuta.Surface.PoolDecide
import Yuta.Surface.PoolStats

/- The only compiler interface to the IR checks. Evidence fields are in
   Prop and erased. No execution or safety proof is needed to build yuta. -/
namespace Surface.Wasm.PoolCheck
open Memory Memory.Path LinearIR LinearIR.Rows LinearIR.Rows.Multi Borrow

abbrev Exports := List (String × Nat)

structure Input where
  fs : Array Body
  exports : Exports
  infos : Array IR.Info
  layouts : IR.Shapes

-- A missing or erased edge excludes every type which contains it.
-- Cycles with no such edge stay in the closed set. The proof boundary
-- still rechecks complete independently of this construction.
def closedKeys (shapes : IR.Shapes) : List String := Id.run do
  let keys := shapes.map Prod.fst
  let ids := Std.TreeMap.ofList keys.zipIdx
  let mut parents := Array.replicate keys.length []
  let mut errors := Array.replicate keys.length none
  for ((_,rows),i) in shapes.zipIdx do
    for row in rows do
      for k in row do
        match k with
        | .num | .byte => pure ()
        | .data name true =>
          if let some j := ids[name]? then
            parents := parents.modify j (i :: ·)
          else errors := errors.setIfInBounds i (some "unknown")
        | _ => errors := errors.setIfInBounds i (some "erased")
  let bad := propagate parents errors
  return keys.zipIdx.filterMap fun (k,i) => if bad[i]?.join.isNone then some k else none

private def withKeys (x : Input) (r : Pool.Report) (keys : List String) : Mixed.Image := Id.run do
  let infos := r.originals.map fun j => x.infos[j]?.getD {}
  let d : Schema := ⟨x.layouts,infos.map (·.sig)⟩
  let defs := MixedCoverage.defs d
  let captures := x.infos.map fun b =>
    if b.unpack then some (b.sig.captures.map IR.Kind.root) else none
  let fns := infos.mapIdx fun i b =>
    if r.plans[i]?.join.isSome then Pool.ownership b else none
  let w : Workers := {
    defs, captures, fns
    body := fun i => r.bodies[i]?.getD default
    ctx := fun i => ⟨infos[i]?.getD {},r.plans[i]?.join.getD ⟨[]⟩,Workers.unused,{}⟩
    abi := Coverage.targets {defs,captures,fns}
    sharedField := MixedCoverage.field d }
  -- Prefer the empty environment: it admits repeated old arguments.
  let shared := (List.range fns.size).any fun i =>
    (fns[i]?.join).any fun sg => !(Coverage.inputs (w.types i)).isEmpty &&
      !(Coverage.checkWorker w i sg).isOk
  let env := if shared then infos.map (fun b => Coverage.inputs {info := b}) else #[]
  return ⟨w,⟨r.bodies,x.infos⟩,d,fun i => env[i]?.getD [],keys⟩

def image (x : Input) (r : Pool.Report) := withKeys x r (closedKeys x.layouts)

def failure {α} : Except String α → Option String
  | .ok _ => none
  | .error why => some why

def issue (m : Mixed.Image) (i : Nat) : Option String :=
  match m.D.signatures[i]? with
  | none => some "missing declaration"
  | some f =>
    match failure (MixedCoverage.inspect m i f) with
    | some why => some why
    | none =>
      match m.w.fns[i]?.join with
      | none => none
      | some sg =>
        if Workers.checkFlow m.w m.env i (budget (m.w.body i)) (tasks ((m.w.body i).code,(m.w.body i).last))
        then failure (Coverage.checkWorker m.w i sg m.env)
        else some "shared argument changed"

def globalIssue (x : Input) (r : Pool.Report) (m : Mixed.Image) : Option String :=
  if !MixedCoverage.replay x.fs x.exports x.infos m.D r then some "copy numbering"
  else if m.w.fns.size != m.D.signatures.size then some "signature count"
  else if !complete m.D m.keys then some "result layouts"
  else failure (Coverage.checkedUnpack m.p m.w.abi)

structure Verdict where
  globalError : Option String
  errors : Array (Option String)

def examine (x : Input) (r : Pool.Report) (m : Mixed.Image) : Verdict :=
  ⟨globalIssue x r m,Array.ofFn fun i : Fin m.D.signatures.size => issue m i⟩

def inspect (x : Input) (r : Pool.Report) := examine x r (image x r)

def Verdict.accepted (v : Verdict) := v.globalError.isNone && v.errors.all Option.isNone

structure Selection (x : Input) where
  report : Pool.Report
  model : Mixed.Image
  formed : model = image x report
  verdict : Verdict
  removed : Array (Nat × String)
  computed : verdict = inspect x report

-- Remove the whole failing batch in original coordinates. The next
-- specialization revalidates callers and starts with a fresh copy queue.
def select (x : Input) : Except String (Selection x) := do
  let keys := closedKeys x.layouts
  let mut skip := Array.replicate x.fs.size false
  let mut removed := #[]
  let bound := (x.infos.filter fun info => (Pool.ownership info).isSome).size
  for _ in [:bound+1] do
    let r ← Pool.specialize x.fs x.exports x.infos x.layouts skip
    let m := withKeys x r keys
    let verdict := examine x r m
    let mut changed := false
    for i in [x.fs.size:r.bodies.size] do
      let some why := verdict.globalError <|> verdict.errors[i]?.join | continue
      let j := r.origin i
      if skip[j]?.getD true then throw "invalid copy origin"
      skip := skip.setIfInBounds j true
      removed := removed.push (j,why)
      changed := true
    unless changed do return ⟨r,m,rfl,verdict,removed,rfl⟩
  throw "copy selection did not stabilize"

-- Recheck closure of the proposed region. Graph traversal is a hint,
-- not a trusted part of the entry theorem.
def validates (m : Mixed.Image) (v : Verdict) (a : Mixed.Scope) : Bool :=
  v.globalError.isNone && (List.range m.D.signatures.size).all fun i =>
    let worker := m.w.fns[i]?.join.isSome
    (!(a.has i || worker) || v.errors[i]?.join.isNone) &&
    (!(a.indirect && m.D.signatures[i]?.any (·.role == .closure)) || a.has i) &&
    (!a.has i || worker || Mixed.check a m i (budget (m.w.body i)) (m.publicAt i)
      (tasks ((m.w.body i).code,(m.w.body i).last)))

def region (bad : Array (Option Nat)) (hub : Nat) : Mixed.Scope :=
  ⟨fun i => i < hub && bad[i]?.join.isNone,bad[hub]?.join.isNone⟩

structure Assessment where
  excluded : Array (Option String)
  bad : Array (Option Nat)
  valid : Bool

def assess {x : Input} (s : Selection x) (direct : Array Bool) : Assessment :=
  let r := s.report
  let except := exclusions r x.infos direct s.verdict.globalError s.verdict.errors
  let bad := propagate (callers r x.infos) except
  ⟨except,bad,validates s.model s.verdict (region bad r.bodies.size)⟩

def included {x : Input} (s : Selection x) (direct : Array Bool) (i : Nat) :=
  let a := assess s direct
  a.valid && (region a.bad s.report.bodies.size).has i

def describe {x : Input} (s : Selection x) (names : Array String) (direct : Array Bool) :=
  let r := s.report
  let a := assess s direct
  if a.valid then
    summary r x.exports names a.excluded a.bad s.removed
  else
    summary r x.exports names (a.excluded.map fun why => why.orElse fun _ => some "scope check")
      (Array.ofFn fun i : Fin r.bodies.size => some i.val) s.removed

end Surface.Wasm.PoolCheck
