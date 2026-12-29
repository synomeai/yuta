import Yuta.Surface.PoolBorrow

open Surface.Wasm Memory Memory.Path Pool LinearIR LinearIR.Rows LinearIR.Rows.Multi
namespace Coverage

def checkWorker (w : Workers) (i : Nat) (sig : Signature) (env : Nat → Multi.Env := fun _ => []) :
    Except String (Evidence (∃ cert a,
      localPlan (w.types i) i (w.body i) sig = .ok cert ∧ (w.ctx i).plan = cert.plan ∧
      nonemptyBranches (budget (w.body i)) (tasks ((w.body i).code,(w.body i).last)) = true ∧
      Facts.bindRow {} (w.params i) sig.args = .ok a ∧
      attach (w.params i) sig.args [] = some a.roots ∧
      Multi.Program w.abi (w.types i) (env i) a [] (tasks ((w.body i).code,(w.body i).last)))) := do
  let f := w.body i
  match acc : localPlan (w.types i) i (w.body i) sig with
  | .error e => throw s!"localPlan {repr e}"
  | .ok cert =>
    let plan ← need ((w.ctx i).plan.sites = cert.plan.sites) "sites"
    let pop ← need (nonemptyBranches (budget f) (tasks (f.code,f.last)) = true) "branches"
    let a ← checked (Facts.bindRow {} (w.params i) sig.args)
    let dest ← need (attach (w.params i) sig.args [] = some a.val.roots) "entry roots"
    let code ← synth w.abi (w.types i) (env i) (budget f) a.val [] (tasks (f.code,f.last))
    return ⟨cert,a.val,acc,congrArg PoolPlan.mk plan.down,pop.down,
      a.property,dest.down,code.down⟩

def checkedUnpack (p : UnpackTable) (abi : Targets) : Except String (Evidence (p.Valid abi)) := do
  let check ← allAt p.infos.toList (fun i info => ∀ f, p.bodies[i]? = some f →
    info.unpack = true → checkUnpack f info.sig = true) fun i info _ => do
    match hit : p.bodies[i]? with
    | none => return ⟨by intro f e; rw [hit] at e; contradiction⟩
    | some f =>
      let ok ← need (info.unpack = true → checkUnpack f info.sig = true) "invalid unpack"
      return ⟨by intro b e; rw [hit] at e; cases e; exact ok.down⟩
  let targets ← allAt abi.unpack (fun _ jn => ∃ f info,
    jn.1.val < limit ∧ p.bodies[jn.1.val]? = some f ∧ p.infos[jn.1.val]? = some info ∧
    info.unpack = true ∧ Deep.Check.locals f = true ∧ jn.2 = info.sig.captures.length)
    fun _ jn _ => do
      let j := jn.1.val
      match a : p.bodies[j]?, b : p.infos[j]? with
      | some f, some info =>
        let ok ← need (j < limit ∧ info.unpack = true ∧ Deep.Check.locals f = true ∧
          jn.2 = info.sig.captures.length) "capture layout"
        return ⟨f,info,ok.down.1,a,b,ok.down.2⟩
      | _,_ => throw "missing unpack target"
  return ⟨⟨fun i f info a b => check.down i info (by simpa using b) f a,by
    intro j n m
    obtain ⟨i,h⟩ := List.mem_iff_getElem?.mp m
    exact targets.down i _ h⟩⟩

end Coverage

open Surface.Wasm Memory Memory.Path LinearIR LinearIR.Rows.Multi Borrow Mixed Coverage
namespace MixedCoverage

def defs (D : Schema) : Pool.Shapes :=
  D.shapes.map fun (k,rs) => (k,rs.map fun r => r.map IR.Kind.root)

def field (D : Schema) (name : String) (j i : Nat) : Option String := do
  let rows ← D.shapes.lookup name
  let row ← rows[j]?
  let .data key false ← row[i]? | none
  some key

def builds (i : Nat) : (n : Nat) → (l : List Task) → Except String (Evidence (Builds i l))
  | n+1,.ins (.set _ _)::l => do
    let rest ← builds i n l
    return ⟨.skip rest.down⟩
  | n+1,[.last (.switch _ cs)] => do
    let arms ← allAt cs (fun _ b => Builds i (tasks b)) fun _ b _ => builds i n (tasks b)
    return ⟨.branch arms.down⟩
  | _+1,[.last (.give [.const 0])] => .ok ⟨.nil⟩
  | _+1,[.ins (.call [d] j args),.ins (.set v (.make [.const 1,.const 0,.var r] name)),
      .last (.give [.var q])] => do
    let eq ← need (i = j ∧ d = r ∧ v = q) "spine registers"
    return ⟨by obtain ⟨rfl,rfl,rfl⟩ := eq.down; exact .cons⟩
  | _,_ => throw "shared field not rebuilt from constant"

def returns (m : Mixed.Image) (i : Nat) (input output : List IR.Kind) :
    Except String (Evidence (Returns m i input output)) := do
  if ok : output.all (covered m.keys) = true then return ⟨.closed ok⟩
  let b := m.w.body i
  match (dependent := true) output with
  | [k,.data key false] =>
    let r := input.findIdx (· == .data key false)
    let arg ← need (input[r]? = some (.data key false) ∧ r < b.params) "shared slot"
    let known ← need (covered m.keys k = true) "erased reference in first result"
    let test ← need (echo r (budget b) (tasks (b.code,b.last)) = true) "shared result changed"
    return ⟨.forward known.down arg.down.1 arg.down.2 test.down⟩
  | [.data key true] =>
    let some [[],[.data page false,_]] := m.D.shapes.lookup key | throw "spine shape"
    let shape ← need (m.D.shapes.lookup key = some [[],[.data page false,.data key true]]) "spine"
    let some rows := m.D.shapes.lookup page | throw "page"
    let blank ← need (m.D.shapes.lookup page = some rows ∧ rows[0]? = some []) "page shape"
    let code ← builds i (budget b) (tasks (b.code,b.last))
    return ⟨.rebuild shape.down blank.down.1 blank.down.2 code.down⟩
  | _ => throw s!"erased {i}"

def row (m : Mixed.Image) (i : Nat) (f : IR.Sig) : Option Pool.Signature → Prop
  | none => Borrow.Checked m.D f (m.w.body i) ∧
    ∃ n, Mixed.check .all m i n (m.publicAt i) (tasks ((m.w.body i).code,(m.w.body i).last)) = true
  | some sg => f.role ≠ .closure ∧ sg.args = f.args.map IR.Kind.root ∧ sg.result = f.result.map IR.Kind.root ∧
    Slots m.w i f.args (m.env i) ∧ Returns m i f.args f.result

def inspect (m : Mixed.Image) (i : Nat) (f : IR.Sig) :
    Except String (Evidence (row m i f m.w.fns[i]?.join)) := do
  match eq : m.w.fns[i]?.join with
  | none =>
    let b := m.w.body i
    let info := {(m.w.ctx i).info with sig := f}
    let ok ← BorrowCoverage.body m.D info b
    let gate ← need (Mixed.check .all m i (budget b) (m.publicAt i) (tasks (b.code,b.last)) = true) s!"gate {i}"
    return ⟨by rw [eq]; exact ⟨ok.down,(budget b),gate.down⟩⟩
  | some sg =>
    let sig ← need (f.role ≠ .closure ∧ sg.args = f.args.map IR.Kind.root ∧
      sg.result = f.result.map IR.Kind.root) s!"signature {i}"
    let slots ← need (∀ p ∈ m.env i, p.1 < (m.w.body i).params ∧
      f.args[p.1]? = some (.data p.2 false)) s!"shared {i}"
    let known ← returns m i f.args f.result
    return ⟨by
      rw [eq]
      exact ⟨sig.down.1,sig.down.2.1,sig.down.2.2,fun r key h => slots.down (r,key) h,known.down⟩⟩

deriving instance BEq for IR.Sig
mutual
def sameCode : List Ins → List Ins → Bool
  | [], [] => true
  | .set d e::l, .set q f::k => d == q && e == f && sameCode l k
  | .call ds j xs::l, .call es i ys::k => ds == es && j == i && xs == ys && sameCode l k
  | .callPtr ds v xs::l, .callPtr es w ys::k => ds == es && v == w && xs == ys && sameCode l k
  | .switch v cs ds::l, .switch w bs es::k =>
    v == w && ds == es && sameArms cs bs && sameCode l k
  | _,_ => false
def sameArms : List (List Ins × List Operand) → List (List Ins × List Operand) → Bool
  | [], [] => true
  | (l,xs)::cs, (k,ys)::bs => xs == ys && sameCode l k && sameArms cs bs
  | _,_ => false
end

mutual
def sameLast : Last → Last → Bool
  | .give xs, .give ys | .again xs, .again ys => xs == ys
  | .call i xs, .call j ys => i == j && xs == ys
  | .callPtr v xs, .callPtr w ys => v == w && xs == ys
  | .switch v cs, .switch w bs => v == w && sameEnds cs bs
  | _,_ => false
def sameEnds : List (List Ins × Last) → List (List Ins × Last) → Bool
  | [], [] => true
  | (l,e)::cs, (k,f)::bs => sameCode l k && sameLast e f && sameEnds cs bs
  | _,_ => false
end
instance : BEq Ins := ⟨fun i j => sameCode [i] [j]⟩
instance : BEq Last := ⟨sameLast⟩
deriving instance BEq for Body

-- Replay numbering from an empty queue with only materialized workers
-- enabled. The active copies must be exactly the replayed suffix.
def replay (fs : Array Body) (exports : List (String × Nat)) (infos : Array IR.Info)
    (D : Schema) (r : Pool.Report) : Bool := Id.run do
  unless D.signatures.size == r.bodies.size && fs.size == infos.size && r.originals.size == r.bodies.size &&
      r.plans.size == r.bodies.size && fs.size ≤ r.bodies.size do return false
  let copies := r.originals.extract fs.size r.originals.size
  let mut fns := Array.replicate infos.size none
  for j in copies do
    fns := fns.setIfInBounds j (infos[j]?.bind Pool.ownership)
  let ts : Pool.Types := {defs := defs D, fns}
  let mut state : Pool.Copies := {}
  let publicIds := exports.foldl (fun a e => a.setIfInBounds e.2 true) (Array.replicate fs.size false)
  for (b,i) in r.bodies.toList.zipIdx do
    let own := decide (fs.size ≤ i)
    let some j := (if own then state.queue[i-fs.size]? else some i) | return false
    let some src := fs[j]? | return false
    let some info := infos[j]? | return false
    unless D.signatures[i]? == some info.sig && r.originals[i]? == some j && r.plans[i]?.join.isSome == own &&
        (!own || (ts.fns[j]?.join.isSome && state.ids[j]?.join == some i)) do return false
    let front := info.sig.role == .entry && publicIds[i]?.getD false && src.code.isEmpty
    let (body,next) := (Pool.version ⟨ts,if own then .own else .borrow,
      if front then some src.params else none⟩ src).run state
    unless body == b do return false
    state := next
  return state.queue == copies && state.guarded == r.guarded
end MixedCoverage
