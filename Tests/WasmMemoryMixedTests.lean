import Tests.WasmMemoryTable
import Tests.WasmMemoryBorrow
import Yuta.Surface.WasmMemory.Mixed

open Surface.Wasm Memory Memory.Path LinearIR LinearIR.Rows.Multi Borrow Mixed Coverage
namespace MixedCoverage

def defs (D : Schema) : Pool.Shapes :=
  D.shapes.map fun (k,rs) => (k,rs.map fun r => r.map IR.Kind.root)

def field (D : Schema) (name : String) (j i : Nat) : Option String := do
  let rows ← D.shapes.lookup name
  let row ← rows[j]?
  let .data key false ← row[i]? | none
  some key

theorem projection (D : Schema) : Projected D (defs D) := by
  intro key
  unfold defs
  generalize D.shapes = shapes
  induction shapes with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨k,rs⟩ := x
    simp only [List.map_cons,List.lookup_cons]
    split <;> simp_all

theorem compatible (D : Schema) : Compatible D ⟨defs D,field D⟩ := by
  constructor
  · intro k rs hit
    exact (projection D k).trans (by rw [hit]; rfl)
  intro k rs j row i kind name hit a b edge
  change (kind.root <|> field D k j i) = some name at edge
  cases kind <;> simp [IR.Kind.root,field,hit,a,b] at edge
  next key own =>
    cases own <;> simp_all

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
  | _,_ => throw "spine code"

def returns (m : Mixed.Image) (i : Nat) (input output : List IR.Kind) :
    Except String (Evidence (Returns m i input output)) := do
  if ok : output.all (covered m.keys) = true then return ⟨.closed ok⟩
  let b := m.w.body i
  match (dependent := true) output with
  | [k,.data key false] =>
    let r := input.findIdx (· == .data key false)
    let arg ← need (input[r]? = some (.data key false) ∧ r < b.params) "shared slot"
    let known ← need (covered m.keys k = true) "first result"
    let test ← need (echo r 128 (tasks (b.code,b.last)) = true) "shared result changed"
    return ⟨.forward known.down arg.down.1 arg.down.2 test.down⟩
  | [.data key true] =>
    let some [[],[.data page false,_]] := m.D.shapes.lookup key | throw "spine shape"
    let shape ← need (m.D.shapes.lookup key = some [[],[.data page false,.data key true]]) "spine"
    let some rows := m.D.shapes.lookup page | throw "page"
    let blank ← need (m.D.shapes.lookup page = some rows ∧ rows[0]? = some []) "page shape"
    let code ← builds i 128 (tasks (b.code,b.last))
    return ⟨.rebuild shape.down blank.down.1 blank.down.2 code.down⟩
  | _ => throw s!"erased {i}"

def row (m : Mixed.Image) (i : Nat) (f : IR.Sig) : Option Pool.Signature → Prop
  | none => Borrow.Checked m.D f (m.w.body i) ∧
    ∃ n, Mixed.check m i n (m.publicAt i) (tasks ((m.w.body i).code,(m.w.body i).last)) = true
  | some sg => f.role ≠ .closure ∧ sg.args = f.args.map IR.Kind.root ∧ sg.result = f.result.map IR.Kind.root ∧
    Slots m.w i f.args (m.env i) ∧ Returns m i f.args f.result

def inspect (m : Mixed.Image) (i : Nat) (f : IR.Sig) :
    Except String (Evidence (row m i f m.w.fns[i]?.join)) := do
  match eq : m.w.fns[i]?.join with
  | none =>
    let b := m.w.body i
    let info := {(m.w.ctx i).info with sig := f}
    let ok ← BorrowCoverage.body m.D info b
    let gate ← need (Mixed.check m i 128 (m.publicAt i) (tasks (b.code,b.last)) = true) s!"gate {i}"
    return ⟨by rw [eq]; exact ⟨ok.down,128,gate.down⟩⟩
  | some sg =>
    let sig ← need (f.role ≠ .closure ∧ sg.args = f.args.map IR.Kind.root ∧
      sg.result = f.result.map IR.Kind.root) s!"signature {i}"
    let slots ← need (∀ p ∈ m.env i, p.1 < (m.w.body i).params ∧
      f.args[p.1]? = some (.data p.2 false)) s!"shared {i}"
    let known ← returns m i f.args f.result
    return ⟨by
      rw [eq]
      exact ⟨sig.down.1,sig.down.2.1,sig.down.2.2,fun r key h => slots.down (r,key) h,known.down⟩⟩

def certify (m : Mixed.Image) (proj : Projected m.D m.w.defs)
    (compat : Compatible m.D m.w.dataLayout) : Except String (Evidence (Mixed.Checked m)) := do
  let table ← checkedWorkers m.w m.env
  let valid ← checkedUnpack m.p m.w.abi
  let forward ← BorrowCoverage.forwarding m.w m.env
  let closed ← need (complete m.D m.keys = true) "keys"
  let rows ← allAt m.D.signatures.toList (fun i f => row m i f m.w.fns[i]?.join)
    fun i f _ => inspect m i f
  return ⟨⟨table.down,forward.down,valid.down,proj,compat,closed.down,
    by
      intro i f hit plain
      have ok := rows.down i f (by simpa using hit)
      rw [plain] at ok; exact ok,
    by
      intro i f sg hit copy
      have ok := rows.down i f (by simpa using hit)
      rw [copy] at ok; exact ok⟩⟩

deriving instance BEq for IR.Sig
deriving instance BEq for Ins
deriving instance BEq for Last
deriving instance BEq for Body

-- Replay numbering from an empty queue with only materialized workers
-- enabled. The active copies must be exactly the replayed suffix.
def replay (fs : Array Body) (exports : List (String × Nat)) (infos : Array IR.Info)
    (D : Schema) (r : Pool.Report) : Bool := Id.run do
  unless D.signatures.size == r.bodies.size && fs.size == infos.size && r.originals.size == r.bodies.size &&
      r.plans.size == r.bodies.size && fs.size ≤ r.bodies.size do return false
  let copies := r.originals.extract fs.size r.originals.size
  let fns := infos.mapIdx fun i info => if copies.contains i then Pool.ownership info else none
  let ts : Pool.Types := {defs := defs D, fns}
  let mut state : Pool.Copies := {}
  for (b,i) in r.bodies.toList.zipIdx do
    let own := decide (fs.size ≤ i)
    let some j := (if own then state.queue[i-fs.size]? else some i) | return false
    let some src := fs[j]? | return false
    let some info := infos[j]? | return false
    unless D.signatures[i]? == some info.sig && r.originals[i]? == some j && r.plans[i]?.join.isSome == own &&
        (!own || (ts.fns[j]?.join.isSome && state.ids.lookup j == some i)) do return false
    let front := info.sig.role == .entry && exports.any (·.2 == i) && src.code.isEmpty
    let (body,next) := (Pool.version ⟨ts,if own then .own else .borrow,
      if front then some src.params else none⟩ src).run state
    unless body == b do return false
    state := next
  return state.queue == copies && state.guarded == r.guarded
end MixedCoverage
