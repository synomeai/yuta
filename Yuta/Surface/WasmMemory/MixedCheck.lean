import Yuta.Surface.WasmMemory.MixedReturn

open Yuta (Paired)
namespace Surface.Wasm.Memory.Path.LinearIR.Rows.Multi.Mixed
open Borrow
variable {args : List Operand}

theorem pass_guard {defs count row} (ok : pass defs count row args = true) :
    Paired (Guard defs count true) row args := by
  induction row generalizing args with
  | nil => cases args <;> first | exact .nil | contradiction
  | cons k ks ih =>
    cases args with
    | nil => cases k <;> simp [pass] at ok
    | cons x xs =>
      cases k <;> cases x <;> simp only [pass,Bool.and_eq_true] at ok
      all_goals first | exact .cons trivial (ih ok) | exact .cons ok.1 (ih ok.2) |
        exact .cons ⟨rfl,ok.1⟩ (ih ok.2)

structure CheckedOn (m : Image) (scope : Scope) : Prop where
  table : m.w.CheckedFor m.env
  forward : m.w.Forward m.env
  valid : m.p.Valid m.w.abi
  project : Projected m.D m.w.defs
  compat : Compatible m.D m.w.dataLayout
  closed : complete m.D m.keys = true
  closures : scope.indirect = true → ∀ i f, m.D.signatures[i]? = some f → f.role = .closure → scope.has i = true
  plain : ∀ i f, scope.has i = true → m.D.signatures[i]? = some f → m.w.fns[i]?.join = none →
    Borrow.Checked m.D f (m.w.body i) ∧
    ∃ n, check scope m i n (m.publicAt i) (tasks ((m.w.body i).code,(m.w.body i).last)) = true
  copy : ∀ i f sg, m.D.signatures[i]? = some f → m.w.fns[i]?.join = some sg →
    f.role ≠ .closure ∧ sg.args = f.args.map IR.Kind.root ∧ sg.result = f.result.map IR.Kind.root ∧
    Slots m.w i f.args (m.env i) ∧ References m i f.args f.result

abbrev Checked (m : Image) := CheckedOn m .all

def Reg (m : Image) (h : Heap) := m.w.Registered h ∧ BoundedConstants m.w.defs h.start

inductive Ready (m : Image) (scope : Scope) : Workers.Point → Heap → Bank → List IR.Kind → Prop where
  | plain {i h ns vs f} (allow : scope.has i = true) (hit : m.D.signatures[i]? = some f) (ordinary : m.w.fns[i]?.join = none)
      (world : World h ns) (small : Small m.D h.start) (reg : Reg m h)
      (typed : Values m.D h.start ns f.args vs)
      (cap : f.role = .closure → ∃ v rest, vs = v::rest ∧ Borrow.Payload m.D h.start ns v f.captures)
      (first : m.publicAt i = true → h.entry = h.top) : Ready m scope (.enter i h vs) h ns f.result
  | worker {i h vs sg ns ss bs spent f}
      (boundary : m.w.FromBorrow i h vs sg m.w.dataLayout (m.env i) bs ss)
      (tuple : Tuple (layout m.w.defs) h.start bs (sg.args.map erased) vs spent)
      (old : Old h spent) (back : Backed h ns) (eq : bs.map publish = ns.map publish)
      (hit : m.D.signatures[i]? = some f)
      (fixed : ∀ x ∈ bs, x.ptr < h.entry ∨ x.privateCell = false) (small : Small m.D h.start)
      (values : Values m.D h.start bs f.args vs) :
      Ready m scope (.enter i h vs) h ns f.result
  | running {i f s l ns front n} (hit : m.D.signatures[i]? = some f)
      (ordinary : m.w.fns[i]?.join = none) (a : Borrow.Inside m.D f s l ns)
      (reg : Reg m s.heap) (ok : check scope m i n front l = true)
      (first : front = true → s.heap.entry = s.heap.top) :
      Ready m scope (.run i s l) s.heap ns f.result

end Surface.Wasm.Memory.Path.LinearIR.Rows.Multi.Mixed
