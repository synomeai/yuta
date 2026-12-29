import Yuta.Surface.WasmMemory.MixedReturn
namespace Surface.Wasm.Memory.Path.LinearIR.Rows.Multi.Mixed
open Borrow
variable {args : List Operand}

def pass (defs : Pool.Shapes) (count : Option Nat) : Pool.Row → List Operand → Bool
  | [], [] => true
  | none::ks, _::xs => pass defs count ks xs
  | some k::ks, .const n::xs => Pool.immediate defs k n && pass defs count ks xs
  | some _::ks, .var v::xs => count.any (v < ·) && pass defs count ks xs
  | _, _ => false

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

def Image.publicAt (m : Image) (i : Nat) := m.D.signatures[i]?.any (·.role == .entry)

def gate (m : Image) (i : Nat) (front : Bool) (j : Nat) (xs : List Operand) : Bool :=
  match m.w.fns[j]?.join with
  | none => !m.publicAt j
  | some sg => pass m.w.defs none sg.args xs ||
    (front && (m.env j).isEmpty && pass m.w.defs (some (m.w.body i).params) sg.args xs)

def check (m : Image) (i : Nat) : Nat → Bool → List Task → Bool
  | 0, _, _ => false
  | n+1, _, .ins (.call _ j xs)::l => gate m i false j xs && check m i n false l
  | n+1, _, .ins (.switch _ cs ds)::l =>
    cs.all fun (code,ys) => check m i n false (code.map Task.ins ++ .join ds ys::l)
  | n+1, _, [.last (.switch _ cs)] => cs.all fun b => check m i n false (tasks b)
  | _+1, front, [.last (.call j xs)] => gate m i front j xs
  | _+1, _, [.last (.again _)] => !m.publicAt i
  | _+1, _, [.last _] => true
  | n+1, _, _::l => check m i n false l
  | _+1, _, [] => false

structure Checked (m : Image) : Prop where
  table : m.w.CheckedFor m.env
  forward : m.w.Forward m.env
  valid : m.p.Valid m.w.abi
  project : Projected m.D m.w.defs
  compat : Compatible m.D m.w.dataLayout
  closed : complete m.D m.keys = true
  plain : ∀ i f, m.D.signatures[i]? = some f → m.w.fns[i]?.join = none →
    Borrow.Checked m.D f (m.w.body i) ∧
    ∃ n, check m i n (m.publicAt i) (tasks ((m.w.body i).code,(m.w.body i).last)) = true
  copy : ∀ i f sg, m.D.signatures[i]? = some f → m.w.fns[i]?.join = some sg →
    f.role ≠ .closure ∧ sg.args = f.args.map IR.Kind.root ∧ sg.result = f.result.map IR.Kind.root ∧
    Slots m.w i f.args (m.env i) ∧ Returns m i f.args f.result

def Reg (m : Image) (h : Heap) := m.w.Registered h ∧ BoundedConstants m.w.defs h.start

inductive Ready (m : Image) : Workers.Point → Heap → Bank → List IR.Kind → Prop where
  | plain {i h ns vs f} (hit : m.D.signatures[i]? = some f) (ordinary : m.w.fns[i]?.join = none)
      (world : World h ns) (small : Small m.D h.start) (reg : Reg m h)
      (typed : Values m.D h.start ns f.args vs)
      (cap : f.role = .closure → ∃ v rest, vs = v::rest ∧ Borrow.Payload m.D h.start ns v f.captures)
      (first : m.publicAt i = true → h.entry = h.top) : Ready m (.enter i h vs) h ns f.result
  | worker {i h vs sg ns ss bs spent ks input}
      (boundary : m.w.FromBorrow i h vs sg m.w.dataLayout (m.env i) bs ss)
      (tuple : Tuple (layout m.w.defs) h.start bs (sg.args.map erased) vs spent)
      (old : Old h spent) (back : Backed h ns) (eq : bs.map publish = ns.map publish)
      (res : sg.result = ks.map IR.Kind.root) (known : Returns m i input ks)
      (values : Values m.D h.start bs input vs) :
      Ready m (.enter i h vs) h ns ks
  | running {i f s l ns front n} (hit : m.D.signatures[i]? = some f)
      (ordinary : m.w.fns[i]?.join = none) (a : Borrow.Inside m.D f s l ns)
      (reg : Reg m s.heap) (ok : check m i n front l = true)
      (first : front = true → s.heap.entry = s.heap.top) :
      Ready m (.run i s l) s.heap ns f.result

end Surface.Wasm.Memory.Path.LinearIR.Rows.Multi.Mixed
