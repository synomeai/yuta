import Yuta.Surface.WasmMemory.Backing
import Yuta.Surface.WasmMemory.Prefix

namespace Surface.Wasm.Memory.Path
open Pool

def arg (u : View) : Operand → Value
  | .const n => ((word n).val,0)
  | .var v => (u.val v,u.gen v)

def directReq (u : View) (id : Nat) (xs : List Operand) : Request :=
  ⟨id,xs.map (arg u),false⟩

def ptrReq (u : View) (r : Nat) (xs : List Operand) (j : Word) : Request :=
  ⟨j.val % limit,(.var r::xs).map (arg u),true⟩

structure Interface where
  boundary : Boundary
  required : List Nat
  accepts : Heap → Bank → Request → Prop
  post : Heap → Bank → Request → Heap → List Value → Bank → Prop

structure Receipt where
  values : List Value := []
  bank : Bank := []

-- Failure may also mean exhaustion or an unsupported operation.
structure CallEffects (api : Interface) (invoke : Invoke) : Prop where
  success : CallSpec api.boundary invoke
  unpack : Unpack invoke
  sizes : ∀ {h req t ys}, invoke h req = .ok (t,ys) → t.sizes = h.sizes
  excludes : ∀ {h ns req v}, Good h → Backed h ns → api.accepts h ns req →
    invoke h req ≠ .error (.violation v)
  returned : ∀ {h ns req t ys}, Good h → Backed h ns → api.accepts h ns req →
    req.indirect = false → invoke h req = .ok (t,ys) → ∃ bs, Backed t bs ∧ api.post h ns req t ys bs

-- The abstract bank tracks allocation, forgetting and call transfer.
-- Neither the next free lists nor the next memory are inspected here.
def update (plan : PoolPlan) (_api : Interface) (u : View) (ns : Bank)
    (v : View) (answers : Receipt) : List Task → Bank
  | .ins (.set d (.make xs _))::_ =>
    freshCell (v.val d) (v.gen d) (xs.map fun x => (arg u x).1) :: ns
  | .ins (.set d (.tag (.var r)))::_ =>
    if u.entry ≤ u.val r ∧ widths plan d r ≠ [] then removeAt ns (u.val r) else ns
  | .ins (.call ..)::_ => answers.bank
  | .ins (.callPtr _ (.var r) _)::_ =>
    if u.entry ≤ u.val r then removeAt ns (u.val r) else ns
  | _ => ns

def Needs (api : Interface) (u : View) (ns : Bank) (a : Facts) : List Task → Prop
  | .ins (.set _ (.tag (.var r)))::_ => a.scalar (.var r) = true → ScalarBox u ns r
  | .ins (.set _ (.make xs _))::_ => 0 < xs.length ∧ xs.length < limit
  | .ins (.call _ id xs)::_ => ∀ h : Heap, h.start = u.start → h.entry = u.entry →
      Good h → Backed h ns → api.required ⊆ h.sizes → api.accepts h ns (directReq u id xs)
  | .ins (.callPtr _ (.var r) xs)::_ =>
    ∀ x ∈ ns, Ref u r x → ∀ j data, x.data = j::data → ∀ h, api.accepts h ns (ptrReq u r xs j)
  | _ => True

structure Shape (ts : Types) (api : Interface) (a : Facts) (k : List Task)
    (u : View) (ns : Bank) : Prop where
  forest : Forest ts.defs u a ns
  fields : ∀ v r off kind, a.fields.lookup v = some (r,off,kind) → Field ts.info u ns v r off
  operands : Needs api u ns a k

-- Labels describe locals, logical cells and pending projections, with no
-- access to mem, free, epoch or outside. Transfer is a local typing
-- obligation for the optimized IR; it does not require the next heap
-- to be valid or the current instruction to have a successful step.
abbrev Label := Facts → List Task → View → Bank → Prop

def Answer (api : Interface) (c : Context) (s : State) (ns : Bank) (ys : Receipt) : List Task → Prop
  | .ins (.call _ id xs)::_ => ∃ t, c.invoke s.heap (directReq (view s) id xs) = .ok (t,ys.values) ∧
      api.required ⊆ s.heap.sizes ∧ Backed t ys.bank ∧ api.post s.heap ns (directReq (view s) id xs) t ys.values ys.bank
  | _ => ys = {}

structure Typing (ts : Types) (c : Context) (api : Interface) (mark : Label) : Prop where
  shape : ∀ {a k u ns}, mark a k u ns → Shape ts api a k u ns
  transfer : ∀ {a k s ns b t l ys}, mark a k (view s) ns →
    Safe c s → Backed s.heap ns → Step c s k t l → audit ts a s k = .ok b → Answer api c s ns ys k →
    mark b l (view t) (update c.plan api (view s) ns (view t) ys k)

structure Corresponds (c : Context) (mark : Label) (a : Facts) (k : List Task)
    (s : State) (ns : Bank) : Prop where
  safe : Safe c s
  assigned : mark a k (view s) ns
  placed : Backed s.heap ns
  registered : c.plan.sizes ⊆ s.heap.sizes

end Surface.Wasm.Memory.Path
