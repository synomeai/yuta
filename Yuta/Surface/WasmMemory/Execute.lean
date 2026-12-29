import Yuta.Surface.WasmMemory.Effects

namespace Surface.Wasm.Memory.Path

abbrev Value := Nat × Nat
def eval (s : State) : Operand → Value
  | .const j => ((word j).val,0)
  | .var v => (s.val v,s.gen v)

-- Evaluate all sources before installing any destination.
def assign (s : State) (ds : List Nat) (ys : List Value) :=
  (ds.zip ys).foldl (fun t (v,x) => bind t v x.1 x.2) s

structure Request where
  id : Nat
  args : List Value
  indirect : Bool

abbrev Invoke := Heap → Request → RunM (Heap × List Value)

structure Context where
  info : IR.Info
  plan : PoolPlan
  invoke : Invoke
  grow : Grow := {}

-- The emitter looks up this key even on paths that logged no open.
def widths (plan : PoolPlan) (v r : Nat) :=
  ((plan.sites.find? (fun a => a.tag == v && a.root == r)).map (·.widths)).getD []

def setExp (c : Context) (s : State) (v : Nat) : Exp → RunM State
  | .bin op a b =>
    match op.run (eval s a).1 (eval s b).1 with
    | some x => .ok (bind s v x 0)
    | none => .error (.trap s.heap)
  | .make xs _ => build s v (xs.map fun a => (eval s a).1) c.grow
  | .tag (.var r) => openTag s v r (widths c.plan v r)
  | .load (.var r) off =>
    if off % 8 ≠ 0 then .error (.violation .bounds) else
    next (read s v r (off/8)) fun _ y => bind s v y (s.heap.epoch y)
  | _ => .error .unsupported

def request (s : State) (r : Nat) (xs : List Operand) : RunM Request :=
  match load s.heap (s.val r) 0 (s.gen r) with
  | .ok _ j => .ok ⟨j % limit,(.var r :: xs).map (eval s),true⟩
  | .trap t => .error (.trap t)
  | .violation e => .error (.violation e)

-- Wasm.lean:648-653. The root is read after assigning call results.
def release (c : Context) (s : State) (ds : List Nat) (root : Option Nat) : Result :=
  match root,ds with
  | some r,d::_ => callPtr s.heap (s.val r) (widths c.plan d r)
  | _,_ => .ok s.heap 0

def call (c : Context) (s : State) (ds : List Nat) (req : Request)
    (root : Option Nat) : RunM State :=
  match c.invoke s.heap req with
  | .error e => .error e
  | .ok (t,ys) =>
    let a := assign {barrier s with heap := t} ds ys
    next (release c a ds root) fun u _ => {a with heap := u}

-- A continuation for an inner switch includes its simultaneous join.
inductive Task where
  | ins (i : Ins)
  | join (ds : List Nat) (xs : List Operand)
  | last (e : Last)

inductive Exit where
  | give (ys : List Value)
  | tail (req : Request)
  | again (ys : List Value)

def tasks (b : List Ins × Last) := b.1.map Task.ins ++ [.last b.2]

-- A tail call or back edge ends this activation's path. No post-call park.
inductive Step (c : Context) (s : State) : List Task → State → List Task → Prop where
  | set {v e t k} (ok : setExp c s v e = .ok t) :
      Step c s (.ins (.set v e)::k) t k
  | direct {ds id xs t k}
      (ok : call c s ds ⟨id,xs.map (eval s),false⟩ none = .ok t) :
      Step c s (.ins (.call ds id xs)::k) t k
  | indirect {ds r xs req t k} (get : request s r xs = .ok req)
      (ok : call c s ds req (some r) = .ok t) :
      Step c s (.ins (.callPtr ds (.var r) xs)::k) t k
  | choose {w cs ds code ys k}
      (hit : cs[branch cs.length (eval s w).1]? = some (code,ys)) :
      Step c s (.ins (.switch w cs ds)::k) (arm c.info s w (branch cs.length (eval s w).1))
        (code.map Task.ins ++ .join ds ys :: k)
  | join {ds xs k} :
      Step c s (.join ds xs::k) (assign s ds (xs.map (eval s))) k
  | endCase {w cs b} (hit : cs[branch cs.length (eval s w).1]? = some b) :
      Step c s [.last (.switch w cs)] (arm c.info s w (branch cs.length (eval s w).1)) (tasks b)

inductive Steps (c : Context) : State → List Task → State → List Task → Prop where
  | nil {s k} : Steps c s k s k
  | cons {s k t l u m} (one : Step c s k t l) (rest : Steps c t l u m) : Steps c s k u m

inductive Finish (s : State) : Last → Exit → Prop where
  | give {xs} : Finish s (.give xs) (.give (xs.map (eval s)))
  | again {xs} : Finish s (.again xs) (.again (xs.map (eval s)))
  | tail {id xs} : Finish s (.call id xs) (.tail ⟨id,xs.map (eval s),false⟩)
  | indirect {r xs req} (ok : request s r xs = .ok req) :
      Finish s (.callPtr (.var r) xs) (.tail req)

def Run (c : Context) (f : Body) (s t : State) (out : Exit) :=
  ∃ e, Steps c s (tasks (f.code,f.last)) t [.last e] ∧ Finish t e out

end Surface.Wasm.Memory.Path
