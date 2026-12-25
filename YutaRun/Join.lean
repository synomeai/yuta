import YutaRun.Case
import YutaLink.Join

namespace YutaRun.Join
open YutaCore YutaUsage YutaCore.Case ModuleBoundary ModuleBoundary.Join
variable {t : Family.Table} {h : Header t} {M : Motive h} {p q r : Port t}

-- A, B, C are opaque. No case rule is needed to check the caller.
def lin := Mode.pass .linear
def arrow : Term (n+3) := .pi .once lin (.var ⟨2,by omega⟩) (.var ⟨2,by omega⟩)
def applyBoth (body : Term 6) : Term 3 :=
  .lam .once lin (arrow (n := 0)) (.lam .once lin (arrow (n := 1))
    (.lam .once lin (.var 4) body))
def signature : Term 3 :=
  .pi .once lin (arrow (n := 0)) (.pi .once lin (arrow (n := 1))
    (.pi .once lin (.var 4) (.var 3)))
def caller := applyBoth (.app (.var 1) (.app (.var 2) (.var 0)))

def checkedCaller : E Code := do
  let c ← (YutaCheck.certify 32 (Family.params 3) caller signature).mapError reprStr
  let some k := emit c.val | throw "caller projection"
  return k

-- A packet takes a suspended handler per constructor. Only the selected
-- handler is forced, even when a constructor has no fields.
def send (k : Code) (args : List Code) := args.foldl Code.app (.app k .absent)

def packet (p : Port t) (j : Slot p.header) : Code :=
  let n := (Family.decl p.header.family).constructors.length
  let a := p.atSlot j
  let args := (List.finRange a.n).reverse.map fun i =>
    if (modes a.ctx i).live then Code.slot (n+i.val) else .absent
  (List.finRange n).foldr (fun _ => Code.lam true) (send (.slot (n-1-j.val)) args)

def handler (a : Interface) (body : Code) : Code :=
  .lam false ((List.finRange a.n).reverse.foldr
    (fun i k => .lam (modes a.ctx i).live k) body)

def receiver (p : Port t) (row : Slot p.header → Code) : Code :=
  let ks := (List.finRange (Family.decl p.header.family).constructors.length).map fun j =>
    handler (p.atSlot j) (row j)
  .lam true (ks.foldl Code.app (.slot 0))

def field (f : Switch p q) (j : Slot p.header) (i : Fin (q.atSlot (f j).dest).n) :
    E Code := do
  if !(modes (q.atSlot (f j).dest).ctx i).live then return .absent
  let some c := emit ((f j).send.plan i) | throw "edge projection"
  return c

def stageBody (f : Switch p q)
    (args : (j : Slot p.header) → Fin (q.atSlot (f j).dest).n → Code)
    (j : Slot p.header) : Code :=
  let a := q.atSlot (f j).dest
  send (handler a (packet q (f j).dest)) ((List.finRange a.n).reverse.map (args j))

def stage (f : Switch p q) : E Code := do
  let args ← Case.collect (F := fun j => Fin (q.atSlot (f j).dest).n → Code)
    fun j => Case.collect (F := fun _ => Code) (field f j)
  return receiver p (stageBody f args)

-- The index ties each intermediate interface to both adjacent stages.
inductive Path : Port t → Port t → Type where
  | done (p : Port t) : Path p p
  | step {p q r : Port t} (f : Switch p q) (tail : Path q r) : Path p r

def Path.follow {I : Interface} : {p q : Port t} → Path p q → Input I p → Input I q
  | _, _, .done _, a => a
  | _, _, .step f rest, a => rest.follow (move a f)

def Path.lower (k : Code) : {p q : Port t} → Path p q → E Code
  | _, _, .done _ => pure k
  | _, _, .step f rest => do
    let op ← checkedCaller
    return .app (.app op (← stage f)) (← rest.lower k)

theorem Path.substitute {I J : Interface} (u : Component J I)
    (path : Path p q) (a : Input I p) :
    path.follow (I := J) ⟨a.slot,chain u a.frame⟩ =
    ⟨(path.follow a).slot,chain u (path.follow a).frame⟩ := by
  induction path with
  | done => rfl
  | step f rest ih =>
    simp only [Path.follow]
    rw [← ih (move a f)]
    simp only [move,associative]

theorem Path.guarantee {I : Interface} (e : Elim h M)
    (path : Path p (port e)) (a : Input I p) :
    let c := exitAt e (path.follow a)
    Accepted I.ctx c.body c.output c.plan ∧
      ∀ i, (modes I.ctx i).live = false → c.plan.reads i = false :=
  ⟨ModuleBoundary.Case.Call.preserve _,ModuleBoundary.Case.Call.noLeak _⟩

def nodes : Code → Nat
  | .absent | .slot _ => 1
  | .lam _ b => 1 + nodes b
  | .app a b | .pair a b | .split a b => 1 + nodes a + nodes b

-- A replacement suffix changes total size by exactly its own size difference.
theorem Path.shared (path : Path p q) (k l x y : Code)
    (hx : path.lower k = .ok x) (hy : path.lower l = .ok y) :
    nodes x + nodes l = nodes y + nodes k := by
  induction path generalizing x y with
  | done =>
    simp [Path.lower] at hx hy
    injection hx
    injection hy
    subst x
    subst y
    omega
  | step f rest ih =>
    cases ho : checkedCaller <;> cases hf : stage f <;>
      cases hk : rest.lower k <;> cases hl : rest.lower l <;>
      simp [Path.lower,ho,hf,hk,hl,bind,Except.bind] at hx hy
    have eq := ih _ _ hk hl
    injection hx
    injection hy
    subst x
    subst y
    simp only [nodes]
    omega

structure Compiled (e : Elim h M) (path : Path p (port e)) where
  private mk ::
  code : Code

def terminal (e : Elim h M) (last : Case.Program e) : Code :=
  receiver (port e) last.code

def compile (e : Elim h M) (path : Path p (port e)) : E (Compiled e path) := do
  let last ← Case.compile e
  let k := terminal e last
  return ⟨← path.lower k⟩

def run {e : Elim h M} {h' : Header t} {M' : Motive h'} {s : Elim h' M'}
    {I : Interface} (fuel : Nat) {path : Path (port s) (port e)} (prog : Compiled e path)
    (env : List Value) (a : ModuleBoundary.Case.Call I s) : E Value := do
  let x ← Case.prepare fuel env a
  eval fuel x.frame (.app prog.code (packet (port s) x.slot))

end YutaRun.Join
