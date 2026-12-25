import YutaLink.Case
import YutaRun.Machine

namespace YutaRun.Case
open YutaCore YutaUsage YutaCore.Case ModuleBoundary ModuleBoundary.Case

variable {t : Family.Table} {h : Header t} {M : Motive h} {e : Elim h M} {I : Interface}

-- Compile every branch before the scrutinee is available. The proof is
-- erased. No motive or source term is needed for dispatch.
structure Program (e : Elim h M) where
  code : Slot h → Code
  emitted : ∀ j, emit (e.arm j).plan = some (code j)

def collect {F : Fin n → Type} (f : (i : Fin n) → E (F i)) :
    E ((i : Fin n) → F i) :=
  match n with
  | 0 => .ok fun i => Fin.elim0 i
  | _+1 => do
    let x ← f 0
    let xs ← collect fun i => f i.succ
    return Fin.cases x xs

def compile (e : Elim h M) : E (Program e) := do
  let cs ← collect (F := fun j => {c // emit (e.arm j).plan = some c}) fun j =>
    match emit (e.arm j).plan with
    | none => throw s!"non-runtime branch {j.val}"
    | some c => pure ⟨c,rfl⟩
  return ⟨fun j => (cs j).val,fun j => (cs j).property⟩

structure Packet (h : Header t) where
  private mk ::
  slot : Slot h
  frame : List Value

def load (fuel : Nat) (env : List Value) (a : Call I e) (j : Fin (face e a.slot).n) :
    E Value := do
  if (modes (face e a.slot).ctx j).live then
    let some c := emit (a.frame.plan j) | throw "missing runtime field"
    let v ← eval fuel env c
    if let .absent := v then throw "empty runtime field"
    return v
  return .absent

theorem load_erased (fuel : Nat) (env : List Value) (a : Call I e)
    (j : Fin (face e a.slot).n) (off : (modes (face e a.slot).ctx j).live = false) :
    load fuel env a j = .ok .absent := by simp [load,off]; rfl

-- Evaluate arguments strictly in declaration order, retaining an empty
-- marker at every erased slot. The VM numbers the newest slot first.
def prepare (fuel : Nat) (env : List Value) (a : Call I e) : E (Packet h) := do
  unless env.length == I.n do throw "wrong input scope"
  let args ← (List.finRange (face e a.slot).n).reverse.mapM (load fuel env a)
  return ⟨a.slot,args.reverse⟩

def dispatch (fuel : Nat) (p : Program e) (x : Packet h) :=
  eval fuel x.frame (p.code x.slot)

def run (fuel : Nat) (p : Program e) (env : List Value) (a : Call I e) : E Value := do
  dispatch fuel p (← prepare fuel env a)

end YutaRun.Case
