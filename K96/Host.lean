import K96.Validate
namespace Yuta.K96
open K92 K93

-- The checked closure and its specification are kept together.
structure Engine (l : Layout) where
  code : Val
  valid : checks l code = true

structure Adapter (a b : Layout) where
  code : Val
  valid : migrates a b code = true

def engine (l : Layout) : Option (Engine l) := do
  let f ← (compile storeClient (selectLayout l)).toOption
  if h : checks l f = true then some ⟨f,h⟩ else none

def adapter (a b : Layout) : Option (Adapter a b) := do
  let f ← (compile migrationClient (transition a b)).toOption
  if h : migrates a b f = true then some ⟨f,h⟩ else none

-- Pure serialized host model. Only the host owns the current disk.
-- Credentials contain no bytes and never grant access on their own.
structure Disk where
  id : Nat
  location : Nat
  epoch : Nat
  format : Layout
  bytes : Page
  held : List Nat := []
  deriving Repr, DecidableEq

def Disk.lease (d : Disk) : Lease := ⟨d.id,d.location,d.epoch⟩
def Disk.world (d : Disk) : World :=
  ⟨d.id,fun i => if i == d.location then some d.epoch else none,d.held⟩

structure Handle (l : Layout) where
  target : Lease
  program : Engine l

inductive Fault where
  | unavailable (why : Failure)
  | format
  | invalidReturn
  | interrupted
  deriving BEq

-- Acquire before supplying the live page. A successful call must return
-- the opaque field and the full page. Restore the previous held list.
def access {α : Type} (d : Disk) (target : Lease) (l : Layout)
    (op : Page → Option (α × Page)) : Except Fault (α × Disk) := do
  let busy ← (reserve d.world target).mapError Fault.unavailable
  if d.format != l then throw .format
  let some (out,p) := op d.bytes | throw .invalidReturn
  return (out,{d with bytes := p, held := busy.held.tail})

def runRequest {l} (h : Handle l) (d : Disk) (r : Request) :=
  access d h.target l (fun p => invoke h.program.code p r)

-- Failure publishes no disk. The caller commits only the success branch.
def switchTo {a b} (h : Handle a) (d : Disk) (f : Adapter a b)
    (new : Engine b) (interrupt := false) : Except Fault (Handle b × Disk) := do
  let (_,out) ← access d h.target a (fun p => do return ((),← convert f.code p))
  if interrupt then throw .interrupted
  let next := {out with epoch := d.epoch + 1,format := b}
  return (⟨next.lease,new⟩,next)

theorem allowedHere (d : Disk) (free : d.location ∉ d.held) :
    reserve d.world d.lease = .ok {d.world with held := d.location :: d.held} := by
  apply (reserveExact ..).mpr
  simp [Allowed,Disk.world,Disk.lease,free]

theorem returnsPage (d : Disk) (free : d.location ∉ d.held) (e : Engine d.format)
    (x : Request) :
    runRequest ⟨d.lease,e⟩ d x =
      .ok ((expected d.format d.bytes x).1,
        {d with bytes := (expected d.format d.bytes x).2}) := by
  unfold runRequest access
  rw [allowedHere d free]
  simp only [checked e.valid]
  cases d with
  | mk id loc epoch l p held =>
    rcases l with ⟨_|_,_|_⟩ <;> rfl

theorem refused (d : Disk) (free : d.location ∉ d.held) (e : Engine d.format)
    (k v : Bool) :
    runRequest ⟨d.lease,e⟩ d (.put k v false) = .ok (none,d) := by
  rw [returnsPage d free e]
  simp [expected,service,spec,Prod.map,inverse]

theorem oldRejected (d : Disk) (e : Engine l) (p : Page) (b : Layout) (x : Request) :
    runRequest ⟨d.lease,e⟩ {d with epoch := d.epoch+1,format := b,bytes := p} x =
      .error (.unavailable (.stale d.lease)) := by
  unfold runRequest access
  simp [reserve,Disk.lease,Disk.world]
  rfl
end Yuta.K96

namespace Yuta.K96
theorem committed (d : Disk) (free : d.location ∉ d.held)
    (old : Engine d.format) (new : Engine b) (f : Adapter d.format b) :
    let next := {d with epoch := d.epoch+1,format := b,bytes := move d.format b d.bytes}
    switchTo ⟨d.lease,old⟩ d f new = .ok (⟨next.lease,new⟩,next) := by
  unfold switchTo access
  rw [allowedHere d free]
  simp only [migrated f.valid]
  cases d with
  | mk id loc epoch l p held =>
    rcases l with ⟨_|_,_|_⟩ <;> rfl
end Yuta.K96
