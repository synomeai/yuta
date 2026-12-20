import research.K70Borrow

namespace Research.K73
open Yuta.K7 Yuta.Mixed Yuta.K1 K70.Borrow

def fields (u v : Mode) := Ctx.bind (.bind .nil u key) v key
def ty (b c : Mode) : Term n := .sigma b c key key
def make (b c : Mode) : Term 2 := .pack (ty b c) (.var 1) (.var 0)
def body (b c : Mode) (k : Calls) : Term 4 :=
  .lam k .reuse key (.pack (ty c b) (.var 1) (.var 2))
def delayed (b c : Mode) (k : Calls) : Term 2 :=
  .split (make b c) (.pi k .reuse key (ty c b)) (body b c k)
def opened (b c : Mode) (k : Calls) : Term 2 :=
  unpack (body b c k) (.var 1) (.var 0)

def modes4 : List Mode := [.linear,.erased,.reuse,.ghostReuse]
def demand (Γ : Ctx n) (t : Term n) :=
  (scan (fun t => reduce 8 t) Γ t).map Prod.fst

-- Predict the demand of the substituted closure, then rescan the actual syntax.
def trial (u v b c : Mode) (k : Calls) : Bool := Id.run do
  let g := fields u v
  let src := delayed b c k
  let dst := opened b c k
  if (check 8 g src).isNone then return true
  let some d := demand (.bind (.bind g b key) c key) (body b c k) | return false
  let some e := demand g dst | return false
  let pred := act (bothMatrix (basis 1) (basis 0)) d
  return (compile 8 g dst).isSome && (compile 8 g src).isSome &&
    decide (∀ i j, (pred i).get j = (e i).get j)

def cases4 := modes4.flatMap fun u => modes4.flatMap fun v =>
  modes4.flatMap fun b => modes4.flatMap fun c =>
    [Calls.once,.many].map fun k => (u,v,b,c,k)

def failures := cases4.filter fun (u,v,b,c,k) => !(trial u v b c k)
def accepted := cases4.filter fun (u,v,b,c,k) => (check 8 (fields u v) (delayed b c k)).isSome

-- Reducing a pair can lower a reusable demand. Scanning the reduct differs
-- from charging the pair at its declared field maxima.
def dropRight : Term 2 := .split (make .reuse .reuse) key (.var 1)
def count (t : Term 2) := (demand (fields .reuse .reuse) t).map fun d => ((d 1).get 0,(d 0).get 0)
example : count dropRight = some (.many,.many) := rfl
example : count (reduce 8 dropRight) = some (1,0) := rfl

-- Compare actual executions after application; do not compare closure environments.
def invoke (t : Term 2) : Term 2 := .app t (.var 0)
def exampleRun (t : Term 2) (a : Nat) :=
  (compile 8 (fields .erased .reuse) (invoke t)).bind (run 12 [.atom a])
theorem noLeak (a : Nat) :
    exampleRun (delayed .erased .reuse .once) a = some (.pair (some (.atom a)) none) ∧
    exampleRun (opened .erased .reuse .once) a = some (.pair (some (.atom a)) none) :=
  ⟨rfl,rfl⟩
end Research.K73
