import K96.Model

namespace Yuta.K96
open K92

-- Host ABI. Only validated closures receive a live page. Authority is
-- checked separately by the host; the opaque tag alone grants nothing.
def atom (j : Nat) := Val.tag j []
def encode : Cell → Val
  | none => atom 0
  | some b => atom (b.toNat+1)
def encodeState (p : Page) := Val.tag 0 [atom 0,.tag 0 [encode p.1,encode p.2]]
def encodeRequest : Request → Val
  | .read k => .tag 0 [atom k.toNat]
  | .put k v yes => .tag 1 [atom k.toNat,atom v.toNat,atom yes.toNat]

def decodeCell : Val → Option Cell
  | .tag 0 [] => some none
  | .tag 1 [] => some (some false)
  | .tag 2 [] => some (some true)
  | _ => none
def decodeState : Val → Option Page
  | .tag 0 [.tag 0 [],.tag 0 [x,y]] => do return (← decodeCell x,← decodeCell y)
  | _ => none
def decodeReply : Val → Option Outcome
  | .tag 3 [] => some (some .written)
  | .tag 4 [] => some none
  | x => do return some (.found (← decodeCell x))

-- Outer none is interpreter/ABI failure. An ordinary refused write
-- is some (none, unchangedPage) and returns the linear state.
def invoke (f : Val) (p : Page) (x : Request) : Option (Outcome × Page) := do
  let .tag 0 [y,s] ← (run 160 [f,encodeState p,encodeRequest x]
    (.app (.app (.v 0) (.v 1)) (.v 2))).toOption | none
  return (← decodeReply y,← decodeState s)

def convert (f : Val) (p : Page) : Option Page := do
  decodeState (← (run 160 [f,encodeState p] (.app (.v 0) (.v 1))).toOption)

def expected (l : Layout) (p : Page) (x : Request) : Outcome × Page := (service l).step p x

def checks (l : Layout) (f : Val) := pages.all fun p => requests.all fun x =>
  decide (invoke f p x = some (expected l p x))
def migrates (a b : Layout) (f : Val) := pages.all fun p =>
  decide (convert f p = some (move a b p))

theorem allPages (p : Page) : p ∈ pages := by
  rcases p with ⟨_|(_|_),_|(_|_)⟩ <;> decide
theorem allRequests (x : Request) : x ∈ requests := by
  cases x with
  | read k => cases k <;> decide
  | put k v t => cases k <;> cases v <;> cases t <;> decide

theorem checked {l f} (h : checks l f = true) (p : Page) (x : Request) :
    invoke f p x = some (expected l p x) :=
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h p (allPages p)) x (allRequests x))

theorem migrated {a b f} (h : migrates a b f = true) (p : Page) :
    convert f p = some (move a b p) :=
  of_decide_eq_true (List.all_eq_true.mp h p (allPages p))

def replay (f : Val) (p : Page) : List Request → Option (List Outcome × Page)
  | [] => some ([],p)
  | x::xs => do
    let (y,s) ← invoke f p x
    let (ys,q) ← replay f s xs
    return (y::ys,q)

theorem replayChecked {l f} (h : checks l f = true) (p : Page) (xs : List Request) :
    replay f p xs = some (K95.trace (service l) p xs) := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih => simp [replay,checked h,ih,K95.trace]; rfl

theorem replacement {a b old new adapter}
    (ho : checks a old = true) (hn : checks b new = true)
    (hm : migrates a b adapter = true) (p : Page) (xs : List Request) :
    (convert adapter p).bind (fun q => replay new q xs) =
      (replay old p xs).map (Prod.map id (move a b)) := by
  rw [migrated hm,replayChecked ho]
  change replay new (move a b p) xs = some _
  rw [replayChecked hn,history]; rfl

end Yuta.K96
