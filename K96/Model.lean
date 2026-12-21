import K96.Program
namespace Yuta.K96

abbrev Cell := Option Bool
abbrev Page := Cell × Cell
inductive Request where
  | read (key : Bool)
  | put (key value accepted : Bool)
  deriving Repr, DecidableEq
inductive Reply where
  | found (x : Cell)
  | written
  deriving Repr, DecidableEq
abbrev Outcome := Option Reply

def atKey (p : Page) (k : Bool) := if k then p.2 else p.1
def update (p : Page) (k v : Bool) : Page :=
  if k then (p.1,some v) else (some v,p.2)

def spec : Page → Request → Outcome × Page
  | p,.read k => (some (.found (atKey p k)),p)
  | p,.put k v true => (some .written,update p k v)
  | p,.put _ _ false => (none,p)

theorem writeRead (p : Page) (k v : Bool) :
    spec (spec p (.put k v true)).2 (.read k) =
      (some (.found (some v)),update p k v) ∧
    atKey (update p k v) (!k) = atKey p (!k) := by
  cases k <;> exact ⟨rfl,rfl⟩

theorem retry (p : Page) (k v : Bool) :
    spec p (.put k v false) = (none,p) ∧
    spec (spec p (.put k v false)).2 (.put k v true) = spec p (.put k v true) :=
  ⟨rfl,rfl⟩

def transform (l : Layout) (s : Page) : Page :=
  let mapCell := fun x : Cell => if l.flip then x.map (!·) else x
  if l.swap then (mapCell s.2,mapCell s.1) else (mapCell s.1,mapCell s.2)

theorem inverse (l : Layout) (s : Page) : transform l (transform l s) = s := by
  rcases l with ⟨_|_,_|_⟩ <;> simp [transform,Option.map_map,Function.comp_def]

def move (a b : Layout) (p : Page) := transform b (transform a p)
def service (l : Layout) : K95.Service Request Reply where
  State := Page
  step p x := Prod.map id (transform l) (spec (transform l p) x)

def upgrade (a b : Layout) : K95.Refinement (service a) (service b) where
  migrate := move a b
  square p x := by
    change Prod.map id (transform b) (spec (transform b (move a b p)) x) =
      Prod.map id (move a b) (Prod.map id (transform a) (spec (transform a p) x))
    simp [move,inverse,Prod.map]

theorem history (a b : Layout) (s : Page) (xs : List Request) :
    K95.trace (service b) (move a b s) xs =
      Prod.map id (move a b) (K95.trace (service a) s xs) :=
  K95.preserved (upgrade a b) s xs

def cells : List Cell := [none,some false,some true]
def pages : List Page := cells.flatMap fun a => cells.map fun b => (a,b)
def requests : List Request :=
  [false,true].flatMap fun k => .read k ::
    [false,true].flatMap fun v => [Request.put k v false,.put k v true]

end Yuta.K96
