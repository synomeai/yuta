import Yuta.Surface.Syntax

namespace Surface.Meaning

/-- Source interpretation has its own traversal of the import graph. It
uses no elaboration tables. Candidate order has no semantic significance. -/
def opened (m : Module) : List String :=
  m.items.filterMap (fun | .use _ x => some x | _ => none) ++ m.via.toList ++ m.of.toList

def near (all : List Module) : Nat → List String → List String
  | 0,ms => ms
  | n+1,ms => near all n (ms ++ (ms.flatMap fun x =>
      ((all.find? (·.name == x)).map opened).getD []).filter (!ms.contains ·)).eraseDups

/-- A stationary round cannot reveal a new provider later. Compare lists,
including their order and multiplicity, even for arbitrary starting names. -/
def round (all : List Module) (ms : List String) :=
  (ms ++ (ms.flatMap fun x =>
      ((all.find? (·.name == x)).map opened).getD []).filter (!ms.contains ·)).eraseDups

def untilStable (all : List Module) : Nat → List String → List String
  | 0,ms => ms
  | n+1,ms =>
    let more := round all ms
    if more == ms then ms else untilStable all n more

theorem stationary (all ms) (h : round all ms = ms) (n) : near all n ms = ms := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change near all n (round all ms) = ms
    rw [h,ih]

@[csimp] theorem near_eq : @near = @untilStable := by
  funext all n ms
  induction n generalizing ms with
  | zero => rfl
  | succ n ih =>
    by_cases h : round all ms = ms
    · rw [stationary _ _ h]
      simp [untilStable,h]
    · change near all n (round all ms) = _
      simp [untilStable,h,ih]

def rounds (all : List Module) : Nat → List String → List String × Nat
  | 0,ms => (ms,0)
  | n+1,ms =>
    let more := round all ms
    if more == ms then (ms,1) else
      let r := rounds all n more
      (r.1,r.2+1)

theorem rounds_ok (all n ms) :
    (rounds all n ms).1 = untilStable all n ms ∧
    (rounds all n ms).2 ≤ if round all ms = ms then 1 else n := by
  induction n generalizing ms with
  | zero => simp [rounds,untilStable]
  | succ n ih =>
    by_cases h : round all ms = ms
    · simp [rounds,untilStable,h]
    have ⟨a,b⟩ := ih (round all ms)
    simp [rounds,untilStable,h,a]
    split at b
    · cases n with
      | zero => simp [rounds]
      | succ => omega
    · exact b

def only : List α → Option α
  | [a] => some a
  | _ => none

theorem onlyMem {xs : List α} {a} (h : only xs = some a) : a ∈ xs := by
  unfold only at h
  split at h
  · cases h; exact .head _
  · cases h

/-- Independent interpretation on parsed modules. A declaration of the
current module wins. Else compare all providers, counting a filled Spec
and the implementation of that name only once. -/
def named (all : List Module) (home x : String) (pick : String → Item → Option α) : Option (String × α) := do
  let m ← all.find? (·.name == home)
  if let some d := m.items.findSome? (pick (bare home x)) then return (home,d)
  let offers := (near all all.length [home]).filterMap fun k => do
    let n ← all.find? (·.name == k)
    let pick := pick (bare k x)
    let i ← n.items.find? fun i => (pick i).isSome
    let hole := match i with
      | .fn d => d.body.isNone
      | .data d => d.ctors.isNone
      | _ => false
    return (n, hole, ← pick i)
  only (offers.filterMap fun (n,hole,d) =>
    if hole && offers.any (fun o => o.1.of == some n.name) then none else some (n.name,d))

/-- The module that fills a hole of `spec`. -/
def filler (all : List Module) (spec : String) (pick : Item → Option α) : Option (String × α) :=
  only (all.filterMap fun m =>
    if m.of == some spec then (m.items.findSome? pick).map (m.name,·) else none)

def fnItem (x : String) : Item → Option FnDecl
  | .fn d => if d.name == x then some d else none
  | _ => none

def dataItem (x : String) : Item → Option DataDecl
  | .data d => if d.name == x then some d else none
  | _ => none

/-- The declaration whose body runs. -/
def body (all : List Module) (home x : String) : Option (String × FnDecl) := do
  let (m,d) ← named all home x fnItem
  if d.body.isSome then return (m,d) else filler all m (fnItem d.name)

end Surface.Meaning
