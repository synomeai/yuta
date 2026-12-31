import research.OneRule.Proofs

/- Separate from the proofs. Test the actual Term evaluator, including two
   simultaneous states and all four Boolean callbacks. -/
namespace Samples
open OneRule
inductive Name where | start | tick | see | each
abbrev st : Ty Unit := .hole ()
abbrev bit : Ty Unit := .data Bool
abbrev sig : Spec Unit := ⟨Name, fun
  | .start => st
  | .tick => .arrow st st
  | .see => .arrow st (.arrow st bit)
  | .each => .arrow st (.arrow (.arrow st bit) bit)⟩

def atBit (n i : Nat) := n.testBit i
def table (n : Nat) (x : Bool) := atBit n x.toNat
def idx (x y : Bool) := 2*x.toNat + y.toNat
def two (n : Nat) (x y : Bool) := atBit n (idx x y)
def high (n : Nat) (x : Bool) (k : Bool → Bool) :=
  atBit n (4*x.toNat + idx (k false) (k true))
structure Ops where
  start : Bool
  tick : Nat
  see : Nat
  each : Nat
  valid : Nat

def version (v : Ops) : Version sig where
  X _ := Bool
  run := fun
    | .start => v.start
    | .tick => table v.tick
    | .see => two v.see
    | .each => high v.each
  Valid _ s := table v.valid s = true

def bs := [false,true]
def allR (r : Nat) (f : Bool → Bool → Bool) :=
  bs.all fun x => bs.all fun y => !two r x y || f x y

-- Finite truth tables for closed, moved and keeps. No use of the theorems.
def good (v w : Ops) (r m : Nat) : Bool :=
  two r v.start w.start &&
  (bs.all fun x => !table v.valid x || two r x (table m x)) &&
  allR r fun x y => table v.valid x && table w.valid y &&
    two r (table v.tick x) (table w.tick y) &&
    (allR r fun a b => two v.see x a == two w.see y b) &&
    (List.range 4).all fun k => (List.range 4).all fun l =>
      !(allR r fun a b => table k a == table l b) ||
        high v.each x (table k) == high w.each y (table l)

abbrev G := [st, st]
abbrev StateTerm := Term sig G st
abbrev Client := Term sig G bit
def tick {g} (x : Term sig g st) : Term sig g st := .app (Versioned.Term.use (S := sig.fixed) Name.tick) x
def see {g} (x y : Term sig g st) : Term sig g bit := .app (.app (Versioned.Term.use (S := sig.fixed) Name.see) x) y
def start : Term sig [] st := Versioned.Term.use (S := sig.fixed) Name.start
def made := [start, tick start, tick (tick start)]
def seeds : List StateTerm := [.here, .there .here, Versioned.Term.use (S := sig.fixed) Name.start]
def clients : List Client :=
  let ss := seeds ++ seeds.map tick
  ss.flatMap fun x => ss.flatMap fun y =>
    let b := see x y
    let k : Term sig G (.arrow st bit) := .lam (see .here (.there y))
    [b, .app k x, .app (.app (Versioned.Term.use (S := sig.fixed) Name.each) x) k,
     .snd (.pack x b), .cases b (fun a => if a then see y x else .val true),
     see (.fst (.pack (tick x) b)) y]

def compareClients (v w : Ops) (m : Nat) : Bool :=
  let a := version v
  let b := version w
  made.all fun s => made.all fun t =>
    let e : Env a.X (states [(),()]) := (eval a s (),eval a t (),())
    let e' := moveAll (V := a) (W := b) (fun _ => table m) [(),()] e
    clients.all fun c => (eval a c e : Bool) == (eval b c e' : Bool)

-- A fixed seed, using the high bits of successive 32-bit draws.
def draw (s : Nat) := (1664525*s + 1013904223) % 4294967296
def sample (s : Nat) : Ops :=
  let n := s / 256
  ⟨atBit n 0, n / 2 % 4, n / 8 % 16, n / 128 % 256, n / 32768 % 4⟩

def run (n : Nat) : IO Unit := do
  let mut seed := 72069
  let mut passed := 0
  let mut branching := 0
  let mut changed := 0
  for _ in [:n] do
    seed := draw seed
    let v := sample seed
    seed := draw seed
    let w := sample seed
    seed := draw seed
    let r := seed / 65536 % 16
    let m := seed / 1048576 % 4
    if good v w r m then
      passed := passed+1
      if (two r false false && two r false true) || (two r true false && two r true true) then
        branching := branching+1
      if v.start != table m v.start then changed := changed+1
      unless compareClients v w m do throw (IO.userError s!"mismatch at {seed}")
  if passed == 0 || changed == 0 then throw (IO.userError "insufficient coverage")
  IO.println s!"draws {n}, passed {passed}, branching {branching}, changed start {changed}, clients {clients.length}, comparisons {passed*9*clients.length}"

end Samples
def main : IO Unit := Samples.run 1000000
