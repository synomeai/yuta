import Surface.Link

/-! `UK3.weave` accepts a link without inferring any body again. This checks
the outcome the long way: the whole linked program must pass `World.audit`,
which infers every declaration from the start (UK-H21). With `long`, the code
generator is checked too; compile this file for that. -/
namespace OneLink
open Surface UK2

def programs : List (String × List String) := [
  ("Frame",["Spec","Direct"]),("Frame",["Spec","Routed"]),
  ("Lending",["Spec","Promise","Slots"]),("Lending",["Spec","Promise","Slips"]),
  ("Queue",["Spec","Chain","Client"]),("Queue",["Spec","Tagged","Client"]),
  ("Policy",["Spec","Low"]),("Policy",["Spec","High"]),("Policy",["Spec","Recent"]),
  ("Format",["Spec","Direct"]),("Format",["Spec","Rebuild"]),
  ("Sort",["Spec","Direct","Order"]),("Machine",["Spec","Counter"]),
  ("Ring",["Spec","Rotation","Proof"]),("Box",["Spec","Twice","Client"])]

def check (dir : String) (names : List String) : IO Nat := do
  let mut all := []
  for n in names do
    let path := s!"Examples/One/{dir}/{n}.yuta"
    all := all ++ (← IO.ofExcept (parse path (← IO.FS.readFile path)))
  let parts ← IO.ofExcept (splitParts all)
  let (w,placed) ← IO.ofExcept (link (← IO.ofExcept (order (parts.filterMap (·.spec)) (parts.length+1) parts [])))
  unless placed.any (!·.globals.isEmpty) do throw (IO.userError s!"{dir}: nothing linked")
  match w.audit with
  | .ok _ => return w.env.globals.length
  | .error m => throw (IO.userError s!"{dir} {names} linked, but {m}")

/-- The proof numbers its equations before the Spec does, so `=#0` is an
equation of bits in one part and of numbers in the other. -/
def numbered := "Proof RealOk : Two for Real {
  law paired: (On, Off) == (On, Off) { refl }
  law sized { refl }
}
Library Base { data Nat { Z; S(Nat); } data Bit { On; Off; } }
Spec Two {
  use Base;
  type State;
  fn start: State;
  fn both(once s: State): (Nat, Nat);
  law sized: both(start) == (Z, Z);
}
Impl Real : Two {
  type State { Here; }
  fn start { Here }
  fn both(s) { match s { Here => (Z, Z); } }
}
Library Use {
  use Two;
  use Base;
  law again: both(start) == (Z, Z) { sized }
}"

/-- Linking makes the law `same` at the type `Coin`, which only `Use` knows.
Its proof names the coin twice, so nothing may count its uses. -/
def uncounted := "Library Base { data Bit { No; Yes; } }
Spec Cell {
  type Box[T];
  fn wrap[T](x: T): Box[T];
  fn turn[T](b: Box[T]): Box[T];
  law same[T](once b: Box[T]): turn(b) == b;
}
Impl One : Cell {
  type Box[T] { Box(T); }
  fn wrap[T](x) { Box(x) }
  fn turn[T](b) { match b { Box(x) => Box(x); } }
}
Proof OneOk : Cell for One {
  law same[T](b) { match b { Box(x) => refl; } }
}
Library Use {
  use Cell;
  use Base;
  type Coin { Coin(Bit); }
  law coin(once c: Coin): turn(wrap(c)) == wrap(c) { same(wrap(c)) }
}"

/-- `reply` and `hold` are written over the hole `step`. `Cl` knew only the
hole and `Hp` knew what fills it, so the two write them differently. -/
def shared := "Spec P {
  data B { A; C; }
  data State;
  fn start: State;
  fn step(s: State): (B, State);
  fn reply(s: State): B { let (r, t) = step(s); r }
  fn hold(ghost s: State, h: reply(s) == C): reply(s) == C { h }
  law keep(ghost s: State): reply(s) == C;
}
Impl H : P {
  data State { S0; }
  fn start { S0 }
  fn step(s) { (C, S0) }
}
Proof Hp : P for H { law keep(s) { refl } }
Library Cl { use P; fn first: B { reply(start) } 
  law again(ghost s: State): reply(s) == C { hold(s, keep(s)) } }"
end OneLink

def main (args : List String) : IO Unit := do
  let mut count := 0
  let programs := OneLink.programs ++ if args == ["long"] then [("Codegen",["Spec","Direct","Proof"])] else []
  for (dir,names) in programs do count := count + (← OneLink.check dir names)
  for text in [OneLink.numbered,OneLink.uncounted,OneLink.shared] do
    let w ← IO.ofExcept (do return Surface.Built.world (← Surface.build (← Surface.parse "text" text)) : Except String Surface.World)
    IO.ofExcept w.audit
    if text == OneLink.uncounted && !w.unspent.any (·.1 == "OneOk.same[Use.Coin]") then
      throw (IO.userError s!"no uncounted law was made: {w.unspent.map (·.1)}")
  IO.println s!"linked programs: {programs.length}, declarations checked again: {count}"
