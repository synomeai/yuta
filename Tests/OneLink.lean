import Yuta.Surface.Reread

/-! Linking compares the types of what fills the holes, and does not check the
declarations again (`OneContext.linkAll`). This checks the outcome the long
way: every entry of the linked program must be accepted from the start.
With `long`, the code generator is checked too; compile this file for that. -/
namespace OneLink
open Surface UK2

def programs : List (String × List String) := [
  ("Frame",["Spec","Direct"]),("Frame",["Spec","Routed"]),
  ("Loans",["Spec","Shelf","Promises"]),("Loans",["Spec","Slips","Promises"]),
  ("Queue",["Spec","Chain","Client"]),("Queue",["Spec","Tagged","Client"]),
  ("Policy",["Spec","Low"]),("Policy",["Spec","High"]),("Policy",["Spec","Recent"]),
  ("Format",["Spec","Direct"]),("Format",["Spec","Rebuild"]),
  ("Sort",["Spec","Direct","Order"]),("Machine",["Spec","Counter"]),
  ("Bounded",["Spec","Rotation","Proof","History"]),("Box",["Spec","Twice","Client"])]

/-- How many entries the kernel accepts again. -/
def again (w : World) : IO Nat := do
  let d := w.env.kernel
  let is := d.module.items.reverse
  let m := is.foldlM (fun m i => OneContext.Module.push d.log.tabled.table.2.ready m i) OneContext.Module.empty
  unless m.isSome do throw (IO.userError "linked, but not accepted again")
  return is.length

def check (dir : String) (names : List String) : IO Nat := do
  let mut all := []
  for n in names do
    let path := s!"Examples/{dir}/{n}.yuta"
    all := all ++ (← IO.ofExcept (parse path (← IO.FS.readFile path)))
  let parts ← IO.ofExcept (splitParts all)
  let (w,placed) ← IO.ofExcept (link (← IO.ofExcept (order (parts.filterMap (·.spec)) (parts.length+1) parts [])))
  unless placed.any (!·.names.consts.isEmpty) do throw (IO.userError s!"{dir}: nothing linked")
  again w

/-- The proof numbers its equations before the Spec does, so `=#0` is an
equation of bits in one part and of numbers in the other. -/
def numbered := "Proof RealOk : Two(Real) {
  law paired: (On, Off) == (On, Off) { refl }
  law sized { refl }
}
Spec Base { data Nat { Z; S(Nat); } data Bit { On; Off; } }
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
Spec Use {
  use Two;
  use Base;
  law again: both(start) == (Z, Z);
}
Proof ByUse : Use { use Two; use Base; law again: both(start) == (Z, Z) { sized } }"

/-- Linking makes the law `same` at the type `Coin`, which only `Use` knows.
Its proof names the coin twice, so nothing may count its uses. -/
def uncounted := "Spec Base { data Bit { No; Yes; } }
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
Proof OneOk : Cell(One) {
  law same[T](b) { match b { Box(x) => refl; } }
}
Spec Use {
  use Cell;
  use Base;
  type Coin { Coin(Bit); }
  law coin(once c: Coin): turn(wrap(c)) == wrap(c);
}
Proof ByUse : Use { use Cell; use Base; law coin(once c: Coin): turn(wrap(c)) == wrap(c) { same(wrap(c)) } }"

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
Proof Hp : P(H) { law keep(s) { refl } }
Spec Cl { use P; fn first: B { reply(start) }
  law again(ghost s: State): reply(s) == C; }
Proof ByCl : Cl { use P; law again(ghost s: State): reply(s) == C { hold(s, keep(s)) } }"
/-- `S` was checked knowing what filled `T`. With another part for `T` it still
links, as nothing in it names a value of `T`, but the source is not this one. -/
def mixed (bit : String) : String := "Spec T { data Bit { On; Off; } fn bit: Bit; }
Spec S { use T; fn p: bit == On; }
Impl " ++ bit ++ " }
Impl I : S { fn p { refl } "
def before := mixed "J : T { fn bit { On }" ++ "use J; }"
def after := mixed "K : T { fn bit { Off }" ++ "use K; }"

def mixes : IO Unit := do
  let read := fun s => do return Surface.oneName (← Surface.parse "text" s)
  let old ← IO.ofExcept (read before)
  let new ← IO.ofExcept (read after)
  let parts ← IO.ofExcept (splitParts old)
  let part ← IO.ofExcept (splitParts (new.filter fun m => m.name == "T" || m.name == "K"))
  let some t := part.find? (·.spec == some "T") | throw (IO.userError "no part for T")
  let (w,placed) ← IO.ofExcept (link (t :: parts.filter (·.spec != some "T")))
  let w := {w with fillers := new.filterMap fun m => m.of.map (·,m.name)}
  match Reread.everything new {world := w, parts := placed} with
  | .error "J was checked with another source" => pure ()
  | .error m => throw (IO.userError m)
  | .ok _ => throw (IO.userError "a part checked with J passed for one checked with K")

end OneLink

def main (args : List String) : IO Unit := do
  OneLink.mixes
  let mut count := 0
  let programs := OneLink.programs ++ if args == ["long"] then [("Codegen",["Spec","Direct","Proof"])] else []
  for (dir,names) in programs do count := count + (← OneLink.check dir names)
  for text in [OneLink.numbered,OneLink.uncounted,OneLink.shared] do
    let w ← IO.ofExcept (do return Surface.Built.world (← Surface.build (← Surface.parse "text" text)) : Except String Surface.World)
    count := count + (← OneLink.again w)
    if text == OneLink.uncounted && !w.lawOnly.contains "OneOk.same[Use.Coin]" then
      throw (IO.userError s!"no uncounted law was made: {w.lawOnly}")
  IO.println s!"linked programs: {programs.length}, declarations checked again: {count}"
