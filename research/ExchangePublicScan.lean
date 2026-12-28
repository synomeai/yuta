import research.ExchangePublicTests

open Yuta.Foundation.PublicSame

private structure Table where
  carrier : Type
  eq : DecidableEq carrier
  states : Enum carrier
  machine : Machine carrier Bool Bool

private def tables : List Table := Id.run do
  let mut ts := bits.vals.map fun o =>
    Table.mk Unit inferInstance unit ⟨(),fun x _ => x,fun _ => o⟩
  for a in bits.vals do
    for b in bits.vals do
      for c in bits.vals do
        for d in bits.vals do
          for e in bits.vals do
            for f in bits.vals do
              let step := fun (x i : Bool) =>
                if x then (if i then f else e) else (if i then d else c)
              ts := ts ++ [⟨Bool,inferInstance,bits,⟨false,step,fun x => if x then b else a⟩⟩]
  return ts

def main : IO Unit := do
  for m in tables do
    for n in tables do
      let _ : DecidableEq m.carrier := m.eq
      let _ : DecidableEq n.carrier := n.eq
      let r := pairs m.machine n.machine bits m.states n.states
      let (i,t) := check m.machine n.machine bits m.states n.states
      let mut row := [i,t]
      for x in m.states.vals do
        for y in n.states.vals do
          row := row ++ [decide ((x,y) ∈ r)]
      IO.println (String.ofList (row.map fun b => if b then '1' else '0'))
