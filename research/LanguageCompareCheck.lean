import Yuta.Surface.Compare
open Surface
def read (file : String) : IO (List Surface.Module) := do
  IO.ofExcept (parse file (← IO.FS.readFile file))

def main (args : List String) : IO Unit := do
  let a::b::files := args | throw (IO.userError "a b model...")
  let left ← read a
  let right ← read b
  let model := (← files.mapM read).flatten
  let mine := (model.map fun m => {m with items := m.items.filter fun | .fn d => !d.law | _ => true}).filter fun m =>
    m.role == .impl || m.items.any fun i => !(i matches .use ..)
  let r ← IO.ofExcept (certify build (left ++ model))
  let s ← IO.ofExcept (build (right ++ mine))
  let (x,y) := (r.val.world,s.world)
  let (here,there) := (meant (left ++ model),meant (right ++ mine))
  let old := mine.all fun m => m.items.all fun i => i matches .use .. ||
    match here.lookup (m.name ++ "." ++ i.name),there.lookup (m.name ++ "." ++ i.name) with
      | some r,some r' => r.item.same r'.item
      | _,_ => false
  IO.println s!"meant={old}, alike={alike mine x y}"
  IO.println s!"{x.env.kernel.bodies.toList.map Prod.fst} {y.env.kernel.bodies.toList.map Prod.fst}"
