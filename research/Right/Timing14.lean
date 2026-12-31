import Tests.SourceMeaning

open Surface Surface.Reread

def probeWorld (w : World) : IO Nat := do
  let defs := running w
  for (key,t) in defs do
    let some e := w.env.globals.find? (·.name == key) | throw (IO.userError key)
    unless Hints.typed w.env.kernel t e.binding.ty do throw (IO.userError s!"not typed: {key}")
  return defs.length

def main : IO Unit := do
  for ps in [["Lex"],["Indexed"],["Nest"],["Compiler"],["Box/Spec","Box/Twice","Box/Client"]] do
    let ms ← Tests.SourceMeaning.read ps
    let b ← IO.ofExcept (Surface.build ms)
    let start ← IO.monoNanosNow
    IO.ofExcept (everything ms b)
    let compareEnd ← IO.monoNanosNow
    let mut n ← probeWorld b.core
    for ((_,_,src),_) in b.substitutions do n := n + (← probeWorld src)
    for (_,w) in b.generics do n := n + (← probeWorld w)
    let stop ← IO.monoNanosNow
    IO.println s!"{ps}: {n} entries, compare {(compareEnd-start)/1000} us, audit {(stop-compareEnd)/1000} us"
