import Yuta.Surface_Compare
open Surface Yuta.Term Yuta.Term.Expr
def main (args : List String) : IO Unit := do
  for file in args do
    let src ← IO.FS.readFile file
    match parse file src >>= build with
    | .error s => throw (IO.userError s)
    | .ok b =>
      let w := b.core
      for (k,e) in w.fns do
        let .done f := e.state | continue
        unless k == f.key do continue
        let .ok (.pi _ _ a t) := compute (expand w.defs f.ty) | continue
        let vs := valuesOf w.env 3 a
        for v in vs do
          let y := Expr.app (.global k) v
          let p := subst [v] t
          IO.println s!"{k} {w.print [] v}: run={w.env.kernel.accepts v a}, index={(w.env.constant "probe" .index a v).isOk}, app={w.env.kernel.accepts y p}, proof={(w.env.constant "test" .index p y).isOk}"
