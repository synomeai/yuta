import Tests.NativeRun
import Yuta.Surface.Closed
import Yuta.Surface.Observation

/-! Test generated closures on the same input with both evaluators. -/
open Surface Surface.Machine Yuta.Term

/-- The previous diagnostic evaluator agrees at every pair of depths,
including open modules, rejected terms and exhausted fuel. -/
theorem diagnostic_eq {D : Yuta.Admission.Fams} (ready : Yuta.Typing.Ready D.sig)
    (m : Yuta.Admission.Module D) (t : Expr) (d : Yuta.Term.Env) (n l : Nat) :
    (if m.items.all (·.body.isSome) then
      match Direct.issue ready m.known t with
      | .error e => .error e
      | .ok r => Native.execute m (Direct.demand r.cost)
          (r.output.emit (m.scope.names.map (·.live))) n >>= viewAt d l
    else .error "open module") = (Machine.loadAt ready n m t >>= viewAt d l) := by
  unfold Machine.loadAt
  split
  · cases Direct.issue ready m.known t
    · rfl
    · exact Native.view_execute m _ _ d n l
  · rfl

-- Equality must distinguish labels, tags and field order.
#guard (Yuta.Observation.View.node "A" 0 [] != .node "B" 0 [])
#guard (Yuta.Observation.View.node "A" 0 [] != .node "A" 1 [])
#guard (Yuta.Observation.View.pair [.pair [],.node "A" 0 []] != .pair [.node "A" 0 [],.pair []])

private def source := "
Spec Walk {
  data Bit { No; Yes; }
  data Path { End; Hit(Bit,Path); More(Path); }
  fn find(xs: Path): Bit {
    match xs { End => No; Hit(b,r) => b; More(r) => find(r); }
  }
  fn any(xs: Path): Bit {
    match xs { End => No; Hit(b,r) => Yes; More(r) => any(r); }
  }
  fn seed: Path { More(Hit(Yes,End)) }
}
"

-- The recursive argument is retained by the returned closure and read later.
private def delayed (go : Nat → List Value → Code → E Value) : E Value := do
  let leaf := Value.node "T" 0 []
  let branch := Value.node "T" 1 [leaf]
  let arms := [Code.node "B" 0 [], Code.fn (.fn (.fn (.slot 1)))]
  let f ← go 24 [branch] (.elim [[],[true]] arms (.slot 0))
  enter (go 24) f .absent

-- At this depth the tail cannot be traversed. Reading or capturing the
-- recursive result must still force it, even when the arm returns a function.
private def nativeArm (body : Emission.Closure.Fn) :=
  let o := Native.values
  let xs := (List.range 64).foldl (fun v _ => WithBody.node "N" 1 [v])
    (WithBody.node "N" 0 [] : Native.V)
  Native.run 8 [xs] (o.elim [[], [true]] [o.node "B" 0 [], o.fn (o.fn body)] (o.var 0))

#guard (nativeArm (Native.values.node "B" 1 []) matches .ok (.node "B" 1 []))
#guard (nativeArm (Native.values.var 1) matches .ok (.node "N" 1 [_]))
#guard !(nativeArm (Native.values.var 0)).isOk
#guard !(nativeArm (Native.values.fn (Native.values.var 1))).isOk

private def ok (e : E α) := IO.ofExcept e

def main (args : List String) : IO Unit := do
  for go in [Machine.evalAt, ShortCircuit.evalAt] do
    unless (← ok (delayed go)) matches .node "B" 0 [] do
      throw (IO.userError "lost the captured recursive result")
  let ms ← ok (parse "Walk" source)
  let checked := release (← ok (certify build ms))
  let c ← ok checked.close
  -- An unrelated open declaration selects the normalizer for the same calls.
  let ms' ← ok (parse "Walk" (source.replace "fn seed" "fn missing: Path; fn seed"))
  let pending := release (← ok (certify build ms'))
  if pending.world.env.kernel.isClosed then throw (IO.userError "expected a free variable")
  for (name,arg,expected) in [("find","More(Hit(No,End))","No"),
      ("any","More(Hit(No,End))","Yes"),("any","More(End)","No")] do
    let key := "Walk." ++ name
    let a ← ok (checked.run key [arg])
    let b ← ok (pending.run key [arg])
    unless a == expected && b == expected do
      throw (IO.userError s!"{key}({arg}): machine {a}, kernel {b}, expected {expected}")
  let get := fun k => ok ((c.fn ("Walk." ++ k)).map (·.value))
  -- Compare the checked call and inferred entry with the kernel normal form.
  let k := c.world.env.kernel
  let some entry := c.world.fns.lookup "Walk.seed" | throw (IO.userError "missing seed")
  let .done seed := entry.state | throw (IO.userError "unfinished seed")
  let result ← ok (k.observe (.global seed.key))
  let actual ← get "seed"
  unless (← ok (view k.families actual)) == (← ok (Yuta.Observation.payload k.families limit result.val)) do
    throw (IO.userError "direct load changed the visible result")
  let .node key more [.node _ hit [yes,last]] := actual | throw (IO.userError "bad seed")
  let .node bit _ [] := yes | throw (IO.userError "bad bit")
  let tail := (List.range 256).foldl (fun v _ => Value.node key more [v]) last
  let early := Value.node key hit [yes,tail]
  let late := (List.range 256).foldl (fun v _ => Value.node key more [v]) (Value.node key hit [yes,last])
  let d := c.world.env.kernel.families
  for name in ["find","any"] do
    let f ← get name
    let .fn _ body := f | throw (IO.userError "expected a closure")
    if args.contains "code" then IO.println (repr body)
    let old := fun n => enter (Machine.evalAt n) f
    let new := fun n => enter (ShortCircuit.evalAt n) f
    for (label,x,expect) in [("first",early,yes),("last",late,yes),("miss",tail,Value.node bit 0 [])] do
      let a ← ok (old limit x >>= view d)
      let b ← ok (new limit x >>= view d)
      unless a == b && a == (← ok (view d expect)) do throw (IO.userError "different answers")
      if args.contains "bench" then
        for (tag,run) in [("reference",old limit),("short",new limit)] do
          let start ← IO.monoNanosNow
          for _ in [:100] do
            unless (← ok (run x)) matches .node .. do throw (IO.userError "unexpected value")
          IO.println s!"{name} {label} {tag} {((← IO.monoNanosNow)-start)/100} ns"
    unless !(old 24 early).isOk && (new 24 early).isOk && !(new 24 tail).isOk do
      throw (IO.userError s!"{name}: expected only the first hit to short-circuit")
