import Yuta.Surface.Derivation

namespace Tests.OpenContexts
open Surface Surface.Recheck

private def s := "Spec S { data B { L; H; } fn f:B; } Spec I -> S { fn f { L } } "
private def t := "Spec T { data D { M; N; } fn g:D; } Spec J -> T { fn g { M } } "
private def dependent := "Spec T { use S; fn g:B; } Spec J -> T { fn g { f } } "
private def client := "Spec C { use S; fn x:B { f } }"
private def through := "Spec C { use T; fn x:B { g } }"

-- If all scopes are merged first, even a successful source reread
-- accepts this use of the hidden definition. A warm cache must reject it.
private def hiddenBody : Err Bool := do
  let source := s ++ "Spec C { use S; law p: f == L { refl } }"
  let prior ← edit [] [("s",source.replace "f == L" "f == f")]
  let ms ← Choose.decided (← parse "s" source)
  let joint ← allAtOnce (oneName ms)
  Reread.everything ms joint
  return joint.holes.isEmpty && !(accept ms).isOk &&
    !(edit [] [("s",source)]).isOk && !(prior.2.advance [("s",source)]).isOk

#guard hiddenBody.toOption == some true

private def changed (src : String) : Err (List (String × Bool) × Nat) := do
  let initial ← edit [] [("s",src)]
  let current ← initial.2.advance [("s",src.replace "{ L }" "{ H }")]
  let cold ← accept current.1
  let value ← current.2.checked.run "C.x" []
  unless value == "H" &&
      (← initial.2.checked.run "C.x" []) == "L" &&
      (← cold.core.run "C.x" []) == value do throw "invalid reconnection"
  return (current.2.reports.map fun r => (r.name,r.reused),current.2.reusedLinks)

#guard (changed (s ++ t ++ client)).toOption ==
  some ([("I",false),("J",true),("C.x",true)],0)
#guard (changed (t ++ s ++ client)).toOption ==
  some ([("J",true),("I",false),("C.x",true)],1)
-- A new assumption in T need not invalidate it on an edit to I.
#guard (changed (s ++ t.replace "fn g:D;" "fn g:D; fn z:D;" ++ client)).toOption ==
  some ([("J",true),("I",false),("C.x",true)],1)
-- The checked J depends on the open S. Its application uses the new I.
#guard (changed (dependent ++ s ++ through)).toOption ==
  some ([("I",false),("J",true),("C.x",true)],0)

-- Exhaustive edits of a two-stage dependency and an abstract client.
-- A conversion valid only after filling must fail in the open client.
#eval show IO Unit from do
  let prev ← IO.ofExcept (edit [] [("s",s ++ dependent ++ through)])
  let mut accepted := 0
  for f in ["L","H","bad"] do
    for g in ["L","H","f","bad"] do
      for x in ["L","H","f","g","bad"] do
        for law in ["g == g","f == L","x == g","L == H"] do
          let src := s.replace "{ L }" ("{ " ++ f ++ " }") ++
            dependent.replace "{ f }" ("{ " ++ g ++ " }") ++
            "Spec C { use T; fn x:B { " ++ x ++ " } law p:" ++ law ++ " { refl } }"
          let cold := (parse "s" src).bind accept
          let warm := prev.2.advance [("s",src)]
          match cold,warm with
          | .ok u,.ok v =>
            let expected ← IO.ofExcept (u.core.run "C.x" [])
            let actual ← IO.ofExcept (v.2.checked.run "C.x" [])
            unless expected == actual do throw (IO.userError src)
            accepted := accepted+1
          | .error _,.error _ => pure ()
          | _,_ => throw (IO.userError src)
  unless accepted == 30 do throw (IO.userError s!"unexpected acceptance count {accepted}")

-- Renaming public declarations can preserve every translated entry and
-- change execution at a fixed public name (UK-H64).
private def publicNames : Err Bool := do
  let a := "Spec S { data B { L; H; } fn x:B { L } fn y:B { H } }"
  let b := "Spec S { data B { L; H; } fn y:B { L } fn x:B { H } }"
  let x ← edit [] [("s",a)]
  let y ← x.2.advance [("s",b)]
  let entries := fun (w : World) => w.env.kernel.module.items.map fun i => (i.mode,i.ty,i.body)
  return entries x.2.world == entries y.2.world && (← x.2.checked.run "S.x" []) == "L" &&
    (← y.2.checked.run "S.x" []) == "H"

#guard publicNames.toOption == some true

-- The exact transported use of an extra linear name is zero.
example {D : Yuta.Admission.Fams} {xs} (ready : Yuta.Typing.Ready D.sig)
    (l : Yuta.Admission.Linked D xs) {t A u} (j : Yuta.Admission.TermOK D (Yuta.Admission.scope xs) t A u)
    {i} (fresh : l.ren.back i = none) (once : l.out.scope.names[i]? = some (.pass .linear)) :
    ¬ Yuta.Admission.TermOK D l.out.scope (Yuta.Metatheory.run l.ren.sub t) (Yuta.Metatheory.run l.ren.sub A) (l.ren.pull u) :=
  fun h => (by decide : ¬ YutaUsage.Fits (.pass .linear) 0)
    ((l.ext.term_iff ready j).mp h i _ fresh once)

-- The abstract interface is already represented in I, so it is not
-- appended twice. Its polymorphic obligations still have to be reread.
private def audit (clientText : String) : Err Bool := do
  let src := "Spec S { data B { L; } fn f:B; fn pair[A,T](a:A,b:T):(A,T) { (a,b) } } " ++
    "Spec I -> S { fn f { L } } " ++ clientText
  let ms ← Choose.decided (← parse "file" src)
  let b ← accept ms
  let [(input,w)] := b.generics | throw "expected one trial"
  let missing := {w with types := w.types.filter (·.1 != "S.pair.T")}
  let rest := {b with history := b.history.filter (·.substitution?.isSome)}
  let rejects := fun ts => !(Reread.everything ms (rest.withGenerics ts)).isOk
  let expected := if clientText.isEmpty then [some "S"] else [some "S",none]
  return b.substitutions.map (·.1.1) == expected && w.genericKey? == some "S.pair" &&
    rejects [] && rejects [([],w)] && rejects [(input,b.core)] &&
    rejects [(input,missing)]

#guard (audit "").toOption == some true
#guard (audit client).toOption == some true

private def missingFamily : Err Bool := do
  let ms ← parse "file" "Spec S { data Box[T] { Pack(T); } }"
  let b ← accept ms
  let [(input,w)] := b.generics | throw "expected one type trial"
  return !(Reread.everything ms (b.core.withGenerics [(input,{w with insts := []})])).isOk

#guard missingFamily.toOption == some true
-- Erasing the binding sites loses information. Compare the actual terms,
-- types and usage modes, not just the number of declarations.
private def entries (w : World) :=
  w.env.kernel.module.items.map fun i => (i.mode,i.ty,i.body)

private def recoveryLimits : Err Bool := do
  let read := fun src => parse "s" src >>= accept
  let a ← read "Spec S { fn f[T](x:T):T { x } }"
  let b ← read "Spec S { fn g[A,B](x:A,y:B):(A,B) { (x,y) } }"
  let labels := fun (w : World) => w.generics.map fun (_,src) => src.genericKey?
  unless (entries a).isEmpty && entries a == entries b &&
    labels a == [some "S.f"] && labels b == [some "S.g"] do return false
  let ms ← parse "s" "Spec S { data B { L; } fn f:B; }"
  let abstract ← accept ms
  let required ← allAtOnce ms
  unless entries abstract == entries required && !abstract.env.kernel.isClosed &&
    abstract.holes.isEmpty && required.holes.map (·.key) == ["S.f"] do return false
  let body ← parse "s" "Spec S { data B { L; } fn f:B { ?x } }"
  unless (← build body).holes.map (·.key) == ["S.?x"] && !(accept body).isOk do return false
  let other ← parse "s" (s.replace "Spec I" "Spec J")
  let x ← read s
  let y ← accept other
  return entries x == entries y && x.env.kernel.isClosed && y.env.kernel.isClosed &&
    !(Reread.everything other x).isOk

#guard recoveryLimits.toOption == some true

-- A corrupt step cannot be silently repaired by reconstructing its targets.
private def badStep : Err Bool := do
  let ms ← parse "s" (s ++ client)
  let w ← accept ms
  let [((_,_,first),_),((_,_,last),names)] := w.substitutions | throw "expected two steps"
  let l ← World.substitute {} first
  let ok ← l.out.substitute last
  let changed := fun (src dst : World) => do
    let action ← linkAll src dst
    return {action with fills := []}
  return !ok.fills.isEmpty && ok.fills == last.destinations names &&
    !(l.out.substitute last changed).isOk

#guard badStep.toOption == some true
-- A comparison of the final world alone cannot distinguish these changes.
-- With a substitution trace, require the whole domain in dependency order.
private def historyAudit : Err Bool := do
  let src := "Spec S { data B { L; H; } fn f:B; fn id[T](x:T):T { x } } " ++
    "Spec I -> S { fn f { L } } Spec C { use S; fn x:B { id(f) } }"
  let ms ← parse "s" src
  let w ← accept ms
  let [g,a,b] := w.history | throw "unexpected history"
  let .generic scope q := g | throw "expected generic premise"
  let ok := fun history => (Reread.everything ms {w with history}).isOk
  -- A joint reread is possible with only g, but Approved.history_unique
  -- precludes treating that shorter trace as the result of the same build.
  unless ok [g] && ok [g,a,b] && !scope.isEmpty do return false
  unless [[g,b,a],[g,a,a,b],[g,a],[g,b],[a,g,b],[a,b],[g,.generic [] q,a,b]].all
      (fun steps => !ok steps) do return false
  let first ← edit [] [("s",src)]
  let next ← first.2.advance [("s",src.replace "{ L }" "{ H }")]
  return (← first.2.checked.run "C.x" []) == "L" &&
    (← next.2.checked.run "C.x" []) == "H" && next.2.world.history.isEmpty

#guard historyAudit.toOption == some true
#print axioms Surface.World.withGenerics_generics
#print axioms Surface.World.withGenerics_substitutions
#print axioms Surface.link_inputs
#print axioms Surface.checked_history
#print axioms Surface.Reread.genericCoverage
#print axioms Surface.Approved.history_unique
#print axioms Surface.Kernel.isClosed_iff
#print axioms Surface.retainTrials_exact
#print axioms Surface.World.substitute_destinations
#print axioms Surface.skip_iff
#print axioms Surface.Reread.generic
#print axioms Yuta.Admission.Linked.openMap
#print axioms Yuta.Admission.Linked.composeMap
#print axioms Surface.link_derived
#print axioms Surface.World.run_core
#print axioms Surface.World.substitute_context
#print axioms Surface.Recheck.Judgment.instanceOf
end Tests.OpenContexts
