import Yuta.Surface_Derivation

namespace Tests.Partition
open Surface Surface.Recheck

-- Discarding the editor history preserves errors as well as the runnable world.
example (ms : List Spec) : checked ms = (resume [] ms).map Session.checked := by
  rw [checked_eq,resume_checked]

private def provider := "Spec S { data B { L; H; } fn f:B; } Spec I -> S { fn f { L } } "
private def client := "Spec C { use S; fn x:B { f } }"
private def second := "Spec T { use S; fn g:B; } Spec J -> T { fn g { f } } "
private def third := "Spec U { data D { K; } fn h:D; } Spec V -> U { fn h { K } } "
private def source := provider ++ second ++ third ++
  "Spec C { use T; fn x:B { g } fn y:B { x } law same:x == x { refl } }"

-- A public signature and its implementation are not interchangeable.
-- Even a complete source reread cannot recover the missing opacity.
#guard (do
  let ms ← parse "p" (provider ++ "Spec C { use S; law leak:f == L { refl } }")
  let joint ← allAtOnce (oneName ms)
  Reread.everything ms joint
  return joint.holes.isEmpty && !(acceptBy (.cut [1]) ms).isOk &&
    !(modular (.cut [1]) (fun _ => []) [] ms).isOk
  : Err Bool).toOption == some true

-- The two builders independently preserve their own histories. Equating
-- the builders' full output worlds would equate these different lengths.
#guard (do
  let ms ← parse "p" (provider ++ client)
  let a ← accept ms
  let b ← modular (.cut [1]) (fun _ => []) [] ms
  return a.substitutions.length == 2 && b.substitutions.isEmpty &&
    (← a.run "C.x" []) == "L" && (← b.run "C.x" []) == "L"
  : Err Bool).toOption == some true

-- Every ordered partition of three elements, plus empty and oversized
-- blocks. Each block may see a different, stale history.
private def cuts : List (List Nat) := [[],[1],[2],[1,1],[0,1,0,1,0,1,0],[20]]

private def observe (r : Err World) : Bool × String :=
  match r.bind (·.run "C.y" []) with
  | .ok value => (true,value)
  | .error msg => (false,msg)

#eval show IO Unit from do
  let old ← IO.ofExcept (edit [] [("p",source)])
  let changed := source.replace "{ L }" "{ H }"
  let bad := changed.replace "x == x" "x == L"
  for text in [source,changed,bad,changed.replace "fn y:B { x }" "fn y:B { unknown }"] do
    let ms ← IO.ofExcept (parse "p" text)
    let expected := observe (accept ms)
    let normal := observe ((resume [] ms).map Session.restore)
    let saved := fun (js : List Job) => if js.length == 1 then old.2.history else []
    for widths in cuts do
      let a := observe (acceptBy (.cut widths) ms)
      let b := observe (modular (.cut widths) saved old.2.history.reverse ms)
      unless a == expected && b == normal do throw (IO.userError s!"partition {widths}")
      if text == source || text == changed then
        unless b == (true,if text == source then "L" else "H") do throw (IO.userError "wrong value")
      else if b.1 then throw (IO.userError "accepted invalid edit")

#print axioms Yuta.Admission.Built.partition_iff
#print axioms Surface.Env.partition_eq
#print axioms Surface.splitting_independent
#print axioms Surface.accept_independent
#print axioms checked_eq
#print axioms resume_checked
#print axioms modular_independent
#print axioms modular_accept
end Tests.Partition
