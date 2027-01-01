import Yuta.Surface_Derivation
import Yuta.Surface_Print

namespace Tests.SpecStages
open Surface Surface.Recheck

private def contract := "Spec S { data B { L; H; } fn f:B; fn g:B; law ok:f == L; } "
private def first := contract ++ "Spec A -> S { fn f { L } } "
private def second := first ++ "Spec P -> S(A) { law ok { refl } } "
private def last := second ++ "Spec Z -> S(P) { fn g { f } } "
private def read (s : String) := edit [] [("file",s)]

private def stages : Err Bool := do
  let a ← read first
  let b ← a.2.advance [("file",second)]
  let c ← b.2.advance [("file",last)]
  let d ← c.2.advance [("file",first)]
  let names := fun ms => (openHoles ms).map Prod.snd
  unless names a.1 == ["S.g","S.ok"] && names b.1 == ["S.g"] && names c.1 == [] &&
      names d.1 == names a.1 && b.2.stages.map (·.reused) == [true] &&
      c.2.stages.map (·.reused) == [true,true] && d.2.reports.map Report.reused == [true] do return false
  unless (← c.2.world.run "S.g" []) == "L" && !(d.2.world.run "S.g" []).isOk do return false
  let path := last.replace "Spec S" "Spec (A,P,Z) : S"
  let ms ← parse "file" path
  let printed := String.join (ms.map Spec.text)
  let round ← read printed
  return (← round.2.world.run "S.g" []) == "L"

#guard stages.toOption == some true
#guard (read (contract ++ "Spec A -> S { fn f { L } fn g { f } law ok { refl } }")).isOk
#guard (read (first ++ "Spec T { data D { K; } fn h:D; fn t:D; } Spec U -> T { fn h { K } }")).isOk
#guard (read "Spec S { data B; fn id[T](x:T):T; fn g:B; } Spec I -> S { fn id[T](x) { x } } Spec X -> S(I) { data B { L; } fn g { id[B](L) } }").isOk
#guard (read "Spec S { data Box[T] { Pack(T); } data B { L; } fn x:Box[B] { Pack(L) } }").isOk

#guard !(read "Spec S { data Box[T] { Pack(Missing); } }").isOk
#guard !(read "Spec S { data Box[T]; } Spec I -> S { data Box { Pack; } }").isOk
#guard (read "Spec S { data Box[T]; } Spec I -> S { data Box[T] { Pack(T); } }").isOk

-- A proof cannot use a later definition even when a joint check succeeds.
#guard !(read (contract ++ "Spec P -> S { law ok { refl } } Spec A -> S(P) { fn f { L } }")).isOk
#guard !(read (first ++ "Spec C { use S; law leak:f == L { refl } }")).isOk
#guard !(read (contract ++ "Spec A -> S(Bx) {} Spec Bx -> S(A) {}")).isOk
#guard !(read (first ++ "Spec X -> S(A) { fn f { H } }")).isOk
#guard !(read (first ++ "Spec X -> S(A) { fn g { ?missing } }")).isOk
#guard !(read (first ++ "Spec X -> S(A) { fn ok { refl } }")).isOk
#guard !(read (second ++ "Spec Q -> S(A) { law ok { refl } }")).isOk
#guard !(read (last.replace "(P)" "(Z)")).isOk
#guard !(read (last.replace "Spec S" "Spec (A,Z) : S")).isOk

private def poly := "Spec S { data B { L; H; } fn id[T](x:T):T { x } fn x:B { id[B](L) } law p[T](x:T):id[T](x) == x { refl } }"
private def polymorphicEdit : Err Bool := do
  let a ← read poly
  let b ← a.2.advance [("file",poly.replace "(L)" "(H)")]
  let cold ← accept b.1
  let value ← b.2.world.run "S.x" []
  let wrong := poly.replace ":T { x }" ":T { L }"
  return value == "H" && (← cold.core.run "S.x" []) == value &&
    (b.2.reports.filter (·.reused)).map Report.name == ["S.B","S.id","S.p"] &&
    !(b.2.advance [("file",wrong)]).isOk

#guard polymorphicEdit.toOption == some true
#print axioms Surface.Kernel.project_exchange
#print axioms Surface.remainingItems_append
#print axioms Surface.outstanding_iff
#print axioms Surface.Recheck.Session.generic
end Tests.SpecStages
