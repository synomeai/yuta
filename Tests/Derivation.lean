import Yuta.Surface_Derivation

namespace Tests.Derivation
open Surface Surface.Recheck

private def src (x : String) :=
  "Spec S { data B { L; H; } fn f: B { " ++ x ++ " } fn x: B { f } law same: f == f { refl } }"

private def implementation (x : String) :=
  "Spec S { data B { L; H; } fn f: B; law ok: f == f; } " ++
  "Spec (I,P) -> S { fn f { " ++ x ++ " } law ok { refl } } " ++
  "Spec C { use S; fn x: B { f } }"

private def report (a b : String) (key := "S.x") :
    Err (String × Nat × List (String × Bool × List String)) := do
  let old ← edit [] [("file",a)]
  let next ← old.2.advance [("file",b)]
  let value ← next.2.world.run key []
  -- Check the result against the ordinary linker and rereader.
  let cold ← accept next.1
  unless (← cold.core.run key []) == value do throw "stale result"
  return (value,next.2.reusedLinks,next.2.reports.map fun r => (r.name,r.reused,r.reads))

-- The concrete elaborator unfolds f even for reflexivity on two identical
-- expressions. An independent successful open judgment needs no such read.
#guard (do
  let b ← accept (← parse "file" (src "L"))
  return b.core.unfolds.getD "S.same" [] : Err (List String)).toOption == some ["S.f"]

#guard (report (src "L") (src "H")).toOption == some ("H",1,
  [("S.B",true,[]),("S.f",false,[]),("S.x",true,[]),("S.same",true,[])])
#guard (report (src "H") (src "H")).toOption.map (·.2.1) == some 4

private def law (goal : String) (x : String) := (src x).replace "f == f" goal
#guard (report (law "f == L" "L") (law "f == L" "L")).toOption.bind
    (fun r => r.2.2.getLast?.map (·.2.2)) == some ["S.f"]
#guard (report (law "x == L" "L") (law "x == L" "L")).toOption.bind
    (fun r => r.2.2.getLast?.map (·.2.2)) == some ["S.x","S.f"]

-- Never reuse a concrete proof across either a direct or indirect change.
#eval show IO Unit from do
  for goal in ["f == L","x == L"] do
    match report (law goal "L") (law goal "H") with
    | .error e => unless e.contains "two sides differ" do throw (IO.userError e)
    | .ok _ => throw (IO.userError "reused a stale conversion")

#guard (report (implementation "L") (implementation "H") "C.x").toOption ==
  some ("H",0,[("I, P",false,[]),("C.x",true,[])])
#guard !(report (src "L") ((src "L").replace "f: B" "f: Missing")).isOk
#guard !(report (src "L") ((src "L").replace "fn f: B { L }" "")).isOk

-- Compare against the ordinary builder on all 180 edits. Include a
-- malformed unrelated definition: a cached client must not mask it.
private def exampleSource (f g x law : String) :=
  "Spec S { data B { L; H; } fn f: B { " ++ f ++ " } fn g: B { " ++ g ++
  " } fn x: B { " ++ x ++ " } law ok: " ++ law ++ " { refl } }"

#eval show IO Unit from do
  let first ← IO.ofExcept (edit [] [("a",exampleSource "L" "H" "f" "x == L")])
  let mut valid := 0
  let choices := ["L","H","missing"]
  for f in choices do
    for g in choices do
      for x in ["f","g","L","bad"] do
        for law in ["x == L","f == f","x == g","L == H","x == x"] do
          let text := exampleSource f g x law
          let cold := (parse "a" text).bind accept
          let hot := first.2.advance [("a",text)]
          match cold,hot with
          | .ok b,.ok h =>
            let before ← IO.ofExcept (b.core.run "S.x" [])
            let after ← IO.ofExcept (h.2.world.run "S.x" [])
            unless before == after && !h.2.reports.isEmpty do throw (IO.userError text)
            valid := valid+1
          | .error _,.error _ => pure ()
          | _,_ => throw (IO.userError text)
  unless valid == 40 do throw (IO.userError s!"expected 40 valid edits, got {valid}")

-- Failure under a weaker context cannot refute a stronger judgment.
#guard (do
  let ms ← parse "f" "Spec S { data B { L; H; } fn f:B { L } law p: f == L { refl } }"
  let j : Job := ⟨"S.p",ms⟩
  let hidden := j.abstractExcept []
  let failed := check [] hidden
  let again := check [failed.event] hidden
  let warm := derive [failed.event] j
  return !failed.judgment.result.isOk && again.reused && !again.judgment.result.isOk &&
    (derive [] j).judgment.result.isOk && warm.judgment.result.isOk && !warm.reused
  : Err Bool).toOption == some true

#guard (do
  let files := [("file",src "L")]
  let first ← edit [] files
  let h := first.2.history
  let a ← edit (h.filter fun | .checked _ => true | _ => false) files
  let b ← edit (h.filter fun | .composed _ => true | _ => false) files
  let c ← edit h.reverse files
  let d ← edit (h ++ h) files
  return a.2.reusedLinks == 0 && a.2.reports.all (·.reused) &&
    b.2.reusedLinks == 4 && b.2.reports.all (!·.reused) &&
    c.2.reusedLinks == 0 && d.2.reusedLinks == 4 &&
    (← c.2.world.run "S.x" []) == "L"
  : Err Bool).toOption == some true

#guard (do
  let s ← edit [] [("file","Spec S { data B { L; H; } fn id[T](x:T):T { x } fn f:B { id(L) } }")]
  Reread.everything s.1 s.2.restore
  return s.2.world.history.isEmpty && !s.2.restore.generics.isEmpty
  : Err Bool).toOption == some true

-- Splitting this recursive group into two open judgments used to leave
-- the second call unfilled. An independent edit must keep the group.
private def mutualSource := "Spec R { data N { Z; S(N); } " ++
  "fn even(n:N):N { match n { Z => Z; S(k) => odd(k); } } " ++
  "fn odd(n:N):N { match n { Z => S(Z); S(k) => even(k); } } } "

#guard (do
  let ms ← parse "file" mutualSource
  let cold ← resume [] ms
  let warm ← cold.advance [("file",mutualSource ++ src "H")]
  let same ← warm.2.advance [("file",mutualSource ++ src "H")]
  let bad := mutualSource.replace "odd(k)" "missing(k)"
  return cold.reports.map Report.name == ["R"] && cold.reusedLinks == 0 &&
    warm.2.reusedLinks == 1 && (warm.2.reports.filter (·.reused)).map Report.name == ["R"] &&
    (← warm.2.world.run "S.x" []) == "H" && same.2.reusedLinks == 5 &&
    !(same.2.advance [("file",bad ++ src "H")]).isOk
  : Err Bool).toOption == some true

-- A sole generic premise must retain the evidence needed by source replay.
#guard (do
  let text := "Spec S { fn flip[A](p:(A,A)):(A,A) { let (x,y) = p; (y,x) } }"
  let ms ← parse "p" text
  let a ← resume [] ms
  let b ← resume a.history ms
  return a.restore.generics.length == 1 && b.restore.generics.length == 1 &&
    b.reusedLinks == 1 && b.reports.all (·.reused)
  : Err Bool).toOption == some true

-- A valid but stronger concrete check used to win over the open one.
-- The order of these two entries must affect neither the premise nor its reads.
#guard (do
  let ms ← parse "s" "Spec S { data B { L; H; } fn f:B { L } law same: f == f { refl } }"
  let j : Job := ⟨"S.same",ms⟩
  let concrete := check [] j
  let openProof := derive [] j
  let h := [concrete.event,openProof.event]
  -- The same abstract input occurs twice in one cold batch.
  let batch := update derive [] [j,j]
  return batch.map Report.reused == [false,true] && batch.all (·.reads.isEmpty) &&
    concrete.reads == ["S.f"] && openProof.reads.isEmpty &&
    (derive [concrete.event] j).reads.isEmpty &&
    [h,h.reverse].all fun history =>
      let r := derive history j
      r.reused && r.reads.isEmpty
  : Err Bool).toOption == some true

#print axioms connect_eq
#print axioms reconnect_independent
#print axioms resume_independent
#print axioms resume_eq
#print axioms linked_single
#print axioms Judgment.agree
#print axioms Connection.agree
#print axioms premises_world
#print axioms Session.approved
#print axioms Surface.expansionReads_iff
#print axioms Judgment.entry
#print axioms Judgment.add
#print axioms connect
#print axioms Session.reread
end Tests.Derivation
