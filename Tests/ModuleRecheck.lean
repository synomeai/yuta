import Yuta.Surface.Recheck
open Surface
-- With a stable abstract interface, both answers type-check. Only the
-- implementation and its evidence share a changed input.
#eval show IO Unit from do
  let files := fun x => [("s","Spec S { data B { L; H; } fn f: B; law ok: f == f; }"),
    ("i","Impl I : S { fn f { " ++ x ++ " } } Proof P : S(I) { law ok { refl } }"),
    ("c","Spec C { use S; fn read: B { f } }")]
  let old ← IO.ofExcept (Recheck.recheck [] (files "L"))
  let cache := old.map Recheck.Report.judgment
  let jobs ← IO.ofExcept (Recheck.plan .modules (files "H"))
  let prior := jobs.map (Recheck.check cache)
  let new ← IO.ofExcept (Recheck.recheck cache (files "H"))
  unless (old ++ new).all (·.judgment.checked.isOk) &&
      (prior.filter (·.reused)).map (·.name) == ["S","C"] &&
      -- P shares the new input checked for I in this same batch.
      (new.filter (·.reused)).map (·.name) == ["S","P","C"] do
    throw (IO.userError (reprStr (new.map fun r => (r.name,r.reused,r.judgment.checked.isOk))))
  -- The whole-program query is certified separately and cannot use the
  -- previous whole-program result after the implementation changes.
  let whole ← IO.ofExcept (Recheck.recheck [] (files "L") .program)
  let previous := whole.map Recheck.Report.judgment
  let repeatCheck ← IO.ofExcept (Recheck.recheck previous (files "L") .program)
  let edited ← IO.ofExcept (Recheck.recheck previous (files "H") .program)
  unless repeatCheck.all (·.reused) && edited.all (fun r => !r.reused && r.judgment.checked.isOk) do
    throw (IO.userError "whole-program invalidation failed")
  -- Positions are significant for diagnostics and approval proofs.
  let moved := (files "L").map fun (path, text) => (path, "\n" ++ text)
  let shifted ← IO.ofExcept (Recheck.recheck previous moved .program)
  unless shifted.all (fun r => !r.reused) do
    throw (IO.userError "moved declaration reused stale positions")
  let (failed, retained) := Recheck.step [("s", "Spec S {")] .program previous
  let recovered ← IO.ofExcept (Recheck.recheck retained (files "L") .program)
  unless !failed.isOk && recovered.all (·.reused) do
    throw (IO.userError "parse failure discarded the checkpoint")
