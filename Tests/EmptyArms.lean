import Yuta.Surface_Reread
namespace Tests.EmptyArms
open Surface Yuta.Term

def source (index arms : String) := "Spec M {
  data N { Z; S(N); }
  data Fin(n:N) { FZ(index n:N):Fin(S(n)); FS(index n:N,Fin(n)):Fin(S(n)); }
  fn f(v: Fin(" ++ index ++ ")): N { match v { " ++ arms ++ " } }
}"

def check : IO Unit := do
  let ms ← IO.ofExcept (parse "empty" (source "Z" ""))
  let b ← IO.ofExcept (build ms)
  IO.ofExcept (Reread.everythingWith {} ms b)
  -- Use the same successful translation when checking the incomplete
  -- source as well. This reaches the reader even if build rejects it.
  for (index,arms) in [("S(Z)",""), ("S(Z)","FS(i,x) => Z;"), ("S(S(Z))","FZ(i) => Z;")] do
    let good ← IO.ofExcept (parse "covered" (source index "FZ(i) => Z; FS(i,x) => Z;"))
    let complete ← IO.ofExcept (build good)
    IO.ofExcept (Reread.everything good complete)
    let bad ← IO.ofExcept (parse "missing" (source index arms))
    if (build bad).isOk then throw (IO.userError s!"translation missed an arm at {index}: {arms}")
    if (Reread.everything bad complete).isOk then
      throw (IO.userError s!"comparison missed an arm at {index}: {arms}")

#eval check
end Tests.EmptyArms
