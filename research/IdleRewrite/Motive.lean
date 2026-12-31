import Yuta.Surface.Approval
open Surface Yuta.Term Yuta.Term.Expr

-- Reuse the fully elaborated telescope, then ask UK2 about the motive alone.
def main : IO Unit := do
  let src ← IO.FS.readFile "research/IdleRewrite/indexed.yuta"
  let ms ← IO.ofExcept (parse "t" (src.replace "rewrite <- e; " ""))
  let b ← IO.ofExcept (build ms)
  let w := b.core
  for (entry,_,_) in w.env.log do
    let .const "Q.go" ty _ := entry | continue
    let .pi _ i n (.pi _ j a (.pi _ k c (.pi _ m eq g))) := ty.ty | throw (IO.userError "pi")
    let ctx := [Binder.mk m eq,⟨k,c⟩,⟨j,a⟩,⟨i,n⟩]
    let e := lift 1 eq
    let .fam key xs := g | throw (IO.userError "goal")
    for back in [false,true] do
      let ((h,t),_) ← IO.ofExcept (w.step (if back then flip {ctx,mods := ["Q"]} (.var 0) e else pure (.var 0,e)))
      let x : Expr := if back then .var 2 else .var 1
      let rest := intro key 0 (xs.dropLast.dropLast ++ [x])
      let (v,_) ← IO.ofExcept (w.step (rewriteGoal h t g rest))
      let .app (.elim _ _ motive _ _) _ := v | throw (IO.userError "elim")
      for (name,u) in [("motive",motive),("whole",v)] do
        match Yuta.Term.infer w.env.toEnv 1000 false ctx u with
        | .ok _ => IO.println s!"back={back} {name} ok"
        | .error why => IO.println s!"back={back} {name} {why}\n{repr motive}"
