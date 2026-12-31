import Yuta.Surface.Terms

open Yuta.Term Yuta.Term.Expr Surface

private def spine : Nat → Expr → Expr
  | 0,t => t
  | n+1,t => intro "P" 0 [spine n t, var 0]

private def probe (i : Nat) : Bool :=
  let a := univ 0
  let x := var i
  let u := elim "A" [[true]] a [a] x
  let v := elim "B" [[true]] a [a] x
  let body := intro "P" 0 [u,v,u]
  let wrapped := lam .once .index a body
  let t := intro "P" 0 [spine 12 body,wrapped,split body wrapped body,body]
  Shared.large t &&
    ([[],[0],[1],[2]] : List (List Nat)).all (fun soon =>
      waitingCalls soon t == (WaitingCalls.go soon 0 t []).eraseDups) &&
    Shared.liftFast 3 t == lift 3 t &&
    Shared.substFast [a,var 1] t == subst [a,var 1] t &&
    [0,1,4,12,14,16,24,64].all (fun n =>
      match Shared.normal n t, computeAt n t with
      | .ok p,.ok q => p == q
      | .error p,.error q => p == q
      | _,_ => false)

#guard (List.range 6).all probe
