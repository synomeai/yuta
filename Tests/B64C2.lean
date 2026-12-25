import research.B64C2.Safety

open YutaLang YutaLang.InductionTerm

private def rejected {α : Type} : Except String α → Bool
  | .error _ => true
  | .ok _ => false

private def ensure (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError msg)

def main : IO Unit := do
  let law ← IO.FS.readFile "Examples/B64/Initial.yuta"
  let src ← IO.FS.readFile "Examples/B63/Ring.yuta"
  let cert ← IO.FS.readFile "Examples/B64/InitProof.yuta"
  let .done _ _ _ ws ← IO.ofExcept (Induction.inspect law src cert)
    | throw (IO.userError "expected completed induction")
  let [_,.equality op input expected rest _] := ws
    | throw (IO.userError "missing evidence for More")
  let mut k := Rows.Node.call "Z" []
  for _ in [:32] do
    let sub := Equation.instantiate (fun _ => k)
    let (.ok (actual,false),left) := (op.val (sub input)).run 65536
      | throw (IO.userError "concrete replay failed")
    ensure (actual == sub expected && left == rest) "substitution or remaining budget changed"
    k := .call "S" [k]
  let order ← IO.FS.readFile "Examples/B64/Order.yuta"
  let front ← IO.FS.readFile "Examples/B64/Front.yuta"
  let .done _ _ _ [_,_,.order visit _ pattern _] ← IO.ofExcept (Induction.inspect order src front)
    | throw (IO.userError "expected three front cases")
  let sub := Equation.instantiate fun
    | "#0.0" => .call "Empty" []
    | "#0.1" => .call "A" []
    | _ => .call "B" []
  let (.ok (out,false),budget) := (visit.val pattern).run 65536
    | throw (IO.userError "open front failed")
  let (.ok (result,false),remaining) := (visit.val (sub pattern)).run 65536
    | throw (IO.userError "concrete front failed")
  ensure (result == sub out && remaining == budget &&
    Symbolic.showNode result == "First(Snoc(Empty, B), A)") "front substitution failed"
  let missing := cert.replace "induct More(ih);" ""
  let .pending [g] ← IO.ofExcept (Induction.inspect law src missing true)
    | throw (IO.userError "expected one open case")
  ensure (rejected (g.hole.fill (.univ 0))) "unrelated term filled a hole"
  ensure (rejected (g.resume (.call "More" [.call "field" []]))) "accepted wrong marker"
  let [_] ← IO.ofExcept (g.resume (.call "More" [.call "ih" []]))
    | throw (IO.userError "missing replay evidence")
  let bad := src.replace "i,S(j),b,S(e),q,w,h" "i,j,b,S(e),q,w,h"
  let m ← IO.ofExcept (Induction.cached law src none)
  let hit ← IO.ofExcept (Induction.cached law src (some m))
  ensure (hit.cert == m.cert) "changed certificate on cache hit"
  ensure (rejected (Induction.cached law bad (some m))) "stale source hit"
  ensure (rejected (Induction.cached (law.replace "S(k)" "k") src (some m))) "stale law hit"
  let .pending [invalid] ← IO.ofExcept (Induction.inspect law bad missing true)
    | throw (IO.userError "unexpected obligations")
  ensure (rejected (invalid.resume (.call "More" [.call "ih" []]))) "bypassed failed replay"
  let s := scheme [[],[.child]]
  let _ ← IO.ofExcept (certify s)
  ensure (rejected (certify {s with body := .ref "law0"})) "accepted invalid induction term"
  let badCapture := s.branches.map fun p =>
    if p.name == "law1" then {p with mode := .pass .linear} else p
  ensure (rejected (certify {s with branches := badCapture})) "linear capture escaped"
  IO.println "B6.4c2: 32 init and one front replay, scoped resumption, changed implementation, term and capture checks"
