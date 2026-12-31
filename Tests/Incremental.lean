import Yuta.Kernel.IndependentEntries

open Yuta.Term Yuta.Term.Incremental

namespace IncrementalTests

private def a : Entry := ⟨"A", ⟨.pass .reuse, .univ 1⟩, .definition (.univ 0)⟩
private def b : Entry := ⟨"B", ⟨.pass .reuse, .univ 1⟩, .definition (.global "A")⟩
private def input : Entry := ⟨"input", ⟨.pass .reuse, .univ 1⟩, .external⟩

private def check (closed : Bool) (xs ys : List Entry) : String :=
  match outcome (do
    let initial ← verify {} closed
    let first ← advance initial xs
    advance first ys) with
  | .ok _ => "ok"
  | .error msg => msg

#guard check true [a] [b] == "ok"
#guard check true [{a with binding := .index (.univ 1)}] [b] == "global capture"
#guard check true [a,b] [] == "ok"
#guard check true [] [b,a] == "unknown global"
#guard check true [a] [a] == "duplicate global"
#guard check true [a] [input] == "unresolved input"
#guard check false [a] [input] == "ok"
#guard check true [a] [{b with source := .definition (.global "missing")}] == "unknown global"

#print axioms verify_eq
#print axioms advance_eq

-- Change A's type while leaving the global used by B intact.
private def changed : Entry := ⟨"A", ⟨.pass .reuse, .univ 2⟩, .definition (.univ 1)⟩
private def c : Entry := {a with name := "C"}
private def usesC : Entry := {b with source := .definition (.global "C")}
private def before := append {} [a,c]
private def edited := append {} [changed,c]

#guard compatible before edited usesC
#guard !compatible before edited b
#guard !compatible before edited {usesC with binding := .index (.global "A")}
#guard !compatible before edited {usesC with source := .definition (.elim "F" [] (.univ 0) [.global "A"] (.global "C"))}
#guard !compatible before (append {} [a,{c with binding := .index (.univ 1)}]) usesC
#guard !compatible before (append {} [{a with name := "B"},c]) usesC
#guard compatible before (append {} [{a with source := .external},c]) b

private def old : Verified before true :=
  ⟨⟨before,by rfl⟩,
    by simp [Env.scoped, append, fixedAt, mapVars, before, c, a]⟩
private def fresh : Verified edited true :=
  ⟨⟨edited,by rfl⟩,
    by simp [Env.scoped, append, fixedAt, mapVars, edited, c, a, changed]⟩
private def hit : Verified (append before [usesC]) true :=
  ⟨⟨append before [usesC],by rfl⟩,
    by simp [Env.scoped, append, fixedAt, mapVars, before, c, a, b, usesC]⟩
private def miss : Verified (append before [b]) true :=
  ⟨⟨append before [b],by rfl⟩,
    by simp [Env.scoped, append, fixedAt, mapVars, before, c, a, b]⟩

#guard match refresh old hit fresh rfl with
  | .ok v => v.state == append edited [usesC]
  | .error _ => false
#guard match refresh old miss fresh rfl with
  | .error msg => msg.startsWith "type mismatch"
  | .ok _ => false

#print axioms reuse_sound
#print axioms refresh_eq
#print axioms refresh_audit

end IncrementalTests
