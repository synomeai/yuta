import Yuta.Surface.Incremental.Session
import Yuta.Surface.Incremental.Cost

/-! 行が入れ違っても、照合に失敗した位置だけを作り直す。
入力と値の組自体が壊れた行は Entry.valid を満たせない。 -/
open Surface Surface.Incremental

namespace WatchCache

#print axioms Surface.Incremental.last_bind

private def files : Files :=
  [("1.yuta","Library A { }"),("2.yuta","Library B { }")]

private def rows := (scan [] files).rows

#guard (scan rows files).parsed == 0
#guard (scan rows.reverse files).parsed == 2
#guard (scan (rows ++ rows) files).rows.length == 2
#guard (scan rows [("1.yuta","Library A { ")]).modules matches .error _
#guard (scan rows [("2.yuta","Library A { }")]).parsed == 1

private def a : Surface.Module := {name := "A",items := [],role := .library,pos := {line := 1}}
private def b : Surface.Module := {a with pos := {line := 2}}

#guard a.same b
#guard decide (a ≠ b)

private def jobs : List FillingJob :=
  [⟨"A",[],[],[]⟩,⟨"B",[],[],[]⟩]

private def checked := refresh none [] jobs
#guard checked.rows.length == 2
#guard match (refresh none checked.rows.reverse jobs).parts with
  | .ok ps => ps.map (·.spec) == [some "A",some "B"]
  | .error _ => false

example (x : Entry parseFile) (msg : String) (bad : parseFile x.key = .error msg) : False := by
  rw [x.valid] at bad
  contradiction

end WatchCache
