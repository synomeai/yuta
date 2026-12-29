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

/-- 別の構成子を認めた行を取り違えても、現在の項は承認できない。
証明の行を外せば、同じ項は通常の核で検査できる。 -/
private def confused : Bool := Id.run do
  let .ok ms := parseFile ("L.yuta","Library L { data B { A; Z; } fn a: B { A } fn z: B { Z } }")
    | return false
  let .ok b := accept ms | return false
  let rows := hints b.world
  let some a := rows["L.a"]? | return false
  let some z := rows["L.z"]? | return false
  let some proof := z.saved | return false
  let wrong := rows.insert "L.a" {a with saved := some proof}
  let retry := rows.insert "L.a" {a with saved := none}
  return (certify (replay wrong) ms).isOk == false && (certify (replay retry) ms).isOk

#guard confused

#guard rows.head?.any fun row => ({files := List.replicate 8193 row} : History).retain.rows == 0

end WatchCache

namespace WatchCache
open Surface.Reread

/-- 核の結果は固定したまま、再読する原文だけを取り替える。
行を交換しても、不一致を成功に変えてはならない。 -/
private def changedSource : Bool := Id.run do
  let .ok ms := parseFile ("R.yuta","Library R { data B { A; Z; } fn a: B { A } fn b: B { Z } }")
    | return false
  let .ok other := parseFile ("R.yuta","Library R { data B { A; Z; } fn a: B { Z } fn b: B { Z } }")
    | return false
  let .ok b := accept ms | return false
  let w := {b.world with defs := running b.world}
  let table := (BodyTable.prepare {} w).rows
  let some a := table["R.a"]? | return false
  let some z := table["R.b"]? | return false
  let wrong := (table.insert "R.a" z).insert "R.b" a
  return (cached {bodies := wrong} ms b).isOk && !(cached {bodies := wrong} other b).isOk &&
    !(everything other b).isOk && (BodyTable.prepare wrong w).misses == 2

#guard changedSource

/-- 未定義と定義済み、同じ名前の別の値を区別する。 -/
private def observed : Bool := Id.run do
  let t := UK2.Expr.global "x"
  let u := UK2.Expr.univ 0
  let ds := [("x",u)]
  let r := BodyTable.fresh ds (Index.lookup ds).get rfl "f" t u
  let rows := ({} : BodyTable.Rows).insert "f" r
  return (BodyTable.test rows ds).get "f" t u && !(BodyTable.test rows []).get "f" t u &&
    !(BodyTable.test rows [("x",.univ 1)]).get "f" t u

#guard observed
end WatchCache

namespace WatchCache
open Surface.Reread

/-- 型、原文が本体を要求するか、核が本体を持つかも照合する。 -/
private def changedType : Bool := Id.run do
  let i : RecordInput := ⟨.univ 0,.univ 0,[],true,true⟩
  match h : i.check with
  | .ok true =>
    let rows := ({} : RecordTable.Rows).insert "a" ⟨i,h⟩
    let test := RecordTable.test rows "a"
    return (test i).toOption == some true &&
      (test {i with declared := .univ 1}).toOption == some false &&
      (test {i with defined := false}).toOption == some false
  | _ => return false

#guard changedType
end WatchCache

namespace WatchCache

/-- 応答は入力引数まで一致した時だけ使う。古い版に戻るとその版が先頭になる。 -/
private def receipts : Bool := Id.run do
  let .ok ms := parseFile ("L.yuta","Library L { data B { A; Z; } fn id(x: B): B { x } }")
    | return false
  let .ok out := certify build ms | return false
  let b := release out
  let make := fun (xs : List String) => match h : response b xs with
    | .ok lines => some (⟨ms,xs,lines,none,build,b,h⟩ : Receipt)
    | .error _ => none
  let some a := make ["L.id","A"] | return false
  let some z := make ["L.id","Z"] | return false
  let some quiet := make [] | return false
  let pair := (({} : History).touch a).touch z
  let next := (pair.touch a).touch quiet
  return (pair.find ms z.args).any (·.val.lines == ["Z"]) &&
    (next.find ms a.args).any (·.val.lines == ["A"]) && (next.find ms z.args).isNone &&
    (next.find [] a.args).isNone && (next.find ms ["L.id"]).isNone

#guard receipts

/- 一つだけの充足部は捨てても共通部分の証明は残る。 -/
#guard match (split none []).next with
  | some p => (remaining (some p)).isNone
  | none => false

#guard match remaining (some ⟨⟨[],none,rfl⟩,checked.rows.take 1⟩) with
  | some p => p.rows.isEmpty
  | none => false

#guard match remaining (some ⟨⟨[],none,rfl⟩,checked.rows⟩) with
  | some p => p.rows.length == 2
  | none => false

end WatchCache
