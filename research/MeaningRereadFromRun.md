# 実行から原文の導出を取り出す

## 閉じた文、残る文、全体ビルド

**指定された第1段の文は偽。** `research/Right/Refl8.lean` で、具体的な `s` と
`marks` に対してその否定を証明した。初期表も終了時の表も空で、`Rests` も成り立つ。
この例の宣言名はパーサーが拒否する。パーサーを通った原文について誤訳を受理する例は見つかっていない。
`Program.right` の文と前提、採用した導出規則、核、`Reread.lean` は変更していない。
受理に関わる変更は許可された自由名の計算だけである。

**閉じた主な文**（名前空間と暗黙の引数は一部省略）

```lean
covers (ps : List Surface.Param) (b : Syn) : Covers ps b
track : ∀ n, TrackAll n
trackSame (p name e a t) : Tracks (sameBody p name e a t)
Visit.recorded (empty : first.waiting = [])
  (h : Visit (sameBody p name e a t) v first c) (i : f ∈ c.waiting) :
  ∃ old, Trail [] old ∧ Origin old f ∧ f::old <:+ c.waiting
Visit.complete (empty : first.waiting = [])
  (ok : everywhere n (sameBody p name e a t) v first = .ok out)
  (h : Visit (sameBody p name e a t) v first c) :
  Covered (sameBody p name e a t) v c ∧ Trail [] c.waiting ∧
  ResultTrail [] (sameBody p name e a t v c)
ExtractsNamed.bodies (h : ExtractsNamed s M fragment) : BodyRule s M all fragment
Right.Refl8.notGoal :
  ¬ ((_d : _root_.Param.Declared s) → s.holes = [] → Judgement.Extracts s marks (Rests s))
```

**残る文**。次の第1行は別の補題の候補。元の `Extracts` に含まれない名前の条件を
`Sees.knows` から渡す。これで今回の例を除けることと、この補題があれば第2行に進めることを
確かめた。第1行自体の証明は残っている。

```lean
(D : Declared s) → s.holes = [] → ExtractsNamed s M (Rests s)
programBodies (D : Declared s) (full : s.holes = []) : BodyRule s M all (Rests s)
Program.right (D : Declared s) (full : s.holes = []) (P : Program s M all views)
  (vw : views θ c m v) (nm : Names v x f)
  (ev : evalAt all N m [] (.name p x ts) = some w) (K : Nat) :
  At s M all K w (θ.act (.global f.key)) (θ.act f.ty)
```

**全体ビルド** `lake build Yuta yuta Tests` は失敗した。失敗したモジュールは
`Yuta.Surface.Compared` のみ。以下の2目標が残り、`Program.right` の公理は検査できていない。

```text
28:2   ⊢ ws = []
31:2   ⊢ ValueIs s (fun x => x = η) M v e a (check deep body a)
```

## 空の表から始まる反例

`Refl8` は `Kept3.declared` と `s.holes = []` を使う。手で作った `View` には
引数なしの宣言 `M.refl` があり、局所変数はない。ここで `Here`、結果の型の
`IsTy`、核の項の `In` が成り立つ。`Calm.rests` から `Rests` も得られる。

```lean
src := Syn.call {} (nm "refl") []
target := Expr.global "M.refl"
ok : everywhere 256 (sameBody {} "test" src N target) v c = .ok ((),c)
```

裸の `refl` と呼び出し `refl()` は照合器で別の経路を通る。後者は `function` で
宣言を引ける。`Reads.call` は `Ordinary` を要し、局所変数が見つからなければ
`Ordinary.name` の `(x == "refl") = false` が必要になる。構築子の規則も使えない。
`blocked` では導出の帰納法で変換と比較を取り除き、分岐では真の枝を選んだ。
`noSteps` は任意の `I` について `I c []` と `Steps ... I` が両立しないことを示す。
実際には `sameBody` 自体が成功するため、最初の `returned` だけで矛盾する。
表の由来に条件を加えてもこの例は除けない。

同じ宣言を含む文字列を `Surface.parse` で検査した結果は
`Refl8:1:33: refl has a meaning of its own; choose another name` だった。
`Program.names` と `Knows` はともにこの名前を除く。`Refl8.noKnows` も証明した。
そこで既存の `Extracts` を残し、次の別の命題を定義した。

```lean
def ExtractsNamed (s : Sig) (M : Marks) (fragment : View → Syn → Expr → Prop) :=
  Extracts s M (fun v e a => (∀ x f, Names v x f → (x == "refl") = false) ∧ fragment v e a)
```

`ExtractsNamed.bodies` は `BodyRule` が既に受け取っている `seen.knows` の第1成分を使う。
その先には既存の `Program.rightFromBodies` が使える。`Program` 側に条件を足す必要はない。

## 束縛と名前の比較

評価器の `fits`、`applyAt`、照合器の `bindPat`、`lambda` は、空文字であっても
変数パターンと引数の名前を環境に入れる。let の導入する名前はパターン通りである。
一方、match の等式名だけは空文字で省略を表す。この区別を `boundNames` にまとめた。
組の型では先の要素の名前が後ろを束縛する。組の値のラベルは束縛しない。
無名関数では従来どおり `asNames` で引数の省略記法を展開する。

`Syn.freeAt` と `Syn.free.tel` は構文木の大きさについての相互再帰。
適用の引数列を head に渡し、直接呼び出した名前だけにその引数列を記録する。
`Syn.free`、`Syn.refs` からたどる走査はすべて全域である。
`Pattern.unbound` と `Arm.unbound` は、環境で検索できなかった名前は選択したパターンで
束縛されていないことを示す。これを `Uses` の帰納法で使用し、`covers` を得た。

## 表の由来と再試行

`Origins.lean` の `Origin old f` は、登録前の表、保存した環境、フレーム、引数列、本体、
関数型がどう得られたかを記録する。関数型を開いた結果と、新しい引数の下で残りの本体を
全場合検査した `Covered` を含む。`Trail []` は空の表からこの登録を繰り返す。
`track` は `term`、`check`、`called` など19関数について、成功、要求、矛盾の
各経路でこの性質が保たれることを示す。登録を再利用したときは元の履歴を使う。
`reuseClosure` は、比較成功と既存の閉包の導出から、今の環境に導出を移す。
この補題で `Covers` を仮定する必要はなくなった。

`Retries.lean` は比較を含む `sameBody` に同じ性質を示す。`Visit` は初期状態と、
実際の要求で選ばれた `shapes` の枝だけをたどる。`Tracks.child` は
`Case.keep` に渡した表が形の選択で変わらないことを使う。
`Visit8.keptOrigin` と `Visit8.selected` は `Retry6` の例で、最初の登録の由来と、
任意の閉じた N の値について表がちょうど `[slot]` のまま続けられる枝の存在を示す。

`FromRuns.lean` の `AtRetry` は実行の経路、登録履歴、枝の等式の成立、
`atSplit` が一致する意味側の環境を持つ。`AtRetry.opened` は `TypedRequest` があれば
`openedCover` を使って再試行先にもこの条件を渡す。`DeadEnd.absurd` は
空の型の要素と異なる構築子の等式を、それぞれメンバーシップから排除する。
`fromVisits` は次の3条件の下で実際の `sameBody` に `Steps.extract` を適用した。
ここで `x := sameBody p name e a t`、`I := AtRetry s M v x first L θ`、
`D := language s M v θ` とする。

```lean
∀ {c Φ r}, I c Φ → x v c = .ok r →
  ∃ u, Reads D Φ (inputs θ v.vars) e u (θ.act a) ∧ Same D Φ (θ.act a) (θ.act t) u
∀ {c Φ ws}, I c Φ → x v c = .error (.never ws) → DeadEnd s v
∀ {c Φ u b ws}, I c Φ → x v c = .error (.open_ u b ws) → TypedRequest s M v L θ c u b
```

この3条件を読みの帰納法で作るところは未完。履歴に含めた `Covered` は実行の証拠であり、
捕捉した値の導出、型と等式を含む登録名の展開、`Same.each` の各引数での本体の導出は残る。
`Rests.done` が保証するのは、空の表から始めた `check` が成功した場合の終了表の空性に限る。
再試行先には直接使えない。従来の `Local`、`BodySyntax`、`Applied`、`Program.localRight`
などは一般の定理から置き換えられる段階にないため残した。

## 試験と変更ファイル

- `lake build yuta Tests.OneReread Tests.SourceMeaning Yuta.Surface.FromRuns research.Right.Refl8 research.Right.Visit8` は成功（482 jobs）。
- `lake env lean --run research/Right/Empty7.lean` は成功。`bindings` で空の引数名、
  変数パターン、let、等式名の省略と指定を検査した。
- `Empty7` の空文字の捕捉で refs は `["Z","","S","Z"]` となった。
  通常名 x と空文字の両方で核 Z を拒否、核 S を受理した。評価器はどちらも S。
- `lake env lean --run Tests/OneReread.lean` は21組、検出1727、影響なし42、見逃し0。
- `python3 Tests/one.py` は `one language: passed`。これらは回帰試験であり、
  受理集合の包含についての一般証明ではない。
- `MeaningRereadThirdGap.lean` の swapped は順に拒否、拒否、受理。3件目は評価も核も Z。own は全件受理。
  `MeaningRereadEtaGap.lean` の swapped は拒否、own は受理。
- `Yuta/Surface/` で変更したのは `Syntax.lean`、`Looks.lean`。後者は既存の失敗時の補題を
  外から使えるようにした。追加したのは `Coverage.lean`、`Origins.lean`、`Retries.lean`、`FromRuns.lean`。
- `research/` で変更したのは `Empty7.lean`、`Kept3.lean`、`Retry6.lean`。
  全域化で計算できるようになった箇所の補助証明を整理した。追加したのは `Refl8.lean`、
  `Visit8.lean`、この `MeaningRereadFromRun.md`。

## 公理の検査

```text
'Surface.Reread.Judgement.covers' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Judgement.reuseClosure' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Judgement.track' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Judgement.Visit.complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Judgement.trackEqual' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Judgement.trackSame' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Judgement.Visit.recorded' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Judgement.DeadEnd.absurd' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Judgement.fromVisits' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Judgement.ExtractsNamed.bodies' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Judgement.AtRetry.opened' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Refl8.notGoal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Refl8.noSteps' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Refl8.noKnows' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Refl8.ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Refl8.notExtracts' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Empty7.bindings' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Empty7.visible' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Empty7.captured' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Empty7.separate' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Empty7.different' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Empty7.rejected' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Empty7.notRests' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Empty7.noDerivation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Empty7.arbitrary' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Visit8.keptOrigin' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Visit8.selected' depends on axioms: [propext, Classical.choice, Quot.sound]
```
