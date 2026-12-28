# 比較のための引数と待つ関数の範囲

## 文と前提の差

- `Reread.equalAt` は関数に未知の引数を与えて再比較するとき、再帰呼び出しを
  `equal.holds` に渡す。同じ番号を外の再実行に持ち越さない。
- `Made` に `InScope`、`Good` に `Captured` を加えた。前者は表の名前が有効で、
  保存した世界・宣言の本体が一致し、型と捕捉した値・型が範囲内にあること、
  後者はその値が型の要素であること。両述語を入力とする補題はこの分だけ前提が強くなり、
  出力とする補題は保存も証明する。`Made.back`、`Good.back` で状態を進めるときには
  表が同じことを要求する。`Made.keep`、`Good.keep_iff` は残す表についても範囲と捕捉を確認する。
  `Says.later` の名前が有効という独立の前提は不要になった。
- `Here.on` は終了時の表が空であることを要求する。表が増える場合は
  `Says.atWithTable` が新しい名前と解釈を同時に返す。
- `Rests.opened` と `Rests.never` を削り、`Rests` とそれを参照する `Program.told` から
  `Filled` の要求を外した。`Rests.done` は残る。`Program.right` の文は変更していない。
  `comparedEmpty` は開くときにも表が空という前提を明記した限定版であり、
  元の `compared` の証明は未完了。この条件を `Program.told` に加えていない。
- 研究用の旧反例 `Kept3.freshRequest`、`etaFresh`、`etaNotInterpreted`、
  `Eta3.privateArgument`、`accepted` は旧定義についての文だった。
  新定義では直接の成功・要求の不在・誤訳の拒否を調べる。
  `Eta3` の試作用の比較関数は削り、本体の `enter` を使う。

## 結論と方針

`EtaGap` の誤訳は拒否され、同じ原文から作った翻訳は通った。旧 `etaNotInterpreted` の
例は、最初の呼び出しで成功して開く要求を出さない。一方、`Reads` の現行の文には
`Declared` かつ穴のない署名で反例がある。全体の証明は未完了。

宣言と無名関数は定義元・変数環境・残った引数・本体の組として扱う。
呼び出しの読みは `readCalled` で保存済みの環境を復元し、引数を一つ足し、
残りを既存の `lambda` の帰納仮定に渡す。無名関数用の別の帰納法を増やしても、
引数が定義域に属するという情報は復元できない。`enter` と `Program.knows` の帰納法への
統合はまだできていない。

## 名前の範囲

`leaveBinder` は内側の状態を戻して、外から見える大域名への要求を `opens` で通す。
`equal.holds` はその場ですべての場合を調べ、失敗を偽にし、開始時の状態で真偽だけを返す。
両者は要求の扱いが違う。一つの例外処理に統合すると、正当な外への要求を消すか、
比較中の仮定を再び外に出すことになる。既に成功時の状態復元はそれぞれ
`leaveBinder` と `everywhere` に集まっているので、終了処理は分けた。

### `Reread.lean` の `fresh` 全11か所

| 行 | 呼び出し元 | 名前を使う範囲と外に残るもの |
| --- | --- | --- |
| 529 | `written` の組型 | 後半の型を `below` で読み、`bindIn` で束縛変数に戻す。番号と環境の項目は呼び出し側の状態に残る。 |
| 605 | `params` | 後続の引数と結果型を `below` で囲み `bindIn` で閉じる。同じく番号と項目は残る。 |
| 685 | `lambda` | `outside` は引数を開く要求を通さない。成功した本体は `bindIn`、待つ本体は内側の `everywhere`。登録時の枠に引数の項目はあるが、保存する変数環境は `within` の外。 |
| 896 | `equal` の待つ関数 | `called` と比較を一緒に `holds` で囲む。引数の割り当てまでの状態は残るが、内側の仮定は出ない。 |
| 903 | `equal.under` | 両本体に代入した後の比較を `holds` で完結。番号と項目は残る。 |
| 952 | `equalAt` | 今回の修正箇所。再比較の要求を `holds` で閉じる。結果の状態には割り当てまでが残る。 |
| 994 | `data.indices` | 後の添字の型に使用。状態は同一データ宣言の残りに続くが、変数は `within` まで。宣言を実行する `go` が状態を捨て、開く要求は拒否する。 |
| 1013 | `data.fields` | 後のフィールドと結果型に使用。次の構成子まで番号と環境は続く。添字と同じく外で再試行しない。 |
| 1058 | `enter` | 宣言引数。引数を全部作った後に `everywhere` を始めるので、すべての再試行で同じ名前が同じ値を指す。 |
| 1085 | `declaration.says_` の組型 | 後半の型を `within` で読む。要求は署名全体の `everywhere` に届き得る。成功後は開始時の状態に戻す。 |
| 1097 | `declaration.says_` の関数型 | 後続引数と結果型に使用。組型と同じく署名の再実行範囲内。宣言本体の `enter` の前に `set start`。 |

`fresh` 自体は環境と次番号を更新する。環境に名前が残ることと、その名前を含む仮定が
番号を巻き戻した後の読み直しに渡ることを区別した。署名の再実行で番号と変数の対応が常に同じという一般定理は未証明。

## 引数の型が要る箇所

`research/Right/Argument4.lean` で `E` を空の型、`N` を `Z, S` の型として
`fn(x){ match x {} }` を `E → N` で実際に登録した。`η` がこの関数に
`λ (_ : E). Z` を与えると、新しい `Made` と `Good` が成り立つ。
正しく型の付いた閉じた引数は一つもない（`noArg`）。
ところが表の名前を `F` として `F Z` 全体は β 簡約で `Z` と等しく、
`Is ... (F Z) N` が成り立つ。`goesOn` は保存された空の分岐を実行して
`.never` を返す。`Z` のパターンとの照合も同じ。これは型の付かない適用を
証明側で直接作った例で、原文が誤って受理された例ではない。

- `callsNeedDomain : ¬ CallsTyped s 64`
- `patNeedsDomain` は `Good` と結果の `Is` を満たす解釈で、
  `bindPat 66 (.ctor {} "Z" []) callZ N` にどんな事後条件を与えても
  `Says` が成り立たないことを示す。`Reads.bindPat` の前提自体が不足している。
  登録した関数が型の付いた引数で正しいという条件だけではこの例を除けない。
- `argumentNotTyped` は同じ解釈で `Is ... z void` を否定する。`notReads` は
  `¬ Reads s 66`。さらに `readsStatementFalse` で現行の帰納法の結論自体を否定した。

```lean
theorem readsStatementFalse :
    ¬ (∀ {σ : _root_.Param.Sig}, _root_.Param.Declared σ → σ.holes = [] → ∀ n, Reads σ n) :=
  fun h => notReads (h declared rfl 66)
```

同じ例は待つ値の存在にも影響する。呼び出し元の変数に `y := F Z : N` を加える。
`invalidView` で `Made` と `Good` が保たれる。次の関数の本体で `y` を分解すると、
`checkedNever` の通り不可能な枝になる。このため `lambda 80` は `N → E` で
成功してしまう（`readImpossible`）。ところが `Z : N` があるので、この関数型の
閉じた要素はない（`Kept3.noClosed`）。`noLambdaValue` はこの実行の `AsIs` を否定し、
`notReads80` は `¬ Reads s 80` を示す。

さらにその関数を `h` に渡した後で外の変数 `n` を開くと、`sameBody` は
`N → E` の登録を持った表を返す（`nextRequest`）。`nextNotInterpreted` の文は次の通り。

```lean
∃ η, Good names η s localView afterFn ∧
    ∀ T, T afterFn.waiting → ¬ InterpretsOpen s nextTest localView names η T
```

`T` は最初に正しく登録した表を許す限り任意。違いを生む `y` は表に入っていない。
比較用の新しい引数は一切使わず、`check` の段階で要求が出る。従って
`equal.holds` をさらに増やす修正は行わなかった。この例を原文の受理の反例、
あるいは `Program.right` の否定とみなすことはできない。

## 通った証明

- `holdsRun` は `equal.holds x v c = .ok ((everywhere 256 (requireTrue x) v c).isOk,c)`。
  `holdsCovered` は真なら全場合を調べたことを導く。`equalAtError` は
  `equalAt n a l r v c = .error e → (∃ m, e = .wrong m) ∨ equal deep l r v c = .error e`。
  表の空性は不要。`equalAtSame` は従来と同じく空の表、`Made`、`Good`、
  両辺と型の名前の範囲、型の意味を仮定し、比較が真なら `Meets` を導く。
- `InScope.mono`、`InScope.view`、`Captured.ext` により、登録、束縛、場合分け、
  `keep`、呼び出し元への復帰で名前と捕捉を保存する。`Kept3.dormantExcluded` と
  `staleExcluded` で旧開始状態を排除し、`previousScoped` と `reuseOld` で既存の
  登録は再利用できると確認した。`Kept3.unfaithful` が示すように、
  この条件から本体と解釈の一致までは得られない。
- `Says.withView` は世界と宣言の本体が合い、保存した変数が範囲内で型を持てば、
  保存環境の読みの結果を呼び出し元に戻す。`waitingIs` で登録された名前に型を与えた。
  `readCalled` は `lambda n` の帰納仮定、表の所属、関数型への `settle`、
  引数の `Is ... x a` から `ValueIs ... (subst [x] t) (called (n+1) f x)` を導く。
  `readGoesOn` は直接適用に対して同じ結果を `goesOn (n+2)` の `Says` に持ち上げる。
- `sameBodyError` は外に届く要求・矛盾を `comparisonStart`（`check` と最初の `equal`）
  に絞る。その読みについて拡張先の各状態で `Says` を仮定すると、
  `sameBodyInterprets` が `InterpretsOpen ... (fun _ => True)` を、
  `comparedBranch` が `everywhere` の成功から対応する解釈で
  `check` が成功し `equalAt` が真になる枝を与える。`Says.atWithTable` と
  `comparedAt` では、読みの前後の二つの解釈と結果の `El` を保持する。
  これらは表が空であることを要求しない。真から `Meets` までを得る
  `comparedEmpty` には、読みの `ValueIs` と成功時・要求時の表の空性が要る。
- `speakLambdaWithClear` は `Speaks ... n` と `ClearLambda ... n` を仮定して、
  終了時に表が空の `lambda (n+1)` について従来の `speakLambda` の結論を示す。
  `outsideLeaves` が与えるのは内側の結果が表の名前に依存しないこと。
  内側の表そのものは空と仮定しない。`laterRun` の両経路で最後に表が空にならないことも使った。

## 残った文と次の補題

`lake build Yuta yuta Tests` は失敗。`Typing.lean` の未解決の目標は次の3か所。

```lean
-- 376 readBindPat と 587 readArms
∀ i, i < n → CallsTyped s i
-- 507 readLambda
∀ θ, Good L θ s v (c.more a) → P θ ∧ Good L θ s v c →
  ∃ u, Shut u ∧ El s.fams u (θ.act g)
```

`Reads` の文を固定したままでは上の反例により全体を証明できない。
次は `Is` を結果についてだけ用い、`apply` の各段階で引数を検査した証拠を
`Vars`、`Captured`、`settle`、`reached` に沿って保存する必要がある。
次の文で `FromReading` はその証拠を含む予定の述語名で、まだ定義・証明していない。

```lean
-- 直接適用に到達したとき、readGoesOn に渡す前提を取り出す
FromReading s P L v c (.app (.global key) x) result →
c.waiting.find? (·.name == key) = some f →
settle f.type v c = .ok (.pi k b a t,c) →
Is s (Now s P L v c) L x a
```

`FromReading` を現在の `Is` で置換できないことが `resultTyped` と
`argumentNotTyped` の組である。入れ子の適用、`elim`、`split` では、
呼び出し結果を元の位置に戻しても型が保たれる証拠が要る。
加えて表の解釈が捕捉時の原文の関数と引数ごとに一致することと、
`everywhere` の各枝の結果を一つの閉じた関数にまとめることが未証明。

`Compared.lean` で空の表の版を使うには次の条件が残る。

```lean
∀ e u b ws, e.waiting = [] → check deep body a v e = .error (.open_ u b ws) → ws = []
```

`noFn` なら `calms` から従う。これを一般の本体に仮定すると表を引き継ぐ場合を
除いてしまう。`readFn`、`checkedFn`、`notResting` は `E → N` の本体が
正しく比較を通っても `Rests.done` が成り立たない例。
`Program.told` の最後の `Rests` まで不要にするには、`comparedAt` で得た
`equalAt ... = .ok (true,z)` を本体に忠実な解釈の下で `Meets` に変換し、
`Speaks` でこの解釈を使う必要がある。`Speaks.lean` の `speakLambda` では
`Clear d t` かつ `d.waiting ≠ []` のときの本体の意味が残る。
`Program.right`、その上の証明および `Parts.lean` の変更は全体ビルドで未確認。
`Syn.free` は依頼通り触れていない。

## 試験

Lean と Lake は直列で実行した。変更後に調べた範囲で、正しいプログラムが新たに
拒否された例はなかった。あらゆる入力について受理を保存する証明ではない。

| 実行内容 | 結果 |
| --- | --- |
| `lake build Yuta.Surface.Here Yuta.Surface.Calm Yuta.Surface.Keeps research.Right.Argument4 research.Right.Eta3 yuta Tests.OneReread Tests.SourceMeaning Tests.SourceMain Tests.SourceGaps Tests.SurfaceNames Tests.SourceSearch` | 437 ジョブ成功。依存先の `Cases`、`Says`、`Looks`、`Calls`、`Reads`、`Meets`、`Branch`、`Kept3` も含む。 |
| `lake env lean --run research/MeaningRereadEtaGap.lean` | base と own は OK。swapped は拒否。誤訳は Z、原文と自身の翻訳は S。 |
| `lake env lean --run Tests/OneReread.lean` | 21 組すべてで missed 0。前回の `.lake/third-one.log` と `cmp` で一致。 |
| `TMPDIR="$PWD/.lake" python3 -B Tests/one.py` | `one language: passed` |
| `lake env lean --run Tests/SourceMain.lean 400` の SourceMeaning | 1,680 呼び出し、法則609件、不一致0、スキップ18件。 |
| 同じ実行の SourceSearch と lex | 通常400/400受理、30,544呼び出しと127等式で差0。lex 400/400受理、7,960呼び出しで差0、再照合で指摘0。 |
| `lake env lean --run Tests/SourceMain.lean holes 400` | 400/400受理、65,128呼び出しで差0。 |
| `lake env lean --run Tests/SourceGaps.lean` | 実行成功。`not seen` の項目もある観測用試験。例えば `the same, from a law with inject` は `not seen`。 |
| `lake env lean --run research/MeaningRereadThirdGap.lean` | base と own は全組 OK。swapped は最初の2組で拒否、3組目は OK。 |
| `lake build Yuta yuta Tests` | 上記 `Typing.lean` の3か所で失敗。 |

## 変更ファイル

- `Yuta/Surface/Reread.lean` は `equalAt` とそのコメントだけ。核は変更していない。
- `Yuta/Surface/Cases.lean`、`Says.lean`、`Looks.lean`、`Calm.lean`、`Parts.lean` で表の条件とその保存を修正。
- `Yuta/Surface/Typing.lean`、`Compared.lean`、`Speaks.lean` から独立に検査できる部分を
  同じディレクトリの `Calls.lean`、`Reads.lean`、`Meets.lean`、`Branch.lean`、`Here.lean` に分けた。
- `research/Right/Eta3.lean`、`Kept3.lean`、`Argument4.lean`、`MeaningRereadWaiting.md`。
  `Eta3` の比較の複製は不要になった。旧 `Direct.route`、`Bind.bindOK`、
  `Result` の `Justified` と `Routed` は今回使っていない。旧ファイルは削除していない。

## `#print axioms` の出力

成功した対象と、`Typing.lean` 内で個別に通った条件付きの2補題について、
ファイル位置と Lake の接頭辞を除いて記す。未完の `reads` については Lean のエラー回復で
`sorryAx` が表示されるため、証明済みの一覧に含めていない。ソースに証明の穴を埋める
代用の項や公理は追加していない。

```text
'Surface.Reread.Good.keep_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Made.keep' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Covered.withTable' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Covered.good' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Says.withView' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Grow.restore' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Says.interpretsOpen' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.opensOuter' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.opensOut' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Says.openUp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Says.below' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Says.outside' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.laterRegister' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.laterRun' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Made.register' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Good.register' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Is.reached' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.sameWaitingLooks' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Says.later' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Says.everywhere' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Covered.says' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.readGoesOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.waitingIs' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.readCalled' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.keep' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.holdsRun' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.holdsCovered' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.equalAtError' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.equalAtSame' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.comparedEmpty' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.sameBodyError' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.sameBodyInterprets' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.comparedBranch' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Calm.rests' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Kept3.staleExcluded' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Kept3.previousScoped' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Kept3.reuseOld' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Kept3.dormantExcluded' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Kept3.unfaithful' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Kept3.etaAccepted' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Kept3.noFreshRequest' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Kept3.etaSuccess' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Kept3.etaPrivate' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Kept3.escaped' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Kept3.keptGood' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Kept3.reserved' depends on axioms: [propext]
'Right.Kept3.bothVisible' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Kept3.retainOuter' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Kept3.retainRequest' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Kept3.retainLaterRequest' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Kept3.retainBelow' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Kept3.privateResult' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Kept3.filled' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Kept3.emptyConclusionFails' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Kept3.made' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Kept3.good' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Kept3.covered' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Kept3.declared' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Kept3.actual' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Kept3.noClosed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Eta3.observed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Eta3.kernelZ' depends on axioms: [propext, Classical.choice]
'Right.Eta3.rejected' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.comparedAt' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Here.on' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Says.atWithTable' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Says.at' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.speakLambdaWithClear' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Argument4.noArg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Argument4.argumentNotTyped' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Argument4.nextRequest' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Argument4.nextNotInterpreted' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Argument4.readsStatementFalse' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Argument4.noLambdaValue' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Argument4.notReads80' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Argument4.notReads' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Argument4.readImpossible' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Argument4.checkedNever' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Argument4.invalidView' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Argument4.readFn' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Argument4.checkedFn' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Argument4.notResting' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Argument4.patNever' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Argument4.patNeedsDomain' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Argument4.registered' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Argument4.scopedFn' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Argument4.hasValue' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Argument4.resultTyped' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Argument4.stopped' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Argument4.callsNeedDomain' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.readBindPatWithCalls' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.readArmsWithCalls' depends on axioms: [propext, Classical.choice, Quot.sound]
```
