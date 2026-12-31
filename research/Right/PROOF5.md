# 読み直しが使う適用の型

## 文と前提の差

従来の無条件の帰納仮定を `Unrestricted`、型導出を加えた第一案を `DerivedReads` と区別する。両方とも反例がある。後者は値について従来の `Is` に核の型導出 `Yuta.Metatheory.Judges` と `Domains` を加える。開始時の `Made` に、大域名の一意性、変数・保存した変数・等式の型導出、それらに現れる呼び出しの引数の型、大域名の値が型に属することを加える。核と実行時の照合は変更しない。

現行案 `Reads` の開始条件は `Ready`、入力は `ReadyValue` とした。
生の導出が保存されない場合に備え、`InCase` は核で検査済みの葉、場合の等式を使う型変換、
二つの部分導出を持つ適用を区別する。変数・捕捉・等式にもこの条件を課す。
`RealizesTable` は表に実在する各関数について、引数に導出があり、読みがたどる経路を
検査できるとき、保存された本体の実行と登録名の適用が一致することを要求する。
パターンの入力にはさらに `PatPath`、列には `AllPaths` を要求する。
`Program.right` の文と核に変更はない。

旧 `reads : ∀ n, Reads s n` の無条件の証明は成立していない。
今回証明したのは `readsWith (step : ∀ i, Reads s i → ReadStep s i) : ∀ n, Reads s n`。
旧 `readBindPatWithCalls`、`readArmsWithCalls` の全状態での `CallsTyped` は使わず、
`readBindPat` と `readArms` は後述の経路を要求する。`readLambda` には
`LambdaStep`、`readApply` には `ApplyStep` を加えた。旧帰納仮定を参照する補題は
`Unrestricted` を明記した。旧反例を述べる `Argument4` の名前もこれに合わせた。
`compared` の文は維持した。追加した `comparedReady` はこれより条件の強い別の補題である。

## 結論

`Yuta.Surface.Typing`、`Yuta.Surface.Branch`、`Yuta.Surface.Here` と研究用の例は
ビルドできた。全体は `Compared.lean` の二つの目標で止まる。
現行案の `Reads` 全体の真偽は未確定である。
`Ready` を直接使う方法には、`compared` の全前提を満たしても
`Ready` が成立しない例がある。実行時の受理を変える修正はしていない。

## 選んだ形

核の `Judges.app` は、関数の導出と、引数が定義域に属することの導出を持つ。最後に型変換していても適用規則まで戻れる。引数を取り出すには登録名が別の型の項目も指していないことも必要になる。値全体の簡約結果しか見ない `Is` では、使われない引数の情報が消える。

呼び出し時に引数を再検査する案は、照合が使う場合ごとの等式と核の変換が同じとは限らず、再検査の失敗によって従来の受理を変え得る。まず証明で導出を保持する。

## 最初の検査

`appJudgment` は末尾の型変換を剥がす。さらに大域名の一意性と関数の型導出から
`appliedAt` が引数そのものの導出と戻り型の変換を得る。
`Right.Checked5.noDerivation` は `∀ a, ¬ Judges afterFn.env [] callZ a`。
`excludesCall` が `callsNeedDomain` の項を、`excludesLocal` が
`noLambdaValue` の変数環境を除く。実行時の分岐は増やしていない。

`Flip5.lean` は `include_str` で `Examples/Box/Client.yuta` を読み、
パーサの結果で `flip(b: Bit): Bit` の本体、二つのパターンと返す名前を検査する。
Lean の証明では位置を消し、`Bit, No, Yes` を既存の二要素の模型の `N, Z, S` に
付け替えて無名関数として登録した。両方向の適用を計算し、`El.lam` と `El.data` で
反転の解釈を作った。`exampleChecked` は条件を満たす解釈で `flip(No)` が `Yes` と
一致する例。ファイル全体の正しさをこの一例から結論していない。

## 再検査で分かったこと

- `Input5.notEnough`。空の型 `E` のモジュール入力 `u` を環境に置くと、
  `F u` に核の導出がある。`Good.typed` は external のみを扱い、部分的に作った環境の
  moduleInput に値を要求しない。このため `F u` 全体の `Is` と核の導出があっても、
  `u : E` の意味はなく `bindPat` が `.never` になる。従って環境に対する相対的な
  導出だけでは足りない。正しくリンクされたソースプログラムへの反例ではない。
- `Flip5.notFaithful`。同じ登録に定数関数を割り当てても型は合う。
  `equalAt N Yes (F No)` は真だが、その解釈では `Meets` が偽になる。
  比較の証明には登録した関数の解釈が本体と一致する条件も要る。

- `Dependent5.lean` の `derivedFalse : ¬ DerivedReads s 66` はこの問題を
  `bindPat` だけで再現する。第一成分の型を `C Z = N`、`C S = N × N` とする。
  `F Z` で分岐し、Z の枝は `(Z,Z)`、S の枝は `((Z,Z),Z)` を返す。
  入力に核で型が付き、実際の引数も正しい。全大域名に型の合う値がある。
  読み直しの F は反転なので取り出した第一成分は `(Z,Z)` となる。
  F に定数 Z を割り当てた解釈では `C (F Z) = N`。解釈を拡張しても F の値は変えられず、
  組は N の構成子と一致しない。従って型導出の保存に加えて本体との一致も必要である。
  これは登録済みの表に任意の解釈を与えられる証明の前提の反例で、実行時の誤受理を示さない。

## 呼び出しをたどる条件

`Focus` は適用の左辺、除去の対象、組の分解の対象をたどる。
`Domains` は引数の型、`CallsAt` はその引数で保存した本体を呼ぶときの
`Says` と、成功時の登録名の適用との `Agree` を要求する。
`CheckedPath` は `settle` の結果でこの二つを調べ、実際に次の値を得た場合だけ続く。
`Says.bindRun` により成功した計算の等式を次の補題で使える。
`goesOnChecked` と `reachedChecked` はこれらを仮定した条件付きの証明。
`Input5.excluded` は空の型の入力を除き、`Flip5.positive` と `rereadFlip` は
反転を解釈に選んだ場合に条件が成立し、値の型が保存されることを示す。

## 場合の等式と核の変換

`Conversion5.lean` では、実際の `shapeOf` が `$0 = Z` を学ぶ場合を作った。
`branchStart`、`branchGood`、`typeOfDomain`、`expected` が開始条件と
`C $0` の核・意味の両方の型を示す。`check 64 Z (C $0)` は Z を返す。
しかし核の変換だけでは `Judges branch.env [] z domain` が偽になる。
もし変換できれば、$0 に S を代入しても N と組型が合流するはずで、正規形の一意性に反する。
`notPreserved` はこの保存則の否定である。

同じ枝で `(x : C $0) → N` の反転関数を登録してから Z を渡すと、
`appliedHere` が示す通り適用 `F Z` が得られる。
`noRawCall : ∀ a, ¬ Judges active.env [] callZ a`。
一方、`caseZ` と `caseCall` は `InCase` で両方に導出を与える。
`InCase.toIs` が意味を保存し、`InCase.call` が表の実際の型から
場合ごとに簡約した定義域を取り出して適用する。実行時に核の検査を再度課す案には
この具体的な違いがある。ソースプログラム全体の受理差を示す例ではない。

## 帰納法の各段階

- `Says.bindWith` は、成功した場合に次の解釈の条件 Q を選び、開始時の各解釈に
  Q を満たす拡張があることを要求する。型の合う解釈をすべて含める旧 `After` では、
  反転の代わりに定数関数も許す。`Flip5.afterFails` は型の合う結果を受け取った後でも
  `¬ Ready s afterLambda allowed env table` が成り立つことを示す。
  `Advance` は拡張の存在と元の解釈への制限の両方を保存する。
- `Ready.callsAt` と `goesOnReady` は、表の解釈が正しく、呼び出す引数に必要な
  経路があれば、その呼び出しが元の適用と一致することを示す。
  `readApply` は実際に読み取った引数の導出を場合の等式で変換し、適用の導出を作る。
  引数を読んだ後の `Advance` と保存される導出は `ApplyStep` の仮定である。
- 旧376行の `readBindPat` と `readBindAll` は `readPatterns` の相互帰納法で証明した。
  `PatPath` と `AllPaths` は実際に取り出した組や構成子の成分へ進む。
  全ての状態で `CallsTyped` が成り立つとは仮定しない。終了時の表が空なら、
  `keep` から開始時も空で、`Calm.reached` と `calms` から途中でも空となる。
  `emptyPaths` と `Here.pattern` でこの場合の経路の前提を外した。
  `Spoken` と `Halts` の計4か所をこの補題に切り替えた。両モジュール自体は未検証。
- 旧507行の `readLambda` は、パラメーターがない場合は残りの `check`、
  ある場合は内側の読みと、場合分けを通過した後の `Realizer` を仮定する。
  `Realizer` は全ての閉じた引数に同じ式を代入して得る本体の型を述べる。
  引数ごとに別々の値が存在するだけでは一つの Lean の `Expr` は取り出せない。
  `El.lam` による関数の構成と `Says.later` への受け渡しを証明した。
- 旧587行の `readArms` は、パターンの成功・不一致の実行に沿って
  `ArmStep` の条件を使う。再度分解するときに `reachedChecked` を使う。
- `Ready5.lean` で新しい `ReadyValue` と `Ready` についても
  `Argument4.excludesCall` と `excludesLocal` を確認した。
  `initialReady` は `flip` の登録前、`step` と `typedLambda` はその関数、
  `typedPattern` と `matchesYes` は登録後の具体的な `F Z` に対する証明。
  登録後の全引数について `Ready` が保たれるという一般化はしていない。

## 比較への接続で見つけた反例

1. `Bridge5.accepted` と `noBridge`。既存の `Kept3.etaView` にある変数 u は
   大域名 u で、解釈では正しく型の付いた定数関数である。環境の項目は $0 だけである。
   `Made`、`Good`、空の表、両辺の名前の範囲、型の意味、`Rests`、
   `everywhere` の成功が全て成立する。ところが `∀ P, ¬ Ready s P live etaView before`。
   `inputMem` は大域名の `InCase` 導出から核の環境の所属を取り出すので、
   この名前には導出を付けられない。これは `compared` の結論の反例ではない。
   核の環境に名前が載ることを要求する新しい帰納法を、その前提から一律に呼ぶ方法の反例である。
2. `Request5.lean`。tag が Z の枝では Z を返す。S の枝では関数を登録してから
   n を分解し、その先は値として読めない式にしてある。`sourceDone` と `rests` は
   任意の空の表から成功したときに表が空であることを証明する。開始時に tag が Z なら
   比較は成功する。他方、tag が S という等式で始めると、同じ型の表と空の待ち表から
   読んでも n を開く要求に登録が残る。`cleanFalse` はこのため任意の開始状態についての
   空性を否定する。実際の比較ではこの別の開始状態に到達しないことを
   `RetryFrom.only` と `reachableClean` で確認した。この例の原文は Lean で組み立てた
   構文木で、型検査済みのソースプログラムではない。

`comparedAlong` は任意の追加条件を開始時と実際の再試行で保存すれば、
その条件の下での読みの健全性を使えるようにした。旧 `comparedEmpty` は条件を真にして得る。
`comparedReady` は `Ready`、`Reads s deep`、要求時の表の空性と
次の場合での `Ready` の保存を仮定して `Meets` まで導く。
本来の `compared` では `RetryFrom` を使い、到達する枝、元の解釈の拡張、`Made`、
`Good` をそろえた。上の二つの反例から分かる通り、全変数の導出や全状態での表の空性を
この定理の前提に加えるのは強すぎる。

## 残る文

`Typing.lean` で `readsWith` を閉じるための文は次の通り。これは未証明である。

```lean
∀ {s : _root_.Param.Sig}, _root_.Param.Declared s → s.holes = [] →
  ∀ n, Reads s n → ReadStep s n
```

`ReadStep.core` は `written`、`family_`、`indices`、`params`、`term`、
`build`、`fields`、`function` の8項目。これらの旧補題は
`Unrestricted` を仮定したままで、新しい帰納仮定に接続していない。
ほかに `ReadStep.lambda`、`.apply`、`.arms` が要る。
先に必要なのは適用の引数を読んだ後の保存である。

```lean
∀ {P L v c f a xs}, Ready s P L v c → ReadyValue s P L v c f a →
  ApplyStep s n P L v c f a xs
```

この文は、`Reads s n` の下で、引数の読みが成功した実行ごとに
`Advance` を満たす解釈と、関数・引数の導出があることを要求する。
型だけを返す `TermIs` から Q を `After` に固定する案は `afterFails` で破れる。
登録時と `Case.keep` で本体と一致する解釈を選び続ける証明と、宣言・無名関数に共通の
本体の証明から `Realizer` を得る部分が残る。

`Compared.lean` の28行と31行で、定理の既存の前提と次の共通条件の下に二つの目標が残る。

```lean
history : RetryFrom v body a c e
st : e.waiting = []
sub : ∀ k, L k → M k
ext : Ext L θ η
me : Made M v e
ge : Good M η s v e

-- 28行
request : check deep body a v e = .error (.open_ u b ws)
⊢ ws = []

-- 31行
expected : IsTy s (Now s (· = η) M v e) M a
⊢ ValueIs s (· = η) M v e a (check deep body a)
```

一つ目は現在選んだ空の表を保つ証明で必要になる条件である。これ自体が必須かは未確定。
非空の表を許す場合は `comparedBranch` の先で、表を含む解釈について
`equalAt` の成功から `Meets` を導き、終了時に表が空であることを要求する上位の証明との
接続も必要になる。二つ目は `noBridge` があるので、比較の前提で許される変数に対して
どこまで導出が必要かを区別する必要がある。
`Speaks`、`Spoken`、`Halts` に旧 `reads` の利用が計9か所残る。
`ClearLambda` の非空の表の場合と `Program.right` は未完了。
`Syn.free` は変更していない。

## 試験

- `lake build research.Right.Request5 Yuta.Surface.Here Yuta.Surface.Typing Yuta.Surface.Calm Yuta.Surface.Keeps yuta Tests.OneReread Tests.SourceMeaning Tests.SourceMain Tests.SourceGaps Tests.SurfaceNames Tests.SourceSearch` 成功（459ジョブ）。研究用の他の5番の例も推移的に含む。
- `lake build Yuta yuta Tests` 失敗。`Yuta.Surface.Compared` で上記の2目標が残る。
- `lake env lean --run Tests/OneReread.lean` は21組で変更検出1727、効果なし42、見逃し0。
- `lake env lean --run Tests/SourceMain.lean 400` は `SourceMeaning` の1680呼び出し、609件の法則、18件のスキップ。通常の生成400本を全て受理し、30544呼び出しと127等式で差異0。lex 400本は7960呼び出しで差異0。
- `lake env lean --run Tests/SourceMain.lean holes 400` は400本を全て受理、65128呼び出しで差異0。
- `lake env lean --run Tests/SourceGaps.lean` は各試験の期待値と一致。`Tests.SurfaceNames` はビルド時の検査に成功。
- `lake env lean --run research/Right/ThirdGap.lean` は swapped が順に拒否、拒否、成功。各 base と own は成功。`research/Right/EtaGap.lean` は swapped 拒否、base と own は成功。
- `TMPDIR="$PWD/.lake" python3 -B Tests/one.py` は `one language: passed`。

## 変更ファイル

- `Yuta/Surface/` の `Checked.lean`、`CallPath.lean` を追加。
  `Says.lean`、`Reads.lean`、`Typing.lean`、`Branch.lean`、`Compared.lean`、
  `Here.lean`、`Spoken.lean`、`Halts.lean` を変更。
- `research/Right/` の `Argument4.lean` を変更。
  `Checked5.lean`、`Input5.lean`、`Flip5.lean`、`Paths5.lean`、`Dependent5.lean`、
  `Conversion5.lean`、`Ready5.lean`、`Bridge5.lean`、`Request5.lean`、本報告を追加。
- 読み直しの実装と核は変更していない。旧 `Direct.lean`、`Result.lean` は今回の
  導出と経路の証明では使わなかった。

## 公理の検査

成功した個別ビルドから、該当する補題の `#print axioms` の出力を抜粋した。
いずれも標準の3公理のみ。全体ビルドの未解決の `compared` については、エラー回復で
Lean が `sorryAx` を表示するため、証明済みの一覧には含めない。未解決の証明を通すための
宣言や戦術は加えていない。

```text
'Surface.Reread.InCase.toIs' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.InCase.call' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.appJudgment' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.appliedAt' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Checked.argument' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.reachedChecked' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.goesOnChecked' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Reads.zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Argument4.readsStatementFalse' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Argument4.noLambdaValue' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Argument4.callsNeedDomain' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Checked5.noDerivation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Checked5.excludesCall' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Checked5.excludesLocal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.readPatterns' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.readApply' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.readArms' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.readLambda' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.readCheck' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.readType' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.goesOnReady' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.bindPatReady' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Says.bindWith' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Says.bindRun' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.readBuildIn' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.readsWith' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.RetryFrom.only' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.comparedReady' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.comparedAlong' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.comparedEmpty' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.sameBodyError' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.sameBodyInterprets' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.comparedBranch' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Flip5.exampleChecked' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Flip5.compared' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Flip5.notFaithful' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Flip5.flipValue' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Flip5.state' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Flip5.registered' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Flip5.returnsYes' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Flip5.returnsNo' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Flip5.callType' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Input5.state' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Input5.registered' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Input5.deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Input5.stops' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Input5.notEnough' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Input5.excluded' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Flip5.positive' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Flip5.rereadFlip' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Flip5.started' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Flip5.inputJ' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Flip5.readFirst' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Flip5.misuse' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Flip5.derivedFalse' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Conversion5.caseZ' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Conversion5.caseCall' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Conversion5.typeOfDomain' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Conversion5.expected' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Conversion5.notPreserved' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Conversion5.learned' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Conversion5.branchStart' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Conversion5.branchGood' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Conversion5.checkedZ' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Conversion5.rawFails' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Conversion5.registeredHere' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Conversion5.appliedHere' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Conversion5.noRawCall' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Argument4.excludesCall' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Argument4.excludesLocal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Flip5.afterFails' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Flip5.constantExcluded' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Flip5.initialReady' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Flip5.step' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Flip5.typedLambda' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Flip5.typedPattern' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Flip5.matchesYes' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Bridge5.accepted' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Bridge5.noBridge' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.emptyPaths' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Here.pattern' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.comparedAt' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Here.on' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Says.atWithTable' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Says.at' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.speakLambdaWithClear' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Request5.reachableClean' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Request5.start' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Request5.valid' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Request5.accepted' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Request5.rests' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Request5.request' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Request5.cleanFalse' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Request5.typeN' depends on axioms: [propext, Classical.choice, Quot.sound]
```
