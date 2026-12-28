# 完全な読み直しから導出を取り出す

## 選択と到達点

**案Aを選んだ。** 完全な実行から、登録番号を捕捉環境と本体に展開した導出を取り出す。
関数の意味を本体で決め、再試行で残った未使用の名前には意味を要求しない。この方針で、
以前は `Ready` が作れなかった例と、空でない表を引き継ぐ分岐の例が通った。

- **模型**では、受理から導出を取り出す `accept_derivation` と、任意の入力で通常の評価が
  翻訳先と一致する `accept_right` まで証明した。単純型で最終結果は真偽値に限る。
- **本体**では、局所式の宣言について `Program.localRight`、比較を妨げない登録について
  `Unused.comparison`、最初の登録と適用について `firstApplicationRight` が通った。
  一般の `shapes` について表を使わず分岐を選ぶ `Paths.select` と、限定した本体の導出から
  評価の対応を得る `BodyTree.sound` も通った。実際の `Reread` の再試行を2例で検証した。
- **未完**なのは任意の本体での `BodyRule s M all (Rests s)` である。再利用された閉包の
  捕捉環境の対応、待つ関数が残った式の比較、全構文の型と意味、矛盾した枝の除去が残る。
  `lake build Yuta yuta Tests` は `Compared.lean` の2目標で停止した。一般の
  `Program.right` は未検証である。

既存の定理の文、`Program` のフィールド、核、照合器、受理条件は変更していない。
`Program.localRight` は選んだ宣言の構文を制限した別定理である。`Program.rightFromBodies`
も本体の正しさを引数とする別定理である。これらの条件を `Program.right` に足していない。
`Program.told` には従来どおり `Rests` が残る。

## 反例からの比較

「必要」は、その案だけからは除けず別の証明が要るという意味である。

| 反例 | A 導出を抽出 | B 実行時に閉包を使う | C Ready を継続 |
|---|---|---|---|
| Argument4.callsNeedDomain | 適用の部分導出に定義域が要る | 閉包でも不正な引数は渡せる。型導出が必要 | Domains が拒む。呼出しごとに保存が必要 |
| Argument4.noLambdaValue | let と捕捉の由来をたどる。自由な不正入力を導入しない | 環境に不正な適用を置ける。環境の型が必要 | locals で拒む。束縛を越える保存が必要 |
| Input5.notEnough | 閉じた入力または実際に供給された引数の導出が必要 | moduleInput が解釈できることは別問題 | globals を全ての拡張で満たす必要 |
| Flip5.notFaithful | β 規則が本体を決める | 閉包自身が本体を持つ | RealizesTable の証明が必要 |
| derivedFalse | 同じ閉包の適用を型と値の両方で使う。依存変換の証明は必要 | 閉包の適用と依存変換の整合が必要 | 型だけの Subject では破れる。経路上の一致が必要 |
| Conversion5.notPreserved | 枝の等式による型変換が必要。生の Judges だけでは不足 | 同じ変換が必要 | InCase を各部分項まで保存する必要 |
| Flip5.afterFails | 登録の解釈を選び直す箇所がない | 閉包を保持する限り起きない | After では破れる。Advance が必要 |
| Bridge5.noBridge | 実際に供給された環境から始める。旧 compared の任意の局所値は別途扱う | 名前が核の環境にある保証は増えない | Made と Good から Ready は導けない |
| Request5.cleanFalse | 開始状態の成功から得た枝だけを使う。要求時の表の空性は不要 | 表の空性は不要。枝の由来は必要 | Rests.done では不足。RetryFrom と到達先での保存が必要 |

B は名前から閉包への置換が核の式、等式、共有に及ぶ。受理の同値性も性能の維持も自明ではない。
C は証明済みの局所補題が多いが、次の読みへ渡す意味の選び方を全経路で制約する必要がある。
もう一つの案として実行器が導出を同時に返す方法もある。実行器と証明の変更が結び付くので、
まず実行器の結果から命題として導出を復元する。

## 独立模型 MeaningRereadModel.lean

`import Std` だけで検査できる。入力は任意個の真偽値、翻訳先は真偽値の決定木で、
比較する最終結果は真偽値。途中では高階関数、組、射影、変数、let、二つの構築子を
識別する match が使える。変数は de Bruijn 添字、型は単純型である。依存する型の変換、
大域宣言、再帰、関数そのものを比較する η、自由名の削減はこの定理の範囲外。

1. `infer` が両枝と未使用の関数の本体も調べる。`Reading.typed` は部分導出の型保存、
   `argument_typed` は β の引数が定義域に属することを示す。
2. `run` は本体と捕捉環境を登録し、同一の項目を再利用する。適用では番号で本体を引く。
   `extract` は実行の燃料について帰納し、得た値の展開と `Reading` を返す。
   `Env` が関係付けるのは参照する値だけである。閉じた項の開始時には任意の表で
   `Env.nil` が使える。未使用の登録名に意味を与える必要はない。
3. `trial` は原文と翻訳先のどちらからでも未知の入力について問い合わせる。
   `solve` はその時点の表を引き継ぎ、二つの等式の下で再試行する。
   `accept_derivation` が得る `Derivation` は静的な型検査と `Verified` からなる。
   `Reading`、`Branch`、`Verified` に表、番号、要求、燃料は現れない。
4. `Reading.sound` は具体的な入力を入れた通常の評価が、十分な燃料で必ず展開した値を返すことを示す。
   `Verified.sound` は各分岐で実際の入力が満たす枝を選ぶ。まとめた文は次の通り。

```lean
theorem accept_right {m : Nat} (ok : accept n m e k = true) (δ : Inputs) :
    Agrees δ e k
-- Agrees δ e k = ∃ N, ∀ n ≥ N, eval δ n [] e = some (.bit (k.eval δ))
```

`sample` は let を出た閉包を組で渡し、高階関数の中で適用する。最初の要求で表が空でないこと、
予算 2 では失敗し 3 では通ること、定数 true への誤訳、未使用の型の付かない本体の拒否、
同じ閉包の番号の共有を `by decide` で確認した。追加の呼出し経路や表の空性を
`accept_right` の前提にしていない。

## 本体での二段の証明

`Yuta/Surface/Meets.lean` の `comparisonOf` は空の表で成功した `equalAt` から、
`look` による一致か、引数を束縛した部分導出を得る。`Comparison.sound` は導出を帰納して
`Meets` を示す。`equalAtSame` はこの二つの合成にした。従来の文を維持した。

`Yuta/Surface/Derivation.lean` の `Local` は局所変数、その多引数適用、型注釈なしの
変数パターンの let からなる構文上の範囲。大域宣言の参照は含めていない。
`localExtract` と `checkExtract` は実行に失敗した場合にも、要求や矛盾で止まらないことを示す。
`Reading` と `Spine` は型と値を持ち、引数に定義域での導出が要る。
`Converts` が枝で得た等式を使う。`Reading.member` は閉性と `El`、
`Reading.sound` は原文評価に対応する `At` を導出の帰納法で示す。
`Derivation.compared` と `Derivation.right` はこの範囲の `everywhere` についての定理である。
`At.meets` は同じ文と証明を `Programs.lean` から移した。

`enterExtract` は引数の数によらず、宣言の実行から `Under` を取り出す。
`Under` は呼出し側の型の展開と宣言側の本体の展開を区別し、最後に `Reading` と
`Comparison` を持つ。表・要求・解釈は導出の引数にない。`Under.sound` は引数を一つずつ
閉じた値に置き換えて `At` を得る。`Derivation.entered` は両者の合成で、
従来の `entered` にあった `Rests` や `Knows` を使わない範囲の定理である。

### 比較で使わない登録

`Unused.apart` は右辺と等式の名前が登録名と交わらず、比較用の新しい名前も登録名と
異なる場合を扱う。`Unused.more` が η の引数を加えた後もこれを保つ。
`Unused.comparison` が表を消す。`carried` は元の `c.waiting = []` と
`Made L v c` の下で `c.keep ws` から局所式の読みと比較の導出を得る。
`ws` に必要なのは各項目の名前がある `waitName i` であることだけで、項目数は任意。
`carriedRight` はこれを原文の評価と結ぶ。`Calls6.bridge` は `Bridge5.noBridge` の環境で
`∀ P, ¬ Ready s P live etaView before` と、実際の読みの導出と `Meets` の両方を示す。
ここでは `Flip5.table.waiting` も引き継がせた。

### 登録と β

`Beta.lean` の `Closure` は位置、残りの引数、本体、捕捉した変数、型を持つ。
`Beta.step` は引数を一つ束縛し、戻り型に代入する。`Beta.source` は任意の本体で
部分適用と最後の適用の両方について、同じ燃料で次の等式を示す。ここで `z` は先頭の引数。

```lean
applyAt all (n+1) (f.value home ρ) [w] =
  evalAt all (n+1) home ((nameOf z,w)::ρ) g.source
```

`calledExtract` は成功から β と残りの `lambda` の実行を得る。`goesOnExtract` は
`some` を返す実行から適用、組の分解、データの除去を通って当該の呼び出しを取り出す。
`reachedExtract` が返す `Chain` はまだ検索と `lambda` の実行を含む中間結果である。

`Registration.lean` の `Slots` は追加順に番号を振った表を表す。`Slots.resolve` と
`keptLookup` はその番号で当該の項目を引けることを示す。`laterExtract` は新規登録か
`sameWaiting` の比較済みの項目かを分け、どちらでも引数列と本体の一致を得る。
`lambdaExtract` は引数がある無名関数の結果が大域名のとき、登録前の全枝の
`Covered` と、実際の表を検索した結果を得る。再利用時の `ComparedAt` は
比較した名前の一致までである。任意の本体について、これを閉包の同値に移す証明は残る。

`BodySyntax` は局所式に加え、等式名がなく最初がワイルドカードで、対象と先頭の右辺が
局所式である場合を含む。この範囲で `bodyCheck`、`Body.sound`、`lastArgument`、
`Applied.sound` が通った。`Applied.argument` は実際の引数の読みから定義域での
`El` と `At` を得る。`firstApplicationRight` は空の表で1引数の無名関数を登録し、
その名前への直接の適用が `goesOn` で進む場合の定理である。捕捉した変数と原文環境との
対応、関数型への変換、引数の読み、原文の評価を使う。登録名の解釈は引数にない。

`Calls6.result` はワイルドカードの後にも構築子パターンを置き、対象を開かせる
構文木でこの経路を検査する。パーサを通した例ではない。別に `Flip5` の両方向の
実行から `flipChain` と `flipChain'` を得た。後者2本の結論は `Chain` までである。

### 再試行から表を外す

二つの構築子を列挙する特殊な証明から、`Paths.lean` の一般形に移した。
`atSplit` は型族、次の場の番号、等式だけを取り出す。`shapesAtSplit` と
`planOfShapes` は、これらが一致する状態で分岐の一覧と子の等式を再現できることを示す。
`part`、`partsOf`、`agree`、`learn` の成功と失敗を両方向に移した。
組、任意個の構築子と場、添字の不一致による `.impossible` を扱う。

`pathsOfRun` は任意の `everywhere n x v c = .ok r` から実行の分岐を射影する。
この段階の各節点には `Visit` と実行の証拠が残る。`pathsOfCovered` と `Paths.opened` は
それらを原文に関する判断に置き換える入口である。`Plan` は同じ射影を持つ任意の
代表で分岐を再現することを要求し、証明に既存の `shapes` を使う。分岐規則そのものを
独立な構文規則としてすべて書き直したわけではない。

`Paths.select` は各分岐対象に型とスコープを与えられるとき、`shapesCover` を使って
適切な枝を得る。選んだ枝では元の表と `next` が保たれる。実際の再試行時の表が
空だという結論は使わない。`Paths.meets` では対象に `Reading` と `In Plain 0 A` を要求し、
葉の結果がスコープ内にあるとき `Meets` を得る。依存する型一般にはこの制限を広げる必要がある。
`BodyTree.checked` は `BodySyntax` の成功した読みと `Unused` から葉を作る。
`BodyTree.ofLocal` は局所式の完全な比較から木を作り、`BodyTree.sound` は木と
原文評価から `At` を得る。一般の実行を射影しただけで各葉にこの証拠ができるとは言えない。

`Retry6.lean` では次の二つを証明した。

1. `let _ = h(fn ...); match tag { Z => S; S => Z }` の読みは登録を一つ含む要求を出し、
   両枝で同じ登録を再利用する。`testTrue` と `everyTest` は同じ環境を照合するこの例で、
   比較した名前のリストが何であっても検査が成功することを示す。`Syn.free` は展開していない。
   `extract`、`meets`、`retryRight` はこの固定した原文について、スコープ内で比較に成功した
   任意の翻訳項と、対応する任意の入力について、燃料32の原文評価の成功と任意の `K` の
   `At` を示す。`run` と `exampleRight` では翻訳項を `flip tag` にした。
2. `inspectRun` は表を持ち越した状態でワイルドカードが先頭の match を比較する。
   `inspectTree` が二つの実行から元の状態についての `BodyTree` を作り、
   `inspectRight` がその意味を与える。ここでは対応する変数環境と原文評価の成功を仮定する。

### 宣言とプログラム

`Declarations.lean` に `Ends`、`Views₀`、`Program` を移し、宣言を選ぶ
`Program.byEntry` とコストによる帰納法 `Program.knowsFrom` を分けた。
`Program.localRight` の構文の条件は以下である。ほかの宣言の構文は制限しない。

```lean
∀ {home d b}, Meaning.body all m x = some (home,d) → d.body = some b →
  Derivation.Local (d.params.map nameOf).reverse b
```

`localRule` は局所式の場合の本体の正しさである。`entriesOfBodies` で本体から
任意個の引数を持つ宣言へ進み、`Program.rightFromBodies` までつないだ。
いずれも通常のビルドで検証した。一般の場合の次の目標は以下である。

```lean
theorem programBodies (D : Declared s) (full : s.holes = []) :
    BodyRule s M all (Rests s)
```

`BodyRule` の定義に `Rests s` を入れて展開すると次の命題になる。

```lean
∀ {v c L θ p name e a t y home K N ρ w}, Here s M L θ v c → c.waiting = [] →
  IsTy s (One θ) L a → In L 0 t →
  everywhere 256 (sameBody p name e a t) v c = .ok y → Rests s v e a →
  Sees s M all home (K+cost N) θ v ρ → evalAt all N home ρ e = some w →
  At s M all K w (θ.act t) (θ.act a)
```

この文に必要なのは開始時の環境と最終的な対応である。中間の表が空になることや
登録名への解釈を結論に含めない。`Rests` は既存の `Program.told` から受け取る。
`Rests.done` は空の表から始まった成功についてしか制約せず、失敗して再試行する
経路の表を制約しない。

`Programs.lean` には従来の `compared` と `speaks` からこの文を導く証明を移した。
その二つの文を明示的な引数にした一時ファイルでは型検査できた。これは二つの文を
証明したことにはならない。元の依存先が失敗するので `Programs.lean` 自体はビルドできていない。
`Program.compared` は直接 `compared` の結果を求めており、新しい `BodyRule` のみからは出ない。

### 残る作業と反例の意味

- `Paths` の分岐と `BodyTree` の意味の間で、全構文の成功から型付きの本体と比較の導出を
  得る必要がある。現在の `Body` のままでは構築子の腕や大域呼び出しを表せない。
  `ReadSubject` も局所式と `Plain` の型に限る。`.never` の葉では型付きの矛盾の証拠が要る。
- 適用で見つかった登録を展開するときに、保存した捕捉環境と今回の環境の対応を
  `ComparedAt` から得る必要がある。一般の場合の `refs` の十分性は未証明。
  `Syn.free` は指定どおり変更していない。閉包が依存型に現れる場合の変換と、
  `stuckOn` を含む比較の導出も未完である。
- `Request5.cleanFalse` は別の開始点での要求を含む全称命題の反例である。
  実際に到達する節点に限定した `compared` や `Program.right` の反例ではない。
  `Retry6` は空でない表でも実際の分岐を処理できる例で、一般の `Rests` の証明ではない。
- `Speaks`、`Spoken` と `Program.right` の一般の接続は未検証である。
  新しい `BodyRule` を直接証明できれば、`Program.right` のために各中間状態の
  `ValueIs` を一律に作る必要はなくなる。

## 以前の証明との関係

| 補題 | 今回の使い方 |
|---|---|
| `appliedAt` | 核での導出がある入力の分析には有用。新しい適用では `Spine.cons` と `Reading.member` から引数の導出を取る。 |
| `InCase` | 枝の等式で型変換する考えを `Converts` に移した。変換後に生の `Judges` を要求しない。 |
| `RetryFrom.only` | 要求に空の表を指定するため不採用。`Visit.child` は実際の `ws` を引き継ぐ。 |
| `Says.bindRun` | 中間の解釈を連結する部分は不採用。実行を分解する `runBind` と `runError` は使用。 |
| 比較 | `equalQuietRun`、`holdsQuiet`、`lookSame`、`settleSame`、`everywhereCovers`、`shapesCover`、`shapesSteady`、`keep` を再利用。 |
| `Direct.lean`、`Result.lean` | 新しい導出には直接取り込んでいない。`Ready`、`After`、`Advance`、`RealizesTable` を新しい本体定理の条件にはしていない。 |

旧証明と反例は比較のため残した。案Cの未完の証明を使う従来の依存関係はまだ残っている。

## 名前の変換を含める見込み

`Program.right` が評価するのは `all` として渡されたモジュール列である。
`Certify.lean` の `Certified.program` と `answer?` は `srcs` をその位置に渡す。
この複製の Lean ソースから `oneName` という識別子を確認できなかったため、
元の原文からその列を作る経路の同定も含め、検証済みとはしていない。

案Aでは、前後で同じ位置の束縛を引く関係を変数の規則に加え、閉包の環境にも
位置ごとの対応を持たせて、導出を名前の変換に沿って移せる見込みがある。
`AfterNames.lean` の `Surface.Names.by_position`、`rename_local`、`Tracks.same`
が局所参照の手掛かりになる。型引数付きの宣言参照、組のラベル、モジュールをまたぐ
宣言の対応は別に示す必要がある。

## 検査結果

- `lake build Yuta.Surface.Declarations research.MeaningRereadModel research.Right.Calls6 research.Right.Retry6`
  は成功した。325 jobs。Lean の実行は直列にし、`LEAN_NUM_THREADS=1` とした。
- `lake env lean --run Tests/OneReread.lean` は21組で、検出1727件、影響なし42件、見逃し0件。
- `lake env lean --run research/MeaningRereadThirdGap.lean` は全ての base と own が OK。
  swapped は1、2行目で拒否した。原文は `S(Z)`、核は `Z`。3行目は両方 `Z` で OK。
- `lake env lean --run research/MeaningRereadEtaGap.lean` は base と own が OK。
  swapped は原文 `S`、核 `Z` で拒否した。
- `lake build Yuta yuta Tests` は失敗。残った目標は次の二つ。

```text
Yuta/Surface/Compared.lean:28:2
⊢ ws = []
Yuta/Surface/Compared.lean:31:2
⊢ ValueIs s (fun x => x = η) M v e a (check deep body a)
```

失敗したモジュールのエラー回復後の `#print axioms compared` には `sorryAx` が出る。
これを検証済みの宣言に数えていない。提出した変更に証明の穴や追加公理はない。

## 変更ファイル

- 模型と例は `research/MeaningRereadModel.lean`、`research/Right/Calls6.lean`、
  `research/Right/Retry6.lean`。報告は `research/MeaningRereadExtract.md`。
- 本体は `Yuta/Surface/Meets.lean`、`Yuta/Surface/Derivation.lean`、
  `Yuta/Surface/Beta.lean`、`Yuta/Surface/Registration.lean`、
  `Yuta/Surface/Paths.lean`、`Yuta/Surface/Declarations.lean`、
  `Tests/SourceProof/Programs.lean`。

## 成功した部分ビルドでの #print axioms

上記の変更ファイルについて出力された73件。Lake のファイル位置の接頭辞だけを除いた。

```text
'Surface.Reread.Unused.comparison' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.comparisonOf' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Comparison.sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.holdsRun' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.holdsCovered' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.equalAtError' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.equalAtSame' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Derivation.localExtract' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Derivation.checkExtract' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Derivation.Reading.member' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Derivation.Reading.sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Derivation.carried' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Derivation.carriedRight' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Derivation.compared' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Derivation.right' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Derivation.enterExtract' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Derivation.Under.sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Derivation.entered' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.localRule' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.entriesOfBodies' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Program.rightFromBodies' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Program.knowsFrom' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Program.byEntry' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Program.localRight' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Model6.extract' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Model6.accept_derivation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Model6.Reading.typed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Model6.argument_typed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Model6.Reading.sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Model6.Verified.sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Model6.accept_right' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Model6.sample_right' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Derivation.Beta.source' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Derivation.calledExtract' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Derivation.goesOnExtract' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Derivation.reachedExtract' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Derivation.bodyCheck' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Derivation.Body.sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Derivation.lastArgument' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Derivation.Applied.sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Derivation.Applied.argument' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Derivation.Slots.resolve' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Derivation.laterExtract' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Derivation.lambdaExtract' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Derivation.keptLookup' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Derivation.firstApplication' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Derivation.firstApplicationRight' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Calls6.bridge' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Calls6.registration' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Calls6.call' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Calls6.expanded' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Calls6.result' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Calls6.flipChain' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Calls6.flipChain'' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Derivation.leafOfCheck' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Derivation.shapesAtSplit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Derivation.planOfShapes' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Derivation.pathsOfRun' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Derivation.Paths.select' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Derivation.Paths.meets' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Derivation.BodyTree.sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Derivation.Paths.opened' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Derivation.BodyTree.checked' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Derivation.BodyTree.ofLocal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Retry6.inspectRun' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Retry6.inspectTree' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Retry6.inspectRight' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Retry6.request' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Retry6.run' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Retry6.extract' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Retry6.meets' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Retry6.retryRight' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Retry6.exampleRight' depends on axioms: [propext, Classical.choice, Quot.sound]
```



