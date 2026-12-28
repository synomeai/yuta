# 第3版の照合と束縛の範囲（bd77f6f からの変更）

## 定理文と前提の差

- `Plain` から `freshName`、`partName` に加え `waitName` も除いた。
  `Known`、`Ground.names`、`In Plain` が要求する名前の条件が強くなる。
  `Made` に `Reserved` を追加したので、これを仮定する補題と `Here` の仮定も強くなる。
  上位では `Ground.here`、`entered`、`Program.here`、`Program.told`、
  `Program.knows`、`Program.right`、`Program.compared` に間接的に影響する。
  `Ext Plain` の要求は逆に弱くなる。検査側は既存の `plainB` が先頭の $ を除く。
  `Ground.closed`、`Ground.right`、`enterReady`、`Program.ready`、`Program.halts`、
  `Program.total`、`Program.argument`、`Program.join` にも同じ影響がある。
  `Program.right` の文そのものには手を付けていない。
- `Made.keep` では追加する名前について通常の名前であることを要求せず、未知値・部分の名と異なることと
  保存後の `Reserved` を要求する。`Later` と `Grow` は新しく作った名前の範囲を記録する。
- `Says` は成功時・開く要求時に名前の解釈の拡張を与える。`Says.openUp` と `Is.openUp` は
  `Made` を使う。開く値は待つ名前を含んでよい。`Says` の `Filled` は外した。
  `Says.later` は再利用する名前が解釈の範囲にあることと、新規の閉じた値の存在を使う。
  `boundPi`、`boundSigma`、`Is.lam` の文は維持した。本体終了時の表と継続の表を分けた補題を追加した。
  `Rests` から `Program.told` に残る `Filled` の除去は未完了。
- `Agreement.lean` の `equalQuietRun` と `equalQuiet` に `QuietFacts c` を加えた。
  元の二つの文への反例は `Waiting3.lean` の `quietCounterexample` と `quietMeaningFails`。
  `equalSame` と `Compared.lean` の `equalRun` は空の表からこの条件を導けるので、文は同じ。
- `Covered.opened` と `Covered.found` で、`shapes` と各枝の開始状態を実装通り
  `c.keep ws` にした。`everywhereCovers` の文は同じ。
- `Cases.lean` の `Covered.good` は、開くときの `Filled s ws` を `ws = []` に置き換えた。
  従来の結論の `e.waiting = []` を保つための十分条件で、待つ関数を使わない場合に限る。
  元の一般性では成り立たないことを `Kept3.emptyConclusionFails` で証明した。
  表を引き継ぐ場合の補題を `Covered.withTable` として分けた。旧 `inAll` に対する `runInAll` は削除した。

## 結論

束縛の内側の登録を消す処理と、開く要求にその名前が残らないこと、予約名と登録の両立を確認した。
**現行の `everything` は異なる値を返す翻訳を受理する。** `equalAt` の比較用引数が場合分けを通じて
別の束縛に使われる。修正案ではこの受理が変わるので、依頼に従い本体には適用していない。
`Calm`、`Keeps` と条件付きの `Says.interpretsOpen` は通る。全体の証明は未完了。

## 選んだ形

宣言と無名関数を「定義元、環境、残りの仮引数、本体」の一組として扱う。
`Meaning.Val.fn` がちょうどこの形で、宣言の初期環境は空になる。`entered` で引数ごとに
`Env` を延ばし、大域名の再帰を `Program.knows` の評価コストに関する帰納法に入れる方針。
無名関数専用の帰納法を増やしても、束縛を抜けた後の環境は復元できない。
この統合は設計段階で、`Told` と `enter` の証明への組み込みは未完了。

表の意味に関する不変条件は一つにした。登録した名前が、その時の環境で原文を閉じた関数をその型で表す。
`Waiting.lean` では名前の解釈を `rep` に抽象化した。

```lean
def Table (rep : Represents) (ws : List Reread.Waiting) : Prop :=
  ∀ w ∈ ws, rep w.name w.view (w.params.map nameOf) w.body w.type
```

`Filled` だけでは同じ型の異なる関数を区別できない。`Direct.lean` のように構文別の別検査を
足す方法では、既存の `enter` の成功からその検査の成功を導く問題が残る。
`Result.lean` の大域名に関する帰納法を参考にし、`Never.lean` の署名の構成と
`Right.tables` の証明を流用した。`Direct.lean` の `route`、`Bind.lean` の `bindOK`、`Result.lean` の
`Justified` と `Routed` は今回の補題に使わない。旧ファイルは残した。

## 実装と証明

### 原文の照合と局所名

同位置でも異なる本体や仮引数を持つ `Syn` を作れる。位置の一意性を要求せず、
`sameWaiting` の位置・モジュール・型引数の確認の直後に次の一行を加えた。

```lean
unless SourceEq.params f.params ps && SourceEq.syn f.body body do return false
```

入れ子の相互帰納型にこの版の Lean で `deriving DecidableEq` を使えず、
自動生成の `BEq` は不透明になるため、`SyntaxEq.lean` に全域の構造比較を置いた。
`syn_eq` と `params_eq` はそれぞれ比較結果が真であることと Lean の等号との同値。
`Reread.term` の名前と名前への適用には共通の `Surface.local_` を使った。
`localRule` は以前の `if ts.isEmpty then vars.lookup x else none` との定義上の一致。

前版の反例は同じ位置に置いた二つの `N → N` で、一方は常に `Z`、他方は常に `S` を返す。
`Waiting3.Example` では `registered`、`differentBody`、`differentParams`、
`separateKeys` で登録と比較と別の名前の割当てを確認した。
`different`、`observed`、`kernelZ` で値の違いを、`rejected` と `separated` で
同位置でも別位置でも核の組が両方とも常に `Z` なら拒否することを証明した。
以前必要だった `Origin` 仮定はなくなった。

### 表と照合

- `sameWaitingSpec` は成功時の状態不変と、真のときの位置等の比較、仮引数・本体の等号、
  期待型と `refs` 上の局所名の値・型に共通の `settleIn` 結果があることを示す。
  両方で見えない名前も許す。`onUsed` は比較範囲を以下のように切り出す。

  ```lean
  (∀ k, used k → tested k) → OnNames v c xs ys tested → OnNames v c xs ys used
  ```

  `sameWaitingAgrees` は `Fits θ v c` と `∀ k, used k → k ∈ b.refs (ps.map nameOf)`
  の下で、期待型と使用する局所名の値・型について `Agree θ` を導く。
  `Syn.free` は依頼通り手を付けず、包含条件の証明は後回しにした。
- `laterTable` は新規名の解釈と、同一原文を一致する環境と型へ移す性質を仮定して、
  表の保存、旧表が末尾にあること、返した名前が今回の関数を表すことを示す。
  新規名の意味を `everywhere` から構築する証明は残る。
- `keepTable` は `ws = new ++ c.waiting` で両部分が同じ解釈を満たすときの保存と、
  新規部分だけが大域名に追加されることを示す。保存後の解釈には `Grow.restore` を使う。
- `stuckOnTable` と `stuckOnAgrees` は適用、除去、組の分解の下で表と関係を保存する。
  `stuckOnAsked` は実装の `asked.findM?` に適用した。事実が `Holds θ asked` を満たし、
  小さい燃料の `equal` が真偽どちらでも表を保ち、真なら `Agree θ` を与えるという帰納法の仮定の下で、
  置換後も表を保ち、置換が起これば前後の項は `Agree θ` となる。
  待つ関数を含む `equal` 全体の帰納法はまだ閉じていない。

### 成り立たなかった補題

`QuietFacts c` は次の条件。空の表では `quietFactsOfEmpty` で従う。

```lean
∀ f ∈ c.facts, UK3.mentions (c.waiting.map (·.name)).contains f.1 = false
```

`quietCounterexample` と `quietMeaningFails` は、それぞれ比較の実行結果と意味について旧条件では足りないことを示す。

## 束縛と表の復元

`leaveBinder` で本体側の処理を一度だけ囲む。成功時は入力状態、開く要求時は入力の表に戻す。
`below` では復元前に結果の `waits` を見る。復元後では内側の名前を見逃す。
`outside` は本体成功後の処理が開く要求を出す場合も含める。呼び出し元ごとに例外を捕まえると
継続からの要求を取りこぼす。`belowLeaves`、`outsideLeaves` と `Says.under` が共通の根拠。
`opensOuter` は落とす番号の名前が要求中にないこと、`opensOut` は値も型も外の名前だけで書けることを示す。
`Kept3` の `bothVisible` は内側で $fn1 と $fn0 が見える例。
`retainOuter`、`retainRequest`、`retainLaterRequest`、`retainBelow` では外の $fn0 だけが残る。
空型の変数を捕まえた例でも `actual` と `escaped` により外に出る表は空になる。

`Grow.restore` は拡張後の `Made` と `Good` を `Case.keep` に移す。
`Says.interpretsOpen` は各開始状態で `Says` があり、表の条件が `Later` で保たれる場合の補題。
これを任意の `sameBody` に適用できるという主張とは区別する。

## 比較のための引数

`research/Right/Kept3.lean` の `etaBody` は N の両方の枝で u を返す関数。
核は λx.λy.u y。開始状態の next は 1。`etaMade` と `etaGood` が成立し、
`etaAccepted` により `everywhere` は成功する。ところが `equalAt` の再比較が
未知の引数 $3 を作り、`etaFresh` により外へ $3 を開く要求が出る。
表だけを引き継いだ状態では `Made.fresh` が 3 < 1 を要求する。

```lean
theorem etaNotInterpreted (T : List Reread.Waiting → Prop) (start : T []) :
    ¬ InterpretsOpen s compareEta etaView live θ T
```

表にどの条件を足しても空表から始められる限り解決しない。外への要求を単に拒否するとこの例を失う。
## 値の違う翻訳を受理する例

`research/MeaningRereadEtaGap.lean` は二つのプログラムを独立にパースし、翻訳を差し替えて `everything` を実行する。

```text
Library M {
  data N { Z; S; }
  fn test(): N -> N -> N {
    fn(x) {
      match x {
        Z => fn(y) { match y { Z => Z; S => S; } };
        S => fn(y) { Z };
      }
    }
  }
  fn observe(): N { test()(Z)(S) }
}
```

比較先は `test` の本体を `fn(x) { fn(y) { Z } }` に置き換えて翻訳したもの。
`lake env lean --run research/MeaningRereadEtaGap.lean` の出力は次の通り。

```text
base OK, swapped OK, kernel Z, source (some S)
own OK, kernel S
```

一時ファイルで bd77f6f の `Reread` をそのまま使った結果も同じだった。
以下の一行だけを現行定義から変えた試作では、`base OK`、`swapped` は
`test was translated to something else`、`own OK, kernel S`。試作ファイルは削除した。

`Eta3.lean` では同じ形の構文木で、`observed` が原文の S、`kernelZ` が核の Z、
`accepted` が `enter` の成功、`privateArgument` が $2 を開く要求を証明する。
開始番号が 0 のとき、`lambda` は $0 を作る。最初の `equal` は $1 を作って比較に失敗する。
続く `equalAt` は $2 を x に使う。外でこれを開くと再実行では番号が巻き戻る。
$2 = Z の場合、先に実行される `equal` が内側の y に $2 を使って Z の枝だけを見る。
$2 = S の場合は再比較で x = S となり Z が返る。両方とも照合に成功してしまう。
これは `Program.right` の全前提を満たす反例ではない。従来の `Rests.done` は待つ関数を除外している。

### 未適用の最小の修正候補

```diff
-    equalAt fuel (subst [c] t) (.app l c) (.app r c)
+    equal.holds (equalAt fuel (subst [c] t) (.app l c) (.app r c))
```

`equal` が束縛の下の比較で使う `holds` に合わせる。引数を作ってからその場で全場合を調べるため、
外で同じ番号を割り振り直さない。`Eta3.scopedAt` は研究用の実装。
`scopedRejects` が上の誤った翻訳の拒否、`scopedAcceptsEta` が正しい η 展開の受理を証明する。
失敗を偽にまとめる点と、場合分けの深さの上限を内側で取り直す点でも従来と差があり得る。

## 型の帰納法の条件

`Kept3.reuseOld` で、既に登録した $fn0 を同じ関数が再利用する。`dormant` は
`Made.back` と `Good.back` だけで開始すると、$fn0 が解釈の定義域から外れていてもよく、
この場合 `Reads.lambda` の結論が成立しないことを示す。`Grow.added` は古い番号を新規登録として扱えない。
また `unfaithful` では、すべての待つ名前が生きていて `Made` と `Good` が成り立つが、
S を返す登録に同じ型で Z を返す解釈を与えられる。実際の `reached` は S を返し `Agree` が成立しない。
両例とも抽象的な開始状態の反例であり、正しい初期状態からの実行でこうなるとは主張しない。
必要な条件は、`∀ f ∈ c.waiting, L f.name` と、各生きた名前の値をその本体に対応させる上記の `Table`。
`Good.register` は与えた値を新しい名前に割り当てる。値そのものを全場合の検査から構成する証明が残る。

さらに `staleCall` では開始時の next が 1 なのに、表の保存環境だけが $3 を参照する。
外の `Made`、`Good`、呼び出す項の型は成立し、`goesOn` は $3 を返す。
`callsNeedScope : ¬ CallsTyped s 64` は、表の保存環境を制限しない全称命題への反例。
`Made` が今見ている環境だけを調べることが原因で、これも任意に作った開始状態の例。
捕捉した名前が登録時に解釈でき、その解釈が使う側で保たれることを、表の意味と一緒に示す必要がある。

## 通った範囲と残った文

- `Says.everywhere` は本体の検査が成功すれば元の状態で継続し、継続で `Covered` を使えることを示す。
  `shapesSatisfy` は場合分けの各枝の状態保存と、そこから新しい要求が出ないことの両方に使った。
  `Covered.says` は各開始状態での `Says` と `Later` による表の条件の保存から、
  与えた解釈を延長して成功する枝を取り出す。`never` の枝を `Filled` なしで除外する。
- `keep` は `called`、`goesOn`、`reached` を含む読みの成功が `Later` を満たすことを示す。
  `Calm.rests` は `noFn` が真の本体では開く要求や成功に待つ名前がないことから従う。
  `Rests` の定義は `Compared` から `Cases` へ、`anyLooks` と `distinctIn` は
  `Typing` から `Looks` へ移し、比較の証明を経由せず検査できるようにした。
- `Is.reached` は残りの燃料より小さい呼び出しで `CallsTyped` があれば型を保つ。
  `readBindPatWithCalls`、`readArmsWithCalls` はこの条件下で、呼び出した先で増えた名前の解釈を
  パターンと枝の残りに引き継ぐ。元の無条件の定理は未証明。

`lake build Yuta yuta Tests` は `Yuta/Surface/Typing.lean` の次の三か所で失敗した。

| 行 | 定理 | 残ったゴール |
| --- | --- | --- |
| 424 | `readBindPat` | `∀ i, i < n → CallsTyped s i` |
| 555 | `readLambda` | 下記の二つ |
| 635 | `readArms` | `∀ i, i < n → CallsTyped s i` |

```lean
∀ f ∈ (c.more a).waiting, L f.name
∀ θ, Good L θ s v (c.more a) → P θ ∧ Good L θ s v c →
  ∃ u, Shut u ∧ El s.fams u (θ.act g)
```

一つ目と `CallsTyped` を現状の開始条件だけから得ることには上記の反例がある。
二つ目については各引数で読めることから、一つの閉じた関数を作る証明がない。
`Compared` の `compared`、`Speaks` の `speakLambda`、`entered` から `Program.right` までが残る。
`Rests.opened` の `Filled` は `Covered.good` の空表条件を与えず、`Rests.done` は成功した関数の表を空に制限する。
成功後の表の解釈と、比較中に作る名前の範囲の双方が必要になる。
`Parts`、`Certify`、`Speaks` の編集は上流の失敗でビルド未確認。`Syn.free` の全域化は行っていない。

## 実行した試験

`LEAN_NUM_THREADS=1` で一つずつ実行した。
`lake build Yuta.Surface.Keeps Yuta.Surface.Calm research.Right.Eta3 Tests.SourceGaps Tests.SurfaceNames Tests.OneReread Tests.SourceSearch Tests.SourceMain`
は成功した（295 jobs）。これには `Agreement`、`Cases`、`Says`、`Facts`、`Looks`、
`Waiting3`、`Kept3` と `Tests.SurfaceNames` の証明も含まれる。

次の五つは `lake env lean --run` で実行し、変更前に保存した出力とバイト単位で一致した。
この範囲で受理が狭まったプログラムはなかった。

| 引数 | 結果 |
| --- | --- |
| `Tests/SourceGaps.lean` | 終了値 0。既存の `not seen` を含み、出力に差なし |
| `Tests/OneReread.lean` | 21 組、どれも 0 missed |
| `Tests/SourceMain.lean 400` | SourceSearch は 400 本受理、30,544 呼び出しと 127 等式で差 0。lex も 400 本受理、7,960 呼び出しで差 0 |
| `Tests/SourceMain.lean holes 400` | 400 本受理、65,128 呼び出しで差 0 |
| `research/MeaningRereadThirdGap.lean` | base と own はすべて OK。swapped は 1 本目 `(x: Z, x)` と 2 本目 `(Z, x)` を拒否し、3 本目 `(x: Z, Z)` は OK。1 本目も拒否するのは変更前と同じ |

## 変更ファイル

- `Yuta/Surface/` の `Reread.lean`、`Cases.lean`、`Says.lean`、`Facts.lean`、`Looks.lean`、
  `Keeps.lean`、`Calm.lean`、`Typing.lean`、`Compared.lean`、`Speaks.lean`、`Parts.lean`、`Certify.lean`
- `research/` の `Kept3.lean`、`Eta3.lean`（新規）、`MeaningRereadEtaGap.lean`（新規）、`MeaningRereadBinders.md`

## `#print axioms` の出力

成功した対象の主要な補題、および `Typing` で個別に成立した二つの条件付き補題の出力。
失敗した `reads` には Lean のエラー回復による `sorryAx` が表示されるため、証明済みに数えていない。

```text
'Surface.SourceEq.syn_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.SourceEq.params_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.equalQuietRun' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.equalQuiet' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.equalSame' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Agree.inside' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.everywhereCovers' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Covered.found' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Good.keep_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Made.keep' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Covered.withTable' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Covered.good' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.WaitingProof.sameWaitingAgrees' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.WaitingProof.sameWaitingSpec' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.WaitingProof.onUsed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.WaitingProof.laterTable' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.WaitingProof.keepTable' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.WaitingProof.stuckOnAsked' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.WaitingProof.stuckOnAgrees' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.WaitingProof.stuckOnTable' depends on axioms: [propext, Classical.choice, Quot.sound]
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
'Right.Waiting3.localRule' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Waiting3.Example.registered' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Waiting3.Example.differentBody' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Waiting3.Example.differentParams' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Waiting3.Example.different' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Waiting3.Example.separateKeys' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Waiting3.Example.observed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Waiting3.Example.kernelZ' depends on axioms: [propext, Classical.choice]
'Right.Waiting3.Example.rejected' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Waiting3.Example.separated' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Waiting3.Example.quietCounterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Waiting3.Example.quietMeaningFails' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Kept3.staleCall' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Kept3.callsNeedScope' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Kept3.reuseOld' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Kept3.dormant' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Kept3.unfaithful' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Kept3.etaAccepted' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Kept3.etaNotInterpreted' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Kept3.etaFresh' depends on axioms: [propext, Classical.choice, Quot.sound]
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
'Surface.Reread.sameWaitingLooks' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Says.later' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Says.everywhere' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Covered.says' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Eta3.scopedAcceptsEta' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Eta3.observed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Eta3.kernelZ' depends on axioms: [propext, Classical.choice]
'Right.Eta3.privateArgument' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Eta3.accepted' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Eta3.scopedRejects' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Calm.rests' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.keep' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.readBindPatWithCalls' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.readArmsWithCalls' depends on axioms: [propext, Classical.choice, Quot.sound]
```
