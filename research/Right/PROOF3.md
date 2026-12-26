# 第3版の照合と待つ定数（6543a23）

## 定理文の差

- `Agreement.lean` の `equalQuietRun` と `equalQuiet` に `QuietFacts c` を加えた。
  元の二つの文への反例は `Waiting3.lean` の `quietCounterexample` と `quietMeaningFails`。
  `equalSame` と `Compared.lean` の `equalRun` は空の表からこの条件を導けるので、文は同じ。
- `Covered.opened` と `Covered.found` で、`shapes` と各枝の開始状態を実装通り
  `c.keep ws` にした。`everywhereCovers` の文は同じ。
- `Cases.lean` の `Covered.good` は、開くときの `Filled s ws` を `ws = []` に置き換えた。
  従来の結論の `e.waiting = []` を保つための十分条件で、待つ関数を使わない場合に限る。
  元の一般性では成り立たないことを `Kept3.emptyConclusionFails` で証明した。
  表を引き継ぐ場合の補題を `Covered.withTable` として分けた。旧 `inAll` に対する `runInAll` は削除した。
- `Program.right`、`Program.told`、`Rests` の文は変更していない。
  `Program.told` が `Rests.opened` と `Rests.never` を通じて要求する `Filled` はまだ残る。
  `Rests.done` も成功時の表が空であることを要求している。

## 結論

`Agreement`、`Cases`、表の補題、二つの反例ファイルは Lean で通る。全体のビルドは未完了。
手順2で問題になったのは、内側で型を確認した待つ関数を、外側で直ちに閉じた値として解釈できるかどうか。
実際の `sameBody` で、開始時の `Made` と `Good`、登録時の `Filled`、`everywhere` の成功が
そろっても、`Case.keep` 後の `Made` と `Good` が両立しない例を証明した。
この条件を上位の定理に追加することはせず、ここで意味論の接続を止めた。

## 選んだ形

宣言と無名関数を「定義元、環境、残りの仮引数、本体」の一組として扱う。
`Meaning.Val.fn` がちょうどこの形で、宣言の初期環境は空になる。`entered` で引数ごとに
`Env` を延ばし、大域名の再帰を `Program.knows` の評価コストに関する帰納法に入れる方針。
無名関数専用の帰納法を増やしても、束縛を抜けた後の環境は復元できない。
この統合は設計段階で、`Told` と `enter` の証明への組み込みは未完了。

表の不変条件は一つにした。登録した名前が、その時の環境で原文を閉じた関数をその型で表す。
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
  新規部分だけが大域名に追加されることを示す。`Made.keep` は新規名が `Plain` で型が
  `In L 0` なら `Made` を保つ。`Good.keep_iff` の条件は次節に記す。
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

`quietCounterexample` では `h($fn0) = Z` の下で、右辺に待つ名前のない組
`(Z,Z)` と `(Z,S)` の比較が燃料1でエラー、2で正常終了となる。燃料を取らない `look` と常に等しいとは言えない。
`quietMeaningFails` では登録した本体は常に `Z`、解釈は常に `S` を返す。
`h(g) = (Z,g(Z))` で、事実 `h($fn0) = (Z,S)` はこの解釈で成立する。
`Fits` は真で、`equal` は `h(constZ)` の第2成分と `S` を等しいと判定するが、
`Agree` は偽。登録した原文と解釈の対応を `Fits` が要求しないために起こる。

`Covered.good` の旧文は任意の `x : R Unit` を扱っていた。`emptyConclusionFails` の
`probe` は表が空なら一つの関数を持つ場合分けを要求し、非空なら成功する。
`Opens`、要求時の `Filled`、`Covered`、開始時の各前提を満たすが、
表が空のまま成功または `never` となる状態は存在しない。
以下の `sameBody` の反例とは目的を分けてある。

## 引き継ぎで足りない条件

`Cases.lean` で、解釈と生きている名前の集合を固定したときの必要十分条件を証明した。

```lean
theorem Good.keep_iff (g : Good L θ s v c) (ws : List Waiting) :
    Good L θ s v (c.keep ws) ↔
    ∀ f ∈ ws.take (ws.length - c.waiting.length), L f.name →
      El s.fams (θ.glob f.name) (θ.act f.type)
```

`Covered.withTable` では新しい名前の解釈を選ぶ余地を残した。
`InterpretsOpen` が一回の `.open_` ごとに要求する結論は次の通り。

```lean
∃ M η, T ws ∧ (∀ k, L' k → M k) ∧ Ext L' θ' η ∧
  Made M v (c.keep ws) ∧ Good M η s v (c.keep ws) ∧
  In M 0 t ∧ In M 0 a ∧ El s.fams (η.act t) (η.act a)
```

これがあれば、表に関する述語 `T` と開始時の名前の解釈を保ち、`Made` と `Good` が成り立ち、
比較が成功または `never` で終わる枝がある。`T` は表のみに関する述語で、
枝に応じた意味論の条件は `Made` と `Good` が担う。

### 実際の比較での反例

`research/Right/Kept3.lean` は空の型 `E` と、零引数の構成子 `Z`、`S` を持つ型 `N` を使う。
`n : N` は外側の未知の値 `$0`、`h : (N → E) → N` は引数を捨てて `Z` を返す。
原文に相当する構文木を次の形に作り、型 `E → N` の定数関数と比較した。

```text
fn(x) {
  let _ = h(fn(y) { match y { Z => x; S => x; } });
  match n { Z => Z; S => Z; }
}
```

1. `declared`、`made`、`good` は署名と初期状態の条件を証明する。
   `actual` の実行では `x : E` に `$1` を振り、内側の関数を `$fn0 : N → E` として登録する。
   `filled` はそのときの `x` から定数関数を作れることを示す。
2. `n` の場合分けは `outside` を越える。開く値は古い `$0` で正しいが、
   `ws` には `$1` を使う `$fn0` が残る。`covered` は `everywhere 256 compareBody` の成功から
   `Covered` を導く。再利用時の照合は名前の任意のリストについて成功することを示したので、
   この例は `Syn.free` の計算や取り漏らしに依存しない。
3. `noClosed` は閉じた `N → E` があればそれを `Z` に適用して空の型の構成子を
   得てしまうことを示す。`cannotKeepClosed` がこの結果を実際の表に適用する。
   `waitPlain` により `Plain (waitName i)` は真で、`Made.plain` がこの名前を生きているとする。
   すると `Good.typed` と `Good.right.names.closed.glob` が閉じた値を強制する。
   `noGood` は族の対応を保つどの拡張でも矛盾することを示す。

```lean
theorem noGood : ∃ t a ws, request = .error (.open_ t a ws) ∧
    ∀ M η, η.fam = θ.fam → Made M view (before.keep ws) → ¬ Good M η s view (before.keep ws)

theorem notInterpreted (T : List Reread.Waiting → Prop) (start : T []) :
    ¬ InterpretsOpen s compareBody view live θ T
```

従って、空の表から始めて、保持した全定数に直ちに値を与える証明はこのままでは成立しない。
この例の比較対象は正しい定数関数で、誤訳の受理を示す例ではない。

### 別の問題となる名前の衝突

`Kept3.nameClash` では、手書きの核の項 `.global (waitName 0)` が `In Plain 0` を満たす。
その解釈を型 `N → N` で常に `Z` を返す関数とした。原文の関数は `Z` に対して `S` を返す。
`enter` は新しく同じ `$fn0` を割り当てたため、異なる結果でも成功した。
これは `enter` の入力を手で構成した例。パーサーと通常の翻訳を通ったプログラムで起きるとは示していない。
また `Rests.done` を満たさないので、現行の `Program.right` 自体への反例でもない。

### 次に必要な変更（未適用）

- 核の項と宣言の名前が `$fn` の名前空間を使わないことが必要になる。
  例えば `Plain` に `∧ ∀ n, k ≠ waitName n` を追加する案がある。
  これは `Program.told` の `In Plain 0 whole` などを実質的に強めるため、今回適用していない。
- 内側の環境にしか値がない関数は、環境を復元できるまで解釈を要求しない方法が考えられる。
  その場合は再利用時に `$n` がどの引数を指すかと、開く値の中の待つ名前には解釈があることを示す必要がある。
  `Plain` から `$fn` を外すだけで、すべての待つ関数に閉じた値を与えられるようにはならない。
- 実装側で今回の持ち出しだけを防ぐ最小の候補は、`outside` の捕捉時に束縛の内側で増えた項目を戻すこと。
  `opens` は外で既知の大域定数だけを通す。次の差分は提案で、未適用・未検証。
  `below` や、成功してから後続の処理で場合分けを要求する経路は別途確認が必要。
  `h(w)` を開く通常の経路では表の引き継ぎが必要なので、`Case.keep` を全面的に外す案は採らない。

```diff
-    | .open_ v a ws => do if ← opens c v a then throw (.open_ v a ws) else pure none
+    | .open_ v a _ => do if ← opens c v a then throw (.open_ v a (← get).waiting) else pure none
```

## 検証と残った文

`LEAN_NUM_THREADS=1` を設定し、Lean と Lake の呼出しは順に行った。

- `lake build yuta Tests.SourceGaps Tests.SurfaceNames Tests.OneReread Tests.SourceSearch Tests.SourceMain Yuta.Surface.Equality research.Right.Kept3` 成功。
  `Agreement`、`Cases`、`Waiting`、`SyntaxEq`、`Waiting3` もこの依存関係で検証した。
- `lake env lean --run Tests/SourceGaps.lean` 成功。型引数と予約名の検査も期待通り。
  `Tests.SurfaceNames` は変更の前後でビルド時の検査に成功。
- `lake env lean --run Tests/OneReread.lean` の21組で見逃し0。
- `lake env lean --run Tests/SourceMain.lean 400` 経由で `Tests.SourceSearch` を実行。
  400本すべて受理、30,544呼出しと127等式で差0。字句の試験も400本受理、7,960呼出しで差0。
  同じ実行の既存例では1,680呼出し、609件の法則、18件のスキップがあった。
- `lake env lean --run Tests/SourceMain.lean holes 400` は400本受理、65,128呼出しで差0。
- `lake env lean --run research/Right/ThirdGap.lean` は全3組の `base` と `own` が OK。
  `swapped` は1番目の `(x: Z, x)` と2番目の `(Z, x)` で拒否（原文 `S(Z)`、核 `Z`）。
  3番目の `(x: Z, Z)` は OK。1番目も変更前から拒否されている。
- 上の5件の実行出力を、6543a23 の実装変更前後で `cmp` により照合し、すべて一致。
  これはこの試験範囲の結果で、任意の構文木についての受理不変性ではない。
- `lake build Yuta yuta Tests` は失敗。`Says.lean` の227行は `openUp` が型だけを検査するのに
  値にも `Still` を要求する。596行は `later` の旧引数、613行は削除された `inAll` に依存している。
  `Later.globs` の新しい大域名は `freshName` に限られており、新規 `waitName` の追加も扱えない。
  この先の `Compared.compared` で `R.opened` が与える `Filled` は `Covered.good` の
  空表条件を満たさない。`Calm`、`Keeps`、`Speaks`、`Typing` など上位の再検証と
  `Program.right` の間接前提の除去は未完了。

## 変更ファイル

- `Yuta/Surface/Reread.lean`、`Yuta/Surface/SyntaxEq.lean`、`Yuta/Surface/Waiting.lean`
- `Yuta/Surface/Agreement.lean`、`Yuta/Surface/Cases.lean`、`Yuta/Surface/Compared.lean`
- `research/Right/Waiting3.lean`、`research/Right/Kept3.lean`、`research/Right/PROOF3.md`

## `#print axioms` の出力

成功したビルドから、対象ファイルの出力を行番号等を除いて記す。
未ビルドの `Program.right` の公理は確認できていない。

```text
'Surface.SourceEq.syn_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.SourceEq.params_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.equalQuietRun' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.equalQuiet' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.equalSame' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Agree.inside' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.everywhereCovers' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Covered.found' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.WaitingProof.sameWaitingAgrees' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.WaitingProof.sameWaitingSpec' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.WaitingProof.onUsed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.WaitingProof.laterTable' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.WaitingProof.keepTable' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.WaitingProof.stuckOnAsked' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.WaitingProof.stuckOnAgrees' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.WaitingProof.stuckOnTable' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Good.keep_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Made.keep' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Covered.withTable' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Covered.good' depends on axioms: [propext, Classical.choice, Quot.sound]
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
'Right.Kept3.nameClash' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Kept3.filled' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Kept3.emptyConclusionFails' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Kept3.made' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Kept3.good' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Kept3.noGood' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Kept3.notInterpreted' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Kept3.covered' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Kept3.declared' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Kept3.actual' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Kept3.noClosed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Kept3.cannotKeepClosed' depends on axioms: [propext, Classical.choice, Quot.sound]
```
