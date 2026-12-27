# yuta で書いた構文解析

[Examples/Parser](../../Examples/Parser) にある。仕様は「文字列の意味を返すのは、文法に木があるとき、そのときに限る」だけを約束し、作り方の違う実装が2つ、同じ仕様を満たす。Spec の書き方の手本でもある。

## 仕様

文法は、名前 `x` ごとの読み方の列 `ways(x)` で与える([Grammar](../../Examples/Parser/Grammar.yuta))。`follows(t, ss)` は木 `t` が記号の列 `ss` に従うこと、`show(t)` は `t` の字句の列、`mean(t, ss)` は `t` の意味([Action](../../Examples/Parser/Action.yuta))。構文解析器の[仕様](../../Examples/Parser/Spec.yuta)は次の2つの法則になる。

```text
right:  parse(ts) == Good(v)  ->  (t: Tree, show(t) == ts, follows(t, whole) == Yes, mean(t, whole) == Part(v, Empty))
finds:  follows(t, whole) == Yes  ->  mean(t, whole) == Part(v, Empty)  ->  parse(show(t)) == Good(v)
```

この2つから、同じ字句の列に意味は高々1つしかなく、受理される字句の列は文法の言語とちょうど一致する。

仕様に出てこないもの: 停止のための歩数、先読みの字句の数、再帰か機械か、木を作るかどうか。止まった場所 `Bad(rest)` は返すが、どこで止まるかは約束しない。以前の版は、歩数 `n`、歩数切れの `Out`、2字句の先読み `choose(x, a, b)` が仕様に出ていた。

## 分け方

| ファイル | 役割 |
|---|---|
| [Grammar](../../Examples/Parser/Grammar.yuta)、[Action](../../Examples/Parser/Action.yuta)、[Spec](../../Examples/Parser/Spec.yuta) | 文法とは何か、読んだものから何を作るか、構文解析器の約束 |
| [Descent](../../Examples/Parser/Descent.yuta)、[DescentProof](../../Examples/Parser/DescentProof.yuta) | 1つ目の実装。再帰で下りる |
| [Machine](../../Examples/Parser/Machine.yuta)、[MachineProof](../../Examples/Parser/MachineProof.yuta) | 2つ目の実装。スタックを持つ1つのループ |
| [Sets](../../Examples/Parser/Sets.yuta)、[Lookahead](../../Examples/Parser/Lookahead.yuta) | 次の1字句で読み方が決まる文法(LL(1))の条件と、そこから出る補題。2つの実装だけが使う |
| [Brackets](../../Examples/Parser/Brackets.yuta) | 括弧の対応だけの小さい文法 |
| [Yuta](../../Examples/Parser/Yuta.yuta)、[YutaSets](../../Examples/Parser/YutaSets.yuta) | yuta の文法と、それが LL(1) であることの証明 |
| [Syntax](../../Examples/Parser/Syntax.yuta)、[YutaAction](../../Examples/Parser/YutaAction.yuta) | yuta の構文の木と、その組み立て |

`Descent` と `Machine` の証明は、`Grammar`、`Action`、`Sets` の中身を使わない。どの LL(1) 文法、どの意味でも成り立つ。

LL(1) の条件は有限個の検査なので、`Sets.table` は `refl` で済む。yuta の文法では、名前38、字句の種類42のすべての組を試す。表は `python3 Examples/Parser/sets.py` が文法から作る。表が誤っていれば `table` が通らないので、作る側は信用しなくてよい。

停止は実装の側で示す。`budget(ts)` は字句の数に比例する歩数で、`Lookahead.enough` が、文法に木があればこの歩数で足りることを証明する。必要な条件は、字句を読まずに名前を読み続ける回数に上限があること(`weight`、`spare`)で、これも `table` に入っている。

## Lean 版との比較

[試験](../../Tests/OneParser.lean) は、字句の列を2つの実装のそれぞれに渡し、返ったプログラムを `Surface.parse` の結果と、位置も含めて比べる。

- `Examples` の99ファイル。すべて同じプログラムになる。
- 字句を1つ抜く、重ねる、入れ替えた420個、`==`、`match`、`type` と矢印を組み合わせた29個、`refl` のパターンの6個、モジュールの名前と見出しの13個。合否が一致し、428個は両方が拒否する。拒否するときは、止まる場所も同じ。ただし、Lean 版が別の理由(組の最後の名前、`Impl` の仕様の名前がない、`Spec` に `:` がある、同じ名前の二重の導入)で先に拒否する場合は、場所を比べていない。

## 確かめていないこと

- 文字の列を字句に切り、種類に分ける所と、1つの列や模様で同じ名前を2回導入していないかの検査は、試験の側の Lean が行う。
- `yuta` コマンドは、まだ Lean の構文解析を使う。

## 比べて見つかった違い

以前の Lean 版は、`x == a -> B` を `(x == a) -> B` と読むのに、`x == (a, b) -> B` を `x == ((a, b) -> B)` と読んだ。括弧の後の矢印だけを先に取っていたためである。この読み方では、文法に木が2つでき、1字句で決まらない。yuta の文法に合わせて Lean 版を直した。`Examples` に、この形を使うプログラムはない。

モジュールの見出しを比べる例を足すと、yuta の文法は `Spec S : T` と `Impl I : S for J` を通し、Lean 版は断っていた。文法のほうを直した。見出しは `Spec`/`Library`、`Impl`、`Proof` の3通りで、`for` を持てるのは `Proof` だけである。

## 検査時間

yuta の文法とつないで、`Descent` は約15秒(0.8 GB)、`Machine` は約18秒。そのうち約10秒と約13秒は、文法に依らない部分である。

## 直した処理系の制限

- 部品が、別の Spec を埋める `Impl` を `use` できなかった。`YutaSets` は `Yuta` の文法についての表なので、`Yuta` の中身を知る必要がある([決まり](../language.md))。
- 法則に出る関数の呼び出しが、別の呼び出しの結果を `match` して止まるとき(`way(ways(x), i)`)、`match ... as f` で仮定が書き換わらなかった。`match` で名前を付けた呼び出しは、中のどこかが止まっている間は名前のまま扱う。
- 穴を埋めるとき、型だけを比べればよいのに、埋める証明の中身まで全部展開していた。`YutaSets` の `table` で、つなぐときにメモリを使い切っていた。

## yuta で書いて困ったことと要望

| 困ったこと | 種類 | 今の書き方 | 一般の形 |
|---|---|---|---|
| 読んだものの値を、名前ごとの型 `Value(x: Name)` にできない。`vs: Values(Then(Eat(Left), r))` を `Word(w, q, t, us)` に場合分けしても、`q` が `r` だと分からず、起こらない `Empty` も省けない | 書けない | 全部の名前の値を1つの型にまとめ、起こらない場合を `_ => Absent` などで埋める([YutaAction](../../Examples/Parser/YutaAction.yuta) に36行) | 添字の等式を、構成子の単射性と「違う構成子は等しくない」で、入れ子の中まで解く。今は1段だけ([制限](one-limits.md#残した制限)) |
| 有限個の構成子を持つ `data` で、等しいかの判定、全部の値の列、番号、列に全部入っていることの証明を毎回書く | 長い | `fits` に同じ形の行が35行。表 `kinds`、`number`、`listed` は `sets.py` が作る | 欄のない `data` は有限集合なので、宣言から4つとも決まる |
| 停止が構造から出ない再帰に、足りる歩数の計算と証明が要る | 長い | [Lookahead](../../Examples/Parser/Lookahead.yuta) の229行のうち、数の補題と歩数の証明に97行 | 小さくなる量についての再帰。仕様には出ないので、差し替えは妨げない |
| 記号の列 `Then(Eat(BraceL), Then(Read(Body), ...))` が読みにくい | 長い | 補助関数 `one` から `six` | 「空」と「先頭と残り」の2つの構成子を持つ型の、列の書き方 |
| `yuta run FILES -- Descent.parse '...'` の入力に、字句を書けない。字句の種類は仕様の穴で、中身が見えないと断られる | 書けない | 値を作る試験の側の Lean から実行する | 入力を読む場所を、つないだ後の中身が見えるモジュールとして選べるようにする |

先に欲しいのは1行目である。起こらない場合の行が消え、組み立ての書き間違いが型の誤りとして見つかる。この5つは要望で、処理系は変えていない。

## 再現

```sh
lake build yuta one-parser
python3 Tests/one.py
.lake/build/bin/one-parser
```
