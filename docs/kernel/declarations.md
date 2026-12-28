# 宣言 Σ を1本の依存する列にする

2026-12-25、UK-H27。`yuta` の検査器をこの形に置き換え、2026-12-26 に main へ入れた。前の main はタグ `archive/before-UK-H27` にある。
規則、検査器、証明は `Yuta/Kernel/Parameters/`(`sorry` なし)、`yuta` の入口は [Kernel.lean](../../Yuta/Surface/Kernel.lean)、接続は [Link.lean](../../Yuta/Surface/Link.lean)。

**2026-12-26 の後の変更で、`yuta` の検査器と接続は [1つの文脈](one-context.md) の形になった(UK-H39)。** 大域の定数も局所変数と同じ文脈の変数で、隠した型は変数、型引数は `Surface` も使う。以下は UK-H27 の時点の記録で、定理は今も通る。

## 形

```text
Σ ::= · | Σ, data D^S (Δ) : Ix → Type | Σ, c^s :ᵐ A [:= t]
```

- `A`、`Δ`、`Ix`、欄は、古い宣言をすべて参照できる。
- `Δ` はどの構築子も変えない先頭の添字。その型だけは `Type` より上でもよい。
- 本体 `t` は、モード `m` の引数と同じに検査する。`m = index` なら何も消費しない検査になり、使用回数を数えない法則を表す。
- `S` は「`S` の引数の値を複製してよければ `D` の値も複製してよい」、`s` は「`c` に決まった数の引数を与えた型の値を複製してよい」という印。`s` は本体のない定数だけが持てる。
- 定数は名前を出すたびに作られる閉じた項なので、`m` は `A` に条件を付けない。

項は名前のまま使用量を数え、型は、名前を本体で置き換えてから付ける。変換は合流だけで決まり、δ の規則はない。

## 証明したこと

どれも、本体のない定数(穴)が残る列でも成り立つ。無矛盾性だけは、全部の定数に本体がある列について述べる。

| 主張 | 名前 |
|---|---|
| 検査器は規則とちょうど一致する(健全で完全) | `push_iff`、`requestR` |
| 型は合流を除いて1つに決まる | `typeUnique` |
| 簡約、代入、本体の展開で、型と使用量が保たれる | `multiType`、`multiUse`、`Built.safe` |
| 型の付く項は強正規化する | `Built.strong` |
| 構築子のない型の閉じた項は受理されない | `Built.consistent` |
| 受理された宣言は、穴を埋めても受理される | `Linked.data`、`Linked.const` |

最後の定理の仮定は、隠した型を除去する項がないこと、穴を埋めるものの型、モード、複製の印が合うこと。接続はこの条件だけを確かめる。

## 接続

接続は、部品の宣言を古い順に見て、名前を付け替えて足すか、同じ宣言が既にあることを確かめる。足す宣言の証明は上の定理が与えるので、検査し直さない。
[OneLink.lean](../../Tests/OneLink.lean) は、つないだ結果の宣言を最初から検査し直して確かめる。Codegen を含む16個のプログラムと3つの小さな例で、754宣言がすべて受理された。

## 時間

同じ機械で続けて測った。

| 証明 | 置き換える前(d3cd4c46) | 置き換えた後 |
|---|---|---|
| Codegen | 23.1〜23.4 秒 | 20.5〜21.4 秒 |
| Parser(yuta の文法) | 5.2 秒 | 5.1〜5.4 秒 |

## 消えた場合分け

| 置き換える前 | 置き換えた後 |
|---|---|
| 数えない法則の別表と、使ってよいかの検査(`unspent`、`lawHoles`、`revealed`) | `index` モード |
| 全部の宣言をもう一度調べる監査(`audit`、`survey`) | 受理したものしか列に入らない |
| 接続だけの検査器(`weave`、`widen`、`adopt`) | 名前の付け替え |
| 接続が型の穴と項の穴を別々に埋める(`addTypes`、`fillTerms`) | 宣言の順に1回で処理する |
| 引数のない資源を関数に包んで遅らせる(`thunk`、`delay`) | 定数のモードが型に条件を付けない |
| 短い本体と展開した本体の両方を試す | 名前のまま検査する |

`Yuta/Surface/` の行数はほぼ同じ(+265、−248 行)。

## 書けるようになったもの

`data Reach(State) { Here: Reach(start); … }` のように、仕様が中身を決めていない関数を添字に使う型が書ける。以前は `unknown global` と答えた。例は [Reach.yuta](../../Examples/Reach.yuta)。

## まだ残っていること

- 隠した型は、まだ構築子のない族で表し、除去を `keepsHidden` で禁じている。
- 型引数は核にあるが、`Surface` は使っていない。`List[T]` と等式は、使う型ごとに族を作る。
- 仕様 A の実装が B を使い、B の実装が A を使うと、宣言に循環がなくても `Specs are filled in a circle` と拒否する。
- `data State` を `data State { Node(List[State]); }` で埋め、使う側も `List[State]` を使うと拒否する。
- `Surface` が型を読むときに、以前の推論 `UK2.infer` を使う。受理の判定には使わない。
- 一般の `List (A : Type)` から取り出した要素は、`A` が複製できる型でも2回使えない。
- 核 UK2 について証明した定理のうち、実行機械が必ず答えを返すこと(`Surface.Machine.runs`、UK-H33)、隠した型のパラメトリシティ(UK-H34)、M1 の受理との関係(UK-H32)は、この列へは移していない。`runs` は [1つの文脈](one-context.md) の形で証明し直した。
- δ を持つ以前の試作(`research/Declarations/`、約2,700行)は使わず、main から外した。タグは `archive/before-proof-cleanup`。

## `Node(List[Node])`

核の規則は足さなくてよい。木と木の列を、2値の添字を持つ1つの族にする。

```text
data Tr : B → Type { node : N → Tr many → Tr one;  nil : Tr many;  more : Tr one → Tr many → Tr many }
```

`Tr many` と `List (Tr one)` の間の変換は両方向とも型検査を通り、往復が恒等であることの証明項も通る([CheckerColumnCases.lean](../../research/CheckerColumnCases.lean))。1つの `elim` で木と列の両方に再帰できる。ただし2つの型は変換では等しくないので、`List` の関数を使う所には変換が入る。`Surface` がこの族と変換を作る処理は書いていない。

核に入れ子の規則を足す場合は、引数が正の位置にだけ現れるという印、`List` の `elim` の中で帰納法の仮定を作る新しい簡約、族の意味が要素の集合について単調であることの証明が要る。

## 反例探し

- 無作為な列 160,000 本を、本体の一部を隠して検査し、全部見える列で検査し直した。食い違い0件。隠した資源を捕まえることを許した変異では、5,000本で29件の誤りが見つかる。
- 書いた意味と核の計算の照合(`source-meaning 4000`): 4,000個のプログラムを受理し、305,456回の呼び出しと1,236本の等式で食い違い0件。
- [CheckerSurfaceAudit.lean](../../research/CheckerSurfaceAudit.lean) は、`yuta` が受理した例を、本体を全部入れた形で `M1.Total.audit` にも渡す。完成した11の例で全部受理された。名前のままの形では、法則の証明が名前の本体を見ないと型の合わない例(`Laws`)を M1 は拒否する。
- `python3 research/scripts/checker/one_kernels.py 1 23 columns` は、以前の検査器と新しい検査器の合否を宣言ごとに比べる。146のプログラムで違いは886件あり、どれも新しい方だけが受理した。理由は2種類で、複製できない型の定数を何度も名前で呼べること(752件)と、名前の本体を見て型を比べること(134件)である。どちらも上の規則で意図した違いで、以前の検査器だけが受理した例は0件。比べるための [CheckerColumnKernels.lean](../../research/CheckerColumnKernels.lean) は2つの公理を仮定するので、証明ではない。
- 複製の印の仮定「引数が複製できるなら」を、欄の束縛のモードの検査に使う規則には反例があった。いまの規則では使わない。

## 再現

```sh
lake build yuta Yuta one-link source-meaning parameter-search
.lake/build/bin/one-link long
.lake/build/bin/source-meaning 4000
python3 Tests/one.py; python3 Tests/search.py; python3 Tests/codegen.py; python3 Tests/ecosystem.py
```
