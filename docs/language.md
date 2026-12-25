# yuta の書き方(一つの言葉)

2026-12-25、[UK-H10](hypotheses.md) の成果。Spec、Impl、Proof、Library を同じ書き方で書く。処理系は `Surface/`、コマンドは `yuta1`。いまは従来の `yuta` と並べて置いてある。

## 例

仕様は、名前と型を並べた「穴」の一覧。本体のない宣言が穴になる。

```text
Spec Queue {
  data Page { A; B; C; }
  data Rest { End; Held(Rest, Page); }

  type State;                                  // 中身は決めない
  fn start: State;
  fn put(s: State, x: Page): State;
  fn close(s: State): Rest;

  law starts: close(start) == End;
  law puts(once s: State, index x: Page): close(put(s, x)) == Held(close(s), x);
}
```

Impl は型と関数の穴を、Proof は法則の穴を埋める。穴に書いてある型は省いてよい。

```text
Impl Chain : Queue {
  type State { Chain(Rest); }
  fn start { Chain(End) }
  fn put(s, x) { match s { Chain(r) => Chain(Held(r, x)); } }
  fn close(s) { match s { Chain(r) => r; } }
}
Proof ByChain : Queue for Chain {
  law starts { refl }
  law puts(s, x) { match s { Chain(r) => refl; } }
}
```

使う側は `use Queue;` と書く。中身を知らないまま検査されるので、どの部品とつないでも成り立つ。

```sh
yuta1 Spec.yuta Client.yuta                       # 穴を残したまま検査
yuta1 Spec.yuta Chain.yuta Client.yuta --run two A B   # 部品とつないで実行
```

## 値の使い方

| 宣言 | 意味 | 書かないときの使い方 |
|---|---|---|
| `data` | 情報。捨てても、2回使ってもよい | 何回でも |
| `type` | 資源。欄に資源を持てる | ちょうど1回。法則の引数では、型や式の中でだけ |

引数や欄の前に `once`、`reuse`、`index`(型や法則の中でだけ)、`erase`、`ghost`(どちらも実行時に消える)を書くと、個別に選べる。

## 式

| 書き方 | 意味 |
|---|---|
| `match x { C(a, b) => ...; _ => ...; }` | 場合分け。入れ子、`(x, y)` の同時の場合分けもできる |
| `match x as e { ... }` | 各場合で、`x` とその形が等しいという式 `e` も使う |
| 自分自身の呼び出し | 最初に `match` した引数の、直接の部品に対してだけできる。他の引数は変えてよい |
| `let x = ...;` `let (a, b) = ...;` | 名前を付ける |
| `(a, b)` `(x: A, B)` | 組と、組の型。法則では「かつ」「ある x について」 |
| `A -> B` `(x: A) -> B` `fn(x) { ... }` | 関数の型と、関数。法則では「ならば」「すべての x について」 |
| `List[T]` `fn map[T, U](...)` | 型の引数。呼ぶときは、分かるなら省ける |
| `a == b` | 等しいという命題 |
| `refl` | 両辺を計算すると同じになる |
| `rewrite e;` `rewrite <- e;` | 等式 `e` を使って、示したい式を書き換える |

法則は「命題を返す関数」にすぎない。帰納法は自分自身の呼び出しで、仮定は引数で書く。

## 核への直し方

| 書いた形 | 核の形 |
|---|---|
| 互いに呼び合う型 | 番号の付いた一つの型 |
| 型の引数 | 使った組み合わせごとの型 |
| 変わる引数を持つ再帰 | 残りの引数を受け取る関数を返す再帰 |
| 再帰の結果と、元の部品の両方を使う | 値をもう一度渡す。法則では、同じ値だという証拠も返す |
| 互いに呼び合う関数や法則 | 全員の結果を一度に返す一つの再帰 |
| 仕様を使う部品 | 穴を未知のまま検査し、後で中身に置き換えて、全体をもう一度検査 |

できた項は、最後に核が全部を最初から検査し直す。`--run` は、実行した結果が核の計算と同じことも毎回確かめる。

## 確かめたこと

| 基準 | 結果 |
|---|---|
| 核の変更 | `research/UK2` の変更は0行(0f34272 から) |
| 以前は書けなかった6つの形 | 全部書けて、動く([Words](../Examples/One/Words.yuta))。一階のものは UK4 のコード生成でも同じ結果([試験](../Tests/OneCodegen.lean)) |
| 仕様と証明が同じ書き方 | [Frame](../Examples/One/Frame/Spec.yuta) の2部品、[コンパイラの正しさ](../Examples/One/Compiler.yuta)、[本の貸し出し](../Examples/One/Lending/Spec.yuta) の2部品が合格 |
| 中身を隠した交換 | [キュー](../Examples/One/Queue/Spec.yuta) の2部品を、同じ使う側のプログラムとつないで実行。中身をのぞく使う側は拒否 |
| 誤りの拒否 | わざと間違えた例を [Tests/one.py](../Tests/one.py) で全部拒否 |

## まだできないこと

- **書いた法則と核の命題が同じ意味かは、照合していない。** 核が保証するのは、直した後の命題が証明されていること。直し方の誤りは見つけられない。前の処理系にあった照合に当たるものが要る。
- 新しい実行機械には、正しさの証明がない。毎回の結果を核と比べて補っている。
- 長い入力。前と同じ上限に当たる。
- 資源を返す再帰を、`data` の上で書くこと。核の「再帰の結果は部品と同じ使い方になる」という規則による。
- 添字付きの型の `match` で、添字が式のときに、その場合に分かる等式を自動では使わない。
- 型引数を持つ関数どうしの、互いの呼び出し。
- 届かない場合分けを書いても、警告しない。

## 再現

```sh
lake build yuta1 SurfaceTests
python3 Tests/one.py
lake env lean --run Tests/OneCodegen.lean
```
