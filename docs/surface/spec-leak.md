# 仕様に実装が入り込むか

2026-12-26、UK-H36。書き手の試行は main 90716008、例の確認は main 5b2a91cb で行った。処理系は変更していない。例は [Bounded](../../Examples/Bounded/Spec.yuta) と [Loans](../../Examples/Loans/Spec.yuta)、試験は [Tests/spec_parts.py](../../Tests/spec_parts.py)。

**結論。** 今の言語でも、状態の表し方を Spec に出さずに書ける。ただし自然に書くと、法則が `(s: State)` の全体を量化し、操作では到達しない値にも成り立つことを要求する。これは表現の選び方を制限する。関係 `Holds(n, s, xs)` を穴として Spec に置くと、この制限は消える。言語が直接の原因なのは、再帰の回数を引数に出す所と、照合の誤りを避けるための補助関数である。

## 試し方

仕様と証明の書き手に、部品の動作と約束を言葉だけで渡し、README、language.md、Examples(題材の例は除く)と `yuta` だけで書かせた。次に別の書き手に、その Spec を変えずに、作りの違う実装を書かせた。

| 題材 | 1つ目の実装 | 2つ目の実装 | 2つ目で、動作に要らないのに足したもの |
|---|---|---|---|
| 容量付きキュー(1) | 列1本と容量 | 列2本と空きの数 | `ghost` の証拠の欄、証拠を作る法則5つ |
| 容量付きキュー(2) | 列2本と空きの数 | 列1本と容量 | 長さの添字、`Le` の証拠、証拠を作る法則7つ |
| 貸し出し | 本ごとの欄 | 票の束 | 「同じ本の票は2枚ない」という証拠の欄。実行時にも残る |
| 並べ替え | 挿入 | 個数を数える | なし |
| 括弧の構文解析 | 層で返す再帰 | 積み重ね | なし |

10個すべて `checked`。状態を持つ3題材だけで、余分なものが要った。状態の型そのものは、5つの Spec のどれにも出ていない。

**限界。** 書き手には、この調査の目的が伝わっていた可能性が高い。同じ方法で起動した確認用のエージェントに、依頼の文が見えていた。したがって「知らずに書いても入り込まない」ことは示していない。入り込んだ所が、避けようとしても残ったことは示している。

## 原因: 到達しない状態への量化

貸し出しの最初の Spec は次の形だった。

```text
law returns(d: Desk, b: Book, k: Member, taken: holder(d, b) == Held(k)):
  (e: Desk, (giveBack(d, b) == Returned(k, e), (c: Book) -> holder(e, c) == changed(b, Nobody, c, holder(d, c))));
```

票の束 `Slip(Novel, Ann, Slip(Novel, Bob, End))` は `open` から作れないが `Desk` の値ではあり、返却後も `holder` は `Held(Bob)` なので、`returns` は偽になる。成り立たせるには、不変条件を `State` の欄に入れるしかない。

不変条件を Spec の穴にする。

```text
data Holds(n: Count, s: State, xs: Pages);       // 中身は部品が決める
law starts(c: Capacity): Holds(cap(c), init(c), None);
law reads(n: Count, s: State, x: Page, xs: Pages, h: Holds(n, s, First(x, xs))):
  (t: State, take(s) == Read(t, x), Holds(n, t, xs));
```

- 部品は、自分の表現関係と不変条件を `Holds` に書く。`State` に証拠の欄は要らない。
- 中身を取り出すだけの関数 `contents`、`capacity`、`view` も要らない。
- 使う側の約束は弱くならない。`Holds` をどう埋めても、`init` から始めた任意の操作列で、応答の列は列1本の模型と一致する([History](../../Examples/Bounded/History.yuta) の `history`)。Spec だけから証明した。
- 失うのは、到達しない `s` についての主張だけ。`Holds` として「`init` から到達でき、模型の列が `xs`」を選べるので、要求は到達する状態に限った法則と同じ強さになる(この同値は紙の上の議論で、yuta では証明していない)。

これは部品と模型の間の模倣関係([UK-H16](../kernel/uk-observation.md))を、仕様の側で存在量化したものに当たる。

## 書き直した例

| | 元 | 書き直し |
|---|---|---|
| Ring の Spec | 35宣言。うち10が表現か組み立ての手順(`State`、`Queue`、`Phase`、`Script`、`seed`、`script`、`items`、`observe`、`late_put`、`late_get`) | [Bounded](../../Examples/Bounded/Spec.yuta)。22宣言、表現はなし |
| 実装 | 回転する2本の列だけ。ほかの作りでも `Ring(...)` の形で結果を返す必要がある | 同じ回転する列、列2本と空き、列1本と容量の3つ |

元の Ring と Lending は 2026-12-27 に外した(main 0f47e5f まで)。約束の対応は次のとおり。`late_put` と `late_get` だけは引き継いでいない。容量を `Capacity` の引数で受け取るので、使い始めた後に容量を増やす操作は、書いても型が付かない。棚の上を動く貸し出し(以前の Lending/Shelf)は [Shelf](../../Examples/Shelf.yuta) に残した。

| 元の法則 | 書き直した例の法則 |
|---|---|
| Ring `initial` | Bounded `starts` |
| Ring `history`(記録と中身が `fifo` と一致) | `history`(記録)と `state`(中身) |
| Ring `resources` | `resources` |
| Ring `late_put`、`late_get`(使い始めた後に容量を増やすと無効) | なし。容量を増やす操作がないので、言うことがない |
| Lending `history`(借り主と全応答が `desk` と一致) | Loans `looks_up`(借り主)と `replies`(任意の履歴の後の応答) |
| Lending `until_returned`(Novel だけ) | `until_returned`(どちらの本でも) |

元の Ring の証明には、すでに関係 `Rel(n, s, m)` があった。書き直しでは、記録の欄を除いた `Rel` がそのまま `Holds` の中身になった。

[Loans](../../Examples/Loans/Spec.yuta) では、票の束だけを持つ [Slips](../../Examples/Loans/Slips.yuta) が、証拠の欄なしで通る。`borrower` による応答の一致と「返るまで貸さない」は、どちらの部品でも [Promises](../../Examples/Loans/Promises.yuta) の同じ証明で成り立つ。

## 元の例の分類

| Spec | 使う側に要らないもの | 差し替えの幅への影響 | 原因 |
|---|---|---|---|
| Ring | 上の10宣言 | 状態の形が決まる | 書き方 |
| Sort(`Cells`) | `left`、`middle`、`right` という手順 | 隣どうしの比較による並べ替えだけになる | 書き方。書き手の Spec は整列と個数だけで済んだ |
| Codegen | 意味 `mean` と機械 `run` の歩数 `n` が同じこと | 歩数の減る最適化ができない | 言語と書き方 |
| Parser(古い版) | 歩数 `n`、`Out`、`steps` | 歩数の数え方が決まる | 書き方。[今の版](yuta-parser.md)は歩数を実装の側で計算し、足りることを証明する |
| Lending、Shelf、Frame | 参照実装(`desk`、`scope`)。Slots とほぼ同じ場合分け | 狭まらない。結果が等しければよい | 書き方 |
| Queue、Box、Policy、Machine、Format、Lexer | なし。ただし Queue、Policy、Machine の法則は全状態を量化する | 不変条件を持つ部品では狭まる | 書き方 |

History、Switch、Data の一部には法則がないので、分類の対象にしていない。

Codegen の例: `App(Lam(On, Var(Zero)), Type)` を `Absent` に縮めたコードは、歩数1で `Out(Void)` を返すが、`mean` は歩数1と2で `Fail` になる。よって `same` は偽になる。`mean(n, g, t) == Ok(v)` なら、ある `m` で `run(m, ...)` が対応する値を返す、という形なら歩数は一致しなくてよい。この形は証明していない。

## 言語が原因の所

| 起きること | 例 | 直し方の案 |
|---|---|---|
| 自分自身を呼べるのは直接の部品だけなので、停止が構造から出ない関数は歩数を数える | Parser の `read(n, ss, ts)` | 歩数を入力から計算し、足りることを証明すれば、Spec には出ない([Parser](yuta-parser.md))。その証明は要る。到達可能性の証拠についての再帰があれば実装からも消えるが、今は、関数の欄の中の自分自身を再帰に使えないので書けない([制限](one-limits.md#残した制限)) |
| 組の型の中の `match` を照合が読み違え、正しい法則を断る | `law p(a: Bit): (c: Bit, c == match same(a, c) { Yes => a; No => c; });` で、source が `x0 == x0` になる | 2026-12-26 に照合を直した。例を書いた時点では Spec に補助関数(Loans の `changed`)が要った |
| 部品の証明が `use` した Library は、実装の中身が見える状態で検査し直され、単独で通った証明が落ちる | `rewrite starts(n)` が `W(Z, n) does not occur in the goal Z == Z` になる | 2026-12-26 に直した。Library は穴のまま1回だけ検査し、部品にはその結果を接続する([書き方](../language.md))。型引数を持つ法則も同じである(例外は型が互いに参照する場合だけ) |

言語への要望としては、`Holds` のための新しい構文は要らない。今の穴と法則で書けるので、[書き方](../language.md)に型として載せるだけでよい。残るのは、証拠についての再帰(照合の誤りと Library の再検査は直した)。

ほかに書き手が困った所: 使い方の誤りの表示が、変数の名前と場所を言わない。`wrong subject`、`has two different meanings`、`sharing requires evidence` は行番号も出ない。`let x: 型 = { ... }`、Spec の中の `use`、`match ... as e` で書き換わる範囲が文書にない。

## 再現

```sh
lake build yuta
python3 Tests/spec_parts.py
```

部品と使う側の組7つの検査と、3つのキューの36回の実行を行う(約2秒)。ほかの Python 試験は走らせていない。
