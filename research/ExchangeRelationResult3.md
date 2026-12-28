| 文 | 判定 |
|---|---|
| `grown`（移行先ごとに残りの仕事が `Fits`） | 証明済み |
| `Reached` から次の交換に必要な `Valid` | 証明済み。済んだ仕事への追加条件なし |
| `span` | 証明済み。文は変更なし |
| 編集欄の交換と履歴を捨てる変更 | 受理と拒否を確認 |
| Library 固有の数の変更 | 応答差あり。`not compared` の対象。Spec から使う場合は拒否 |
| ビルド・全体試験 | 成功、24/24 |

**試作として main に入れてよい。** 同じ仕事が各移行先でも検査を通ることが条件。`not compared` に出た宣言の答えは保証しない。Lean の証明は模型についてのもので、yuta の生成器から模型の前提までの対応は試験で確かめた範囲に限る。

## 模型

[ExchangeRelationClaims.lean](ExchangeRelationClaims.lean) で、反例のあった2回目の文から条件を変えたのは `Play.move` だけ。前回の A ↦ A、B ↦ C、C ↦ A は中間版で B の枝が書けず、残したまま移れない。先に実行してから移ることはできる。

- `abstraction` は移行元の `Fits` だけで1回の比較を示す。`split` は同じ既知の値の枝に進む。移行のたびに残りの仕事の `Fits` を取り直すので、次の比較にも使える。
- `Reached.valid` は次の交換があるときの主張。開始と操作はその交換の `closed` から関係を得て `keeps` の左側を使う。移行直後は直前の交換の `moved` と `keeps` の右側を使う。過去の仕事を移行先で評価し直す必要はない。
- `span` は `Q` を満たす組を `P` に取り、左右の射影で復元する。空関係も含む。公理依存は `grown` が `propext`、`span` が `propext` と `Quot.sound`。

証明前の[有限探索](scripts/exchange-relation/search3.py)では、2状態、構成子1→2→3、全27通りのコールバックで、版・述語・関係・移行を固定種723で10万組生成。両交換を満たす133組の全てに中間版で書けない仕事を済ませた履歴があり、104組は中間版の有効状態が1個だった。到達状態と移行あり・なしの状態対を閉包まで調べ、`Valid` 違反も応答差も0。左右各0〜3要素の全689関係も復元できた。

再現はルートで `python3 -B research/scripts/exchange-relation/search3.py`、`LEAN_NUM_THREADS=2 lean -j2 -M1600 research/ExchangeRelationClaims.lean`。

## 試作

`exchangeable` の次の行と[交換の説明](../docs/one-search.md#交換)、[言語の説明](../docs/language.md)に約束の範囲を明記した。検査対象は渡された両版と交換の法則で、使う側の残りの仕事は移行のたびに別途検査する。`-- F …` の実行結果には説明を混ぜない。生成器では型引数の関係の検索、証拠を並べる処理、関係の添字の組み立てを共通化した。

[rule_cases](../Tests/search.py) に [Flat → Zipper](scripts/exchange-relation/move/Move.yuta) を追加。次の実行で `View(Then(Then(Start, A), B), End)` に戻る。`moveBuffer` で `past(t, l)` を `None` に替えた1か所の変更は、`movedBuffer` が履歴 `p` を要求するため型不一致で拒否された。

```sh
cd research/OneRule/move
../../../.lake/build/bin/yuta exchange Spec.yuta Flat.yuta -- Spec.yuta Zipper.yuta -- Move.yuta Live.yuta -- undo1
```

## 模型の外

[probe3.py](scripts/exchange-relation/probe3.py)（ルートで `python3 -B research/scripts/exchange-relation/probe3.py`）で次を確認した。

- 再帰型の欄で構成子を追加・並べ替えし、隠した状態を `id[T](once x: T)` に渡した。`_` の枝がある仕事は移行あり・なしとも `Off`。列挙だけの仕事は移行先で `no case for C`。新しい構成子 C をコールバックに渡す変更は単独実行で `On`、交換では証明が通らない。
- Library の引数の欄に `Holds` を加えると、生成する条件が `keeps_Holds` から `moveHolds` に変わった。
- Library だけで2桁の各桁を2値から3値に増やすと、同じ `read(2)` でも `On` から `Off` になる。無関係な Spec の交換は通り、`L.Digit, L.Pair, L.read, L.say` の全てが比較対象外と表示された。Spec から `say` を参照すると拒否された。

`lake build Yuta yuta Tests` 成功。試験用実行ファイルも再ビルドし、`python3 Tests/run.py` は24/24成功。実行時だけ Lean の起動をロックし、Python の試験プールを1ワーカーに制限した。試験数は変更していない。
