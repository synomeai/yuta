| 文 | 判定 |
|---|---|
| `grown`（移行先ごとに残りの仕事が `Fits`） | 証明済み |
| `Reached` から次の交換に必要な `Valid` | 証明済み。済んだ仕事への追加条件なし |
| `span` | 証明済み。文は変更なし |
| 編集欄の交換と履歴を捨てる変更 | 受理と拒否を確認 |
| ビルド・全体試験 | ビルド成功、全体試験中 |

**main への取り込みは全体試験まで保留。**

## 模型

[Claims3.lean](Claims3.lean) で条件を変えたのは `Play.move` だけ。前回の A ↦ A、B ↦ C、C ↦ A は中間版で B の枝が書けず、残したまま移れない。先に実行してから移ることはできる。

- `abstraction` は移行元の `Fits` だけで1回の比較を示す。`split` は同じ既知の値の枝に進む。移行のたびに残りの仕事の `Fits` を取り直すので、次の比較にも使える。
- `Reached.valid` は次の交換があるときの主張。開始と操作はその交換の `closed` から関係を得て `keeps` の左側を使う。移行直後は直前の交換の `moved` と `keeps` の右側を使う。過去の仕事を移行先で評価し直す必要はない。
- `span` は `Q` を満たす組を `P` に取り、左右の射影で復元する。空関係も含む。公理依存は `grown` が `propext`、`span` が `propext` と `Quot.sound`。

証明前の[有限探索](search3.py)では、2状態、構成子1→2→3、全27通りのコールバックで、版・述語・関係・移行を固定種723で10万組生成。両交換を満たす133組の全てに中間版で書けない仕事を済ませた履歴があり、104組は中間版の有効状態が1個だった。到達状態と移行あり・なしの状態対を閉包まで調べ、`Valid` 違反も応答差も0。左右各0〜3要素の全689関係も復元できた。

再現はルートで `python3 -B research/OneRule/search3.py`、`LEAN_NUM_THREADS=2 lean -j2 -M1600 research/OneRule/Claims3.lean`。

## 試作

`exchangeable` の次の行と[交換の説明](../../docs/one-search.md#交換)、[言語の説明](../../docs/language.md)に約束の範囲を明記した。検査対象は渡された両版と交換の法則で、使う側の残りの仕事は移行のたびに別途検査する。`-- F …` の実行結果には説明を混ぜない。生成器では型引数の関係の検索、証拠を並べる処理、関係の添字の組み立てを共通化した。

[rule_cases](../../Tests/search.py) に [Flat → Zipper](move/Move.yuta) を追加。次の実行で `View(Then(Then(Start, A), B), End)` に戻る。`moveBuffer` で `past(t, l)` を `None` に替えた1か所の変更は、`movedBuffer` が履歴 `p` を要求するため型不一致で拒否された。

```sh
cd research/OneRule/move
../../../.lake/build/bin/yuta exchange Spec.yuta Flat.yuta -- Spec.yuta Zipper.yuta -- Move.yuta Live.yuta -- undo1
```
