| 例 | 修正前 | 事前の期待 | 修正後 |
|---|---|---|---|
| [origin](origin.yuta) | 受理 | `d:D` だけ受理 | `d` は 2、`f` は `A.2 is not a constructor of N` |
| [field](field.yuta) | 受理 | 欄不足で拒否 | `1 takes 1 fields, but 0 were given` |
| [zero](zero.yuta) | 受理 | 欄不足で拒否 | `0 takes 1 fields, but 0 were given` |
| [other](other.yuta) | 受理 | 同じ A でも D の構成子は N を作れない | `A.2 is not a constructor of N` |
| [mixed](mixed.yuta) | 受理、0 と 1 | 先に一致する枝を使う | 受理。入力 0 で `f` は 0、`g` は 1 |

5例は期待通り。main への取り込み判断は全体試験の後に記す。`mixed` は同じ構成子に二つの枝が一致する。既存の `match` の順序を守り、重複検査は追加しない。

## 変更

名前の種類や修飾のフラグは増やしていない。`Resolve` では構成子の候補と一緒に数字名の綴りを残す。版を移すときは構成子を公開する側のモジュール名を移し、数字はそのままにする。`Terms.construct` は短い名前で欄を探し、数かどうかは元の語で決める。これでパターンと同様に `A.1` は数に展開されない。必要な型が関数なら、残りの欄を取る関数として渡せる。

[境界試験](../../Tests/one_limits.py) に5例と対照例を追加し、[言語の説明](../../docs/language.md) に規則を追記した。核、受理定理、`rewrite` は変更していない。

## 試験

- main 3636a847 と [旧境界例444件](old.py) を比較。250件の受理で印字、警告位置、核の定義本体が一致し、残り194件も結果に差なし。[生成60本](names.py) の検査、`run`、`compare`、`exchange` の240対も終了値・出力が一致。
- [追加試験](probe.py) の3,532文字列は標準の `-o` 補正後に一致。440文は Descent、Machine とも Lean と同じ260文を受理し、構文木と印字往復に差なし。
- `lake build yuta`、`python3 Tests/one_limits.py`（受理267件・拒否200件）、`Tests/search.py` の `offered_cases` が成功。式・パターン・実行時入力で欄の省略を拒否し、版を並べるときの `S@2.0` も検査した。
