| 例 | 修正前 | 事前の期待 | 修正後 |
|---|---|---|---|
| [origin](scripts/language-numbers/origin.yuta) | `f` も 2 として受理 | `d:D` だけ受理 | `d` 単独は 2、`f` は `A.2 is not a constructor of N` で拒否 |
| [field](scripts/language-numbers/field.yuta) | `1(0)` として受理 | 欄不足で拒否 | 拒否。欄が1つ不足 |
| [zero](scripts/language-numbers/zero.yuta) | `0(0)` として受理 | 欄不足で拒否 | 拒否。欄が1つ不足 |
| [other](scripts/language-numbers/other.yuta) | `S(S(0))` として受理 | 同じ A でも D の構成子は N を作れない | 拒否。`A.2 is not a constructor of N` |
| [mixed](scripts/language-numbers/mixed.yuta) | 受理、0 と 1 | 先に一致する枝を使う | 受理。入力 0 で `f` は 0、`g` は 1 |

**main に入れてよい。** 5例は期待通りで、旧版との比較に退行はなく、全24試験が通った。`mixed` は同じ構成子に二つの枝が一致する。既存の `match` の順序を守り、重複検査は追加しない。

## 変更

名前の種類や修飾のフラグは増やしていない。`Resolve` では構成子の候補と一緒に数字名の綴りを残す。版を移すときは構成子を公開する側のモジュール名を移し、数字はそのままにする。`Terms.construct` は短い名前で欄を探し、数かどうかは元の語で決める。これでパターンと同様に `A.1` は数に展開されない。必要な型が関数なら、残りの欄を取る関数として渡せる。

[境界試験](../Tests/one_limits.py) に5例と対照例を追加し、[言語の説明](../docs/language.md) に規則を追記した。核、受理定理、`rewrite` は変更していない。

## 試験

- main 3636a847 と [旧境界例444件](scripts/language-numbers/old.py) を比較。250件の受理で印字、警告位置、核の定義本体が一致し、残り194件も結果に差なし。[生成60本](scripts/language-numbers/names.py) の検査、`run`、`compare`、`exchange` の240対も終了値・出力が一致。
- [追加試験](scripts/language-numbers/probe.py) の3,532文字列は標準の `-o` 補正後に一致。440文は Descent、Machine とも Lean と同じ260文を受理し、構文木と印字往復に差なし。
- `lake build yuta`、`python3 Tests/one_limits.py`（受理267件・拒否200件）、`Tests/search.py` の `offered_cases` が成功。式・パターン・実行時入力で欄の省略を拒否し、版を並べるときの `S@2.0` も検査した。
- `lake build Yuta yuta Tests round-trip one-parser` 成功。全体試験用に `source-meaning one-link host qualified` も再ビルドした。
- `python3 Tests/run.py` は **24/24成功**。印字の往復は無作為20,000本と99ファイルが一致。通常名を修飾する `qualified 4000` は受理3,629件・拒否371件で差なし。この試験は数字を修飾しないので、数字の規則は上の境界例で検査した。

重い実行は `turn.py` を通した。全体試験では一時的に Python のスレッドプールを1ワーカーに制限し、`LEAN_NUM_THREADS=2`、実時間90分・プロセスツリーの RSS 合計2.7 GB を上限とした。実測は約63分、最大約1.56 GB。

## 既存の制限

`exchange` では同じモジュールの複数の型が同じ構成子を持ち、片方だけが別版になると、候補集合が変わって `would mean something else beside the other version` と断ることがある。次の V を両側に置くと `A.0(a)` で起き、`0(a)` や `Zed(a)` にしても main と修正版の両方で起きる。版の候補の規則は変更していない。

```yuta
Spec A { data T; data N { 0(T); 1; Zed(T); } fn a:T; fn f:N { A.0(a) } data D { 0; 1; Zed; } }
```

再現は `python3 -B research/scripts/language-numbers/run.py NN exchange V.yuta -- V.yuta`。[前回](LanguageNumbersResult.md) の直接の構成子に対する `match S@2.0(I@2.X)` の照合拒否も残る。
