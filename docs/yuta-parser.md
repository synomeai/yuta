# yuta で書いた構文解析

2026-12-25。[コード生成](yuta-codegen.md)、[字句解析](yuta-lexer.md)に続く、yuta で作った処理系の3つ目の部品。[Examples/One/Parser](../Examples/One/Parser) にある。

## 分け方

| ファイル | 役割 |
|---|---|
| [Grammar](../Examples/One/Parser/Grammar.yuta) | 仕様。文法が決めること: 字句の種類、名前、`choose(x, a, b)`(次の2つの字句 `a`、`b` を見て、名前 `x` をどう読むか) |
| [Yuta](../Examples/One/Parser/Yuta.yuta) | yuta の文法。`Grammar` を埋める |
| [Brackets](../Examples/One/Parser/Brackets.yuta) | 括弧の対応だけの小さい文法。同じ構文解析器と証明を使う |
| [Spec](../Examples/One/Parser/Spec.yuta)、[Direct](../Examples/One/Parser/Direct.yuta)、[Proof](../Examples/One/Parser/Proof.yuta) | 構文解析器の約束、実装、証明。文法の中身は使わないので、`Grammar` を埋めるどの文法でも成り立つ |

## 証明したこと

| 法則 | 意味 |
|---|---|
| `whole` | 返した木の字句を並べ、残りをつなげると、元の字句の列に戻る |
| `right` | 返した木は文法どおりである |
| `finds` | 文法どおりの木があれば、十分な燃料で、必ずその木を返す |

`finds` に要る燃料は `steps(t)`。答えの木は一つに決まる。燃料が足りないときは、間違いとは別の結果 `Out` になる。

## Lean 版との比較

[試験](../Tests/OneParser.lean) は、字句の列を yuta の構文解析器に渡し、返った木を `Surface.parse` の結果と比べる。位置も含む。

- `Examples` の100ファイル。今の書き方の67ファイルは同じ木になり、以前の書き方の33ファイルは両方が拒否する。
- 字句を1つ抜く、重ねる、入れ替えた420個。合否が一致し、395個は両方が拒否する。
- 拒否するときは、止まる場所も同じ。ただし、Lean 版が文法以外の理由(空の括弧、`Impl` の仕様の名前がない、[同じ名前の二重の導入](surface-names.md))で先に拒否する場合は、場所を比べていない。

## 確かめていないこと

- 字句の種類分け(どの語が予約語か、大文字で始まるか)、同じ名前を2回導入していないかの検査、木を `Surface.Syntax` の形に直す所は、試験の側の Lean が行う。
- 例の大きさに十分な燃料(字句の数の10倍)は、試験で足りただけで、足りることの証明はない。
- `yuta` コマンドは、まだ Lean の構文解析を使う。

## 検査時間

yuta の文法とつなぐと約6.6秒。以前はつないだ後に全体を検査し直していたので、2分では終わらなかった。[UK-H21](uk-linking.md) がこの検査を不要にした。

## 直した処理系の制限

- `match f(x) as g { ... }` で、`f(x)` を含む仮定が各場合に書き換わらなかった。`as` のない `match` と同じ扱いにした。
- 仕様の穴の関数(ここでは `choose`)を呼んだ結果も、場合分けのときに名前を付けて扱う。
- 書き換えても変わらない等式の `rewrite` は、誤りにせず先へ進む。

## 再現

```sh
lake build yuta SurfaceTests
python3 Tests/one.py
lake env lean --run Tests/OneParser.lean
```
