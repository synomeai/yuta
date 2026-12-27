# Yuta

[English](README.md) · [言語ガイド](docs/language.md) · [証明の範囲](docs/theory.md)

**バグのない世界を作ろう。**

Yuta は、プログラムの正しさから、計算量、メモリの使い方まで、数学的に検証できるプログラミング言語です。

## 加速するソフトウェア開発に、正しさの保証を。

AI でコードを書く速度が上がるほど、変更後も正しさを確かめられることが重要になります。Yuta では、仕様を固定したまま、人間や AI が書いた新しい実装を同じ基準で検証できます。

## 何を証明できる？

### Yuta で検査した証明例

| 分野 | 証明した性質 |
|---|---|
| [メモリリークの防止](Examples/Allocator/Client.yuta) | 入れ子の確保処理がすべて終わると、空き領域を含むメモリマップが元に戻る。 |
| [メモリの分離](Examples/Allocator/Laws.yuta) | あるブロックに書き込んでも、別の使用中のブロックから読み出す値は変わらない。 |
| [計算量](Examples/CopyCost.yuta) | n ビットのコピーに必要な読み書きは、合計 2n 回になる。 |
| [メモリ使用量](Examples/CopyCost.yuta) | n ビットのコピーに使う出力領域は、ちょうど n セルになる。 |
| [後方互換性](Examples/Compatibility.yuta) | 旧版が書き出したすべてのメッセージを、新版が元の内容に復元できる。 |
| [データ移行](Examples/Queue/Move.yuta) | キューを移行しても順序が保たれ、同じ要素を追加した後も新旧の内容が一致する。 |
| [署名付きコマンドの認可](Examples/SignedCommand.yuta) | 署名の真正性と署名者による認可を仮定すると、受信側が受理する命令はすべて許可済みである。 |

各証明の範囲は、リンク先の仕様とモデルで決まります。コピーの例では出力用のセルを数えます。実機のピークメモリは対象外です。署名の例では、暗号方式の安全性そのものや再送攻撃への耐性は証明していません。

### 今後の応用例

| 分野 | 証明したい性質 |
|---|---|
| 障害復旧 | 書き込みの途中で電源が落ちても、再起動後に最後に確定した状態を復元できる。 |
| プライバシー | 秘密の入力だけを変えても、公開される出力は変わらない。 |
| 並行処理 | 許されたどの実行順序でも、複数の処理が互いのロックを待ち続けることがない。 |
| 数値計算 | 仕様で定めた入力範囲では、途中の計算も含めて整数がオーバーフローしない。 |
| AI によるコード変更 | AI が書き換えた関数が、仕様で許されたすべての入力に対して元の関数と同じ結果を返す。 |

## どうやって実現する？

依存型で仕様を型として表現し、プログラムと数学的証明を同じ言語で書けます。線形型で、資源をちょうど1回使うことを要求できます。仕様（`Spec`）、実装（`Impl`）、証明（`Proof`）は分けて記述します。

### 参照透過性（研究中）

式をその計算結果で置き換えても、プログラムの意味が変わらない性質です。同じ環境で同じ入口式を評価して成功したとき、結果は一意であり、その値を使う純粋な計算で再利用できることを[Lean 4 で証明しました](research/SharedEvaluation.lean)。任意の Yuta プログラムの中で式を置き換えられるという一般定理は研究中です。

## 例：ファイル形式の更新

次の法則は「V1 のヘッダを V2 に変えても、後ろのデータは変わらない」と定めます。

~~~text
law success(x: Byte, tail: List[Byte]):
  upgrade(Cons(V1, Cons(x, tail))) == Ok(Cons(V2, Cons(x, tail)));
~~~

| ファイル | 役割 |
|---|---|
| [Spec.yuta](Examples/Format/Spec.yuta) | 正常な入力、空の入力、未知の形式、途中で切れた入力について、期待する結果を定めます。 |
| [Direct.yuta](Examples/Format/Direct.yuta) | 失敗時に元の値をそのまま返します。実装の下に各法則の証明があります。 |
| [Rebuild.yuta](Examples/Format/Rebuild.yuta) | 失敗時に同じ値を組み立て直します。同じ仕様に対して別の証明を付けています。 |

[言語の核と Lean 4 による証明](docs/theory.md) · 研究開発版

## 始める

Lean の道具 [elan](https://github.com/leanprover/elan) を入れておくと、[指定の版の Lean](lean-toolchain) は最初のビルドのときに自動で入ります。ほかのライブラリは使いません。

~~~sh
lake build -q                       # コマンド yuta を作る
d=Examples/Format
# 仕様、実装、証明を検査する
.lake/build/bin/yuta $d/Spec.yuta $d/Direct.yuta
# checked

.lake/build/bin/yuta Examples/CopyCost.yuta
.lake/build/bin/yuta Examples/Compatibility.yuta
.lake/build/bin/yuta Examples/Allocator/Spec.yuta Examples/Allocator/FirstFit.yuta Examples/Allocator/Laws.yuta Examples/Allocator/Client.yuta
.lake/build/bin/yuta Examples/SignedCommand.yuta
# checked, open: 署名の前提は未実装です
# 検査してから実行する
.lake/build/bin/yuta run $d/Spec.yuta $d/Direct.yuta -- upgrade 'Cons(V1, Cons(Data, Nil))'
# Ok(Cons(V2, Cons(Data, Nil)))
# 別の実装に交換する
.lake/build/bin/yuta run $d/Spec.yuta $d/Rebuild.yuta -- upgrade 'Cons(V1, Cons(Data, Nil))'
# 書きかけの所に、何が使えて何が要るかを見る
.lake/build/bin/yuta $d/Spec.yuta $d/Draft.yuta
~~~

### わざと壊してみる

`Direct.yuta` の成功時の返り値だけを `Ok(Cons(V2, Cons(x, tail)))` から `Ok(Cons(V1, Cons(x, tail)))` に変え、もう一度検査します。次のように、法則が破れる具体例が表示されます。

~~~text
the law success is false at x = V1, tail = Nil
~~~

仕様に含まれない要件は検査できません。たとえば、この例が扱うのは記号のリストで、ディスクへの書き込みや電源断からの復旧は範囲外です。

Spec、Impl、Proof は同じ言葉で書きます。自分の部品を書くときは、[書き方](docs/language.md)と[例の案内](Examples/README.md)から始めてください。

## 穴を埋める、比べる、交換する

書きかけの所に入る式や証明は、処理系に探させられます。見つかった候補は、人が書いたものと同じ検査を通ったときだけ表示します。[使い方と限界](docs/one-search.md)

~~~sh
d=Examples/Queue
# 仕様から実装と証明を作る
.lake/build/bin/yuta fill Examples/Format/Spec.yuta
# 二つの仕様のどちらが強いかを調べる
.lake/build/bin/yuta compare OLD.yuta -- NEW.yuta
# 動いている部品の状態を、新しい部品に移して続ける
.lake/build/bin/yuta exchange $d/Spec.yuta $d/Chain.yuta -- $d/Spec.yuta $d/Tagged.yuta \
  -- $d/Move.yuta -- live A B C
# Held(Held(Held(End, A), B), C)
~~~

Spec・Impl・Proof はすべて AI に書かせられます。守りたい法則と、その意味を決める依存先は利用側が別に持ち、提案された実装をその仕様で検査します。仕様の側を変えられると結果が逆転する例は [B4.0](docs/design/b40.md) にあります。

以前の構文と、そのコマンド `yuta-old`、`yuta-gen` は 2026-12-25 に外しました。タグ `archive/yuta-old` で読めます。[外したものと代わり](docs/history/removed-commands.md)

## 判断に迷ったとき

部品の配り方、互換性の言い方、新しい機能の入れ方は、[yuta の原則](docs/principles.md)から決めます。根拠になる定理と、まだ証明していないことを並べて書いてあります。

## 何がどこにあるか

| 場所 | 内容 |
|---|---|
| [Yuta/Surface](Yuta/Surface) | 処理系。構文解析、検査、実行、探索と、それについての証明 |
| [Yuta/Kernel](Yuta/Kernel/README.md) | 核。型と使用量の規則、検査器、その正しさの証明 |
| [Examples](Examples/README.md) | `.yuta` で書いた例 |
| [Tests](Tests) | 試験。`python3 Tests/run.py` で走らせる |
| [docs](docs/index.md) | 文書。書き方、理論、設計、経緯 |
| [research](research/README.md) | 模型、以前の核、実験の記録。`yuta` は使わない |

| 知りたいこと | 読むもの |
|---|---|
| 書き方と制限 | [一つの言葉での書き方](docs/language.md) |
| 核の規則、主定理、証明の状態 | [理論の地図](docs/theory.md) |
| 何を試し、何が成り立たなかったか | [仮説と検証結果の一覧](docs/hypotheses.md) |
| 部品の配り方、互換性の言い方 | [yuta の原則](docs/principles.md) |
| 完成条件 | [完成条件と実装順序](docs/v5-completion.md) |

## 証明と試験を確かめる

~~~sh
lake build Yuta        # 核と処理系の証明を全部検査する
lake build Tests source-meaning one-link host
python3 Tests/run.py   # 言語の試験
~~~

`lake build Research` は、文書が根拠にしている模型と以前の核を検査します。

## ライセンス

[Apache License 2.0](LICENSE)
