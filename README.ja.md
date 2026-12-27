# Yuta

[English](README.md) · [言語ガイド](docs/language.md) · [証明の範囲](docs/theory.md)

**バグのない世界を作ろう。**

Yuta は、プログラムの正しさから、計算量、メモリの使い方まで、数学的に検証できるプログラミング言語です。

## 加速するソフトウェア開発に、正しさの保証を。

AI でコードを書く速度が上がるほど、変更後も正しさを確かめられることが重要になります。Yuta では、仕様を固定したまま、人間や AI が書いた新しい実装を同じ基準で検証できます。

## 何を証明できる？

- **メモリ管理** — [アロケータの利用例](Examples/Allocator/Client.yuta)では、確保処理が何重に入れ子になっても、処理後のメモリマップが開始時と一致し、確保した領域が残らないことを証明します。[別の使用中の領域を壊さないこと](Examples/Allocator/Laws.yuta)も検証できます。
- **計算量とメモリ使用量** — [コピーの例](Examples/CopyCost.yuta)では、長さ n のビット列を正しく複製するのに、読み書きが計 2n 回、出力領域が n セル必要だと証明します。
- **後方互換性** — [旧版が書き出したメッセージ](Examples/Compatibility.yuta)を、新版がすべて元の内容に復元できることを証明します。
- **データ移行** — [キューの内部表現を変えても](Examples/Queue/Move.yuta)、要素の順序が保たれ、移行後に要素を追加しても新旧の内容が一致することを証明します。
- **プロトコルの安全性** — [署名付きコマンドの例](Examples/SignedCommand.yuta)では、署名の検証に通るのは信頼する署名者が署名した命令だけで、署名者は許可した命令にだけ署名すると仮定します。このとき、受信側が受理する命令はすべて許可済みだと証明できます。

証明の範囲は仕様とモデルで決まります。コピーの例は実機のピークメモリを予測するものではありません。署名の例も、暗号方式そのものの安全性や、過去の命令の再送を防ぐことまでは保証しません。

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
