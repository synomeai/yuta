# Yuta

[English](README.md) · [言語ガイド](docs/language.md) · [証明の範囲](docs/theory.md)

**Yuta は、依存型と線形型を備えたプログラミング言語です。** 関数の仕様・実装・証明を同じ言語で書き、実装が仕様を満たすことを検査できます。

| 機能 | 何を表現できるか |
|---|---|
| 依存型 | 入力の値に応じて戻り値の型を決められます。たとえば、ベクトルの長さを型に含められます。 |
| 線形型 | 引数をちょうど1回使うことを要求できます。論理上の使用と実行時の使用を別々に追跡します。 |
| 仕様と証明 | 同じAPIに対して複数の実装を用意し、それぞれが共通の法則を満たすことを証明できます。 |

変数の使用回数を扱う仕組みは量的型理論に基づいています。言語の核については、強正規化、型と使用量の保存、無矛盾性などを Lean 4 で機械検証しています。[各定理の前提と適用範囲](docs/theory.md)を公開しています。現在は研究開発版です。

## ファイル形式の変換を例に

たとえば、ファイル形式をV1からV2へ更新する処理を考えます。先頭の印だけを変え、中身はそのまま残したい。壊れた入力なら、理由と元のデータを返したい。Yutaでは、この約束を実装から切り離して書けます。

| ファイル | 役割 |
|---|---|
| [Spec.yuta](Examples/Format/Spec.yuta) | 正常な入力、空の入力、未知の形式、途中で切れた入力について、期待する結果を定めます。 |
| [Direct.yuta](Examples/Format/Direct.yuta) | 失敗時に元の値をそのまま返します。実装の下に各法則の証明があります。 |
| [Rebuild.yuta](Examples/Format/Rebuild.yuta) | 失敗時に同じ値を組み立て直します。同じ仕様に対して別の証明を付けています。 |

## 始める

Lean の道具 [elan](https://github.com/leanprover/elan) を入れておくと、[指定の版の Lean](lean-toolchain) は最初のビルドのときに自動で入ります。ほかのライブラリは使いません。

~~~sh
lake build -q                       # コマンド yuta を作る
d=Examples/Format
# 仕様、実装、証明を検査する
.lake/build/bin/yuta $d/Spec.yuta $d/Direct.yuta
# checked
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
