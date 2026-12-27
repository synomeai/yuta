# Yuta

[English](README.md) · [言語ガイド](docs/language.md) · [証明の範囲](docs/theory.md)

**バグのない世界を作ろう。**

Yuta は、プログラムの振る舞いと、計算やメモリにかかるコストを一緒に検証できる言語です。

- **依存型** — プログラムの仕様を型として表現できます。
- **線形型** — 資源を何回使うかをコンパイル時に検査できます。
- **形式検証** — プログラムと数学的な証明を同じ言語で書けます。

Yuta では、仕様・実装・証明を分離しています。開発のスピードが上がっても、仕様を固定したまま実装を変更し、そのたびに同じ法則が成り立つかを確かめられます。

## 何を証明できる？

| 開発中の問い | Yuta で証明する性質 |
|---|---|
| コピーには何回の操作とどれだけのメモリが必要か？ | [コピー](Examples/CopyCost.yuta)では、長さ n のビット列を変えずに複製でき、読み書きは計 2n 回、出力に必要な領域は n セルです。 |
| 書き込みで別の領域を壊さないか？ | [メモリアロケータ](Examples/Allocator/Laws.yuta)では、使用中のブロックに書き込んでも、別の使用中のブロックから読み出す値は変わりません。 |
| 新しいソフトウェアで古いデータを読めるか？ | [後方互換性](Examples/Compatibility.yuta)では、旧版が書き出したどのメッセージも、新版の読み手が元の内容に復元できます。 |
| 内部表現を変更してもデータを引き継げるか？ | [キューの移行](Examples/Queue/Move.yuta)では、移行後も要素の順序が保たれ、さらに要素を追加しても新旧のキューの内容が一致します。 |

コピーの例で数えるのは、モデルで定義した読み書きと出力用のセルです。実機での処理時間やプロセス全体のピークメモリは対象外です。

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
.lake/build/bin/yuta Examples/Allocator/Spec.yuta Examples/Allocator/FirstFit.yuta Examples/Allocator/Laws.yuta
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
