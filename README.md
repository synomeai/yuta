# yuta

[研究・開発索引](docs/index.md) · [yuta の原則](docs/principles.md)

yuta は、大きなソフトウェアの部品を一つずつ交換しながら、必要な性質が今も成立するかを確かめるための言語です。

たとえば、保存したデータを読み戻せることを保証したいとします。新しい書き込み処理を導入しても、以前のデータは読める必要があります。そこで旧版と新版の書き手に同じ仕様を適用し、読み手を共有します。

| 役割 | この例で書くこと |
|---|---|
| Spec | 書いた値を読み出すと元に戻るという法則 |
| Impl | 旧版の書き手、新版の書き手、共通の読み手 |
| Proof | 選んだ書き手と読み手の組ごとに法則が成り立つ根拠 |

新版の書き手だけを変更したとき、旧版の証明が変更箇所に依存しなければ再利用したい。読み手を変更したときは両方の証明への影響を調べたい。どちらの場合も、最初から検査したときと同じ判定を得ることが目標です。

## 使う

Spec、Impl、Proof を同じ言葉で書きます。[書き方](docs/language.md)に、例と制限をまとめています。

~~~sh
lake build yuta
d=Examples/One/Format
# 仕様、実装、証明を検査する
.lake/build/bin/yuta $d/Spec.yuta $d/Direct.yuta
# 検査してから実行する
.lake/build/bin/yuta $d/Spec.yuta $d/Direct.yuta --run upgrade 'Cons(V1, Cons(Data, Nil))'
# Ok(Cons(V2, Cons(Data, Nil)))
# 別の実装に交換する
.lake/build/bin/yuta $d/Spec.yuta $d/Rebuild.yuta --run upgrade 'Cons(V1, Cons(Data, Nil))'
# 書きかけの所に、何が使えて何が要るかを見る
.lake/build/bin/yuta $d/Spec.yuta $d/Draft.yuta
~~~

## 穴を埋める、比べる、交換する

書きかけの所に入る式や証明は、処理系に探させられます。見つかった候補は、人が書いたものと同じ検査を通ったときだけ表示します。[使い方と限界](docs/one-search.md)

~~~sh
d=Examples/One/Queue
# 仕様から実装と証明を作る
.lake/build/bin/yuta Examples/One/Format/Spec.yuta --fill
# 二つの仕様のどちらが強いかを調べる
.lake/build/bin/yuta --compare OLD.yuta -- NEW.yuta
# 動いている部品の状態を、新しい部品に移して続ける
.lake/build/bin/yuta --exchange $d/Spec.yuta $d/Chain.yuta -- $d/Spec.yuta $d/Tagged.yuta \
  -- $d/Move.yuta --run live A B C
# Held(Held(Held(End, A), B), C)
~~~

Spec・Impl・Proof はすべて AI に書かせられます。守りたい法則と、その意味を決める依存先は利用側が別に持ち、提案された実装をその仕様で検査します。仕様の側を変えられると結果が逆転する例は [B4.0](docs/b40.md) にあります。

以前の構文と、そのコマンド `yuta-old`、`yuta-gen` は 2026-12-25 に外しました。タグ `archive/yuta-old` で読めます。[外したものと代わり](docs/removed-commands.md)

## 判断に迷ったとき

部品の配り方、互換性の言い方、新しい機能の入れ方は、[yuta の原則](docs/principles.md)から決めます。根拠になる定理と、まだ証明していないことを並べて書いてあります。

## どこから読むか

| 知りたいこと | 読むもの |
|---|---|
| 書き方と制限 | [一つの言葉での書き方](docs/language.md) |
| 核の規則、主定理、証明の状態 | [理論の地図](docs/theory.md) |
| 何を試し、何が成り立たなかったか | [仮説と検証結果の一覧](docs/hypotheses.md) |
| 仕様を誰が決めるか | [B4.0](docs/b40.md) |
| 部品の間で何を共有するか | [契約と複数世代の互換性](docs/component-boundary.md) |
| 権限の返却、応答が失われた後の扱い | [所有、操作、再開、回収の共通規則](docs/authority.md) |
| 完成条件 | [完成条件と実装順序](docs/v5-completion.md) |
| 以前の実験と反例 | [研究フォルダの案内](research/README.md)、[研究総覧](research/notes/csz/README.md)、[基礎研究の索引](research/foundations/README.md) |
| 消した開発記録 | [消した文書と、残す結論](docs/archived-docs.md)。タグ `archive/old-docs` で読めます |

検査と証明は [UK 系の核](docs/theory.md)だけで行います。`K2`、`K7`、`K10`、`K11` などのフォルダは以前の試作で、`yuta` は使いません。リポジトリ直下で、[指定の Lean バージョン](lean-toolchain)を使って実行します。
