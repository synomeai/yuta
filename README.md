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

## 参照透過性

たとえば、`id` が恒等関数なら、`let x = id(A); f(x)` の右辺を `A` に置き換えても結果は変わりません。yuta では、こうした置換の根拠を核の簡約で表します。

**二つの項が同じ項まで簡約できるなら、同じ本文にそれぞれを代入した結果も、同じ項まで簡約できます。** 変数が結果の型に現れる場合も同様です。核の [`joinOpen`](Yuta/Kernel/OneContext/Conversion.lean) から導けます。

ソース記法についても、閉じた世界での読み取りや名前の束縛に関する条件のもと、次の二つを Lean で証明しています。

- `acceptedSubstitution` は、同じ型の二式を `let` に入れたとき、核での簡約の一致が本文と結果型に引き継がれることを示します。
- `acceptedInline` は、変数の参照先を保って `let` の束縛を取り除けるとき、変換前後の式に同じ核の項と型を与えられることを示します。

任意の書き換え後に型推論や使用量の検査が再び通ることまでは保証しません。[証明の前提と範囲](Yuta/Surface/Transparency/README.md) · [Lean の定理](Yuta/Surface/Transparency/Substitution/Accepted.lean)

`yuta run` は入力を検査した後、呼び出しを一度だけ評価します。すべての宣言に本体があれば実行機械を使い、未定義の宣言が残る場合は核で正規化します。表示には検査済みの戻り型と計算結果を使います。エラーの診断でも同じ呼び出しを再実行しません。

ソースを直接評価して核と比較する[独立した評価器](Tests/SourceProof/Meaning.lean)はテスト専用です。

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
sh Tests/Transparency/run.sh  # 参照透過性の証明、公理依存、実行例を検査する
lake build Tests source-meaning one-link one-parser round-trip host qualified
python3 Tests/run.py   # 言語の試験
~~~

`lake build Research` は、文書が根拠にしている模型と以前の核を検査します。

## ライセンス

[Apache License 2.0](LICENSE)
