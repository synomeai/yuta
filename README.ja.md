# Yuta

[English](README.md) · [試す](#試す) · [実例](Examples/README.md) · [理論の地図](docs/theory.md) · [Apache 2.0](LICENSE)

**この世界からバグをなくそう。**

Yuta は、プログラムの正しさに加えて、計算量、メモリ安全性、メモリ使用量などの非機能要件が守られることを証明できるプログラミング言語です。

## Yuta の性質

Yuta は次の性質を持っています。

**依存型（dependent types）** — テストケースを選ぶ代わりに、仕様が許すすべての入力について確かめられます。正しさも計算量も型として書き、型検査がその証明を確かめます。

**線形型（linear types）** — メモリやセッションの解放忘れと二重解放を、レビューや本番で探す前に型検査で見つけられます。資源として宣言した値は、ちょうど 1 回使わないとコンパイルエラーになります。

**参照透過性（referential transparency）** — 隠れた状態を追わずに、コードを式の置き換えだけで読み、書き換えられます。置換が結果を変えないことは、核については Lean 4 で証明済みで、ソースについては[条件付きで](Yuta/Surface/Transparency/README.md)証明しています。

**`Spec`・`Impl`・`Proof` の分離** — 実装を差し替えても、利用側のコードと証明を書き直さずに済みます。利用側は `Spec` だけに依存するので、レビューでも、何が保証されているかは `Spec` を読めばわかります。

**小さな核（small kernel）** — AI や外部の人が書いた証明も、書き手を信用せずに受け取れます。どの証明も同じ検査を通ります。受理の規則は[約 1,000 行の Lean](Yuta/Kernel/README.md) で、検査器がその規則どおりに判定することは証明済みです。

## 証明できること

開発や運用で問題になりやすい場面ごとに、いまの Yuta で検査が通る例を挙げます。

| 場面 | Yuta で証明できること | 何がうれしいか |
|---|---|---|
| 変更で処理が重くなる | [n ビットのコピーは、読み書きがちょうど 2n 回、出力がちょうど n セル](Examples/CopyCost/README.ja.md) | 余分な読み書きが混ざると、結果が正しくても、検査の時点で反例つきで断られる |
| メモリを返し忘れる、壊す | [確保処理がすべて終わるとメモリマップが元に戻る](Examples/Allocator/Client.yuta)。[あるブロックへの書き込みは、使用中の別のブロックに影響しない](Examples/Allocator/Laws.yuta) | 再現しにくい不具合を、負荷試験で探すのではなく、どの操作列でも起きないと示せる |
| 権限の確認が抜ける | [受理するのは許可された命令だけ](Examples/SignedCommand.yuta)。検証を通った署名が本物で、署名者が許可された命令だけに署名することを前提にする | 前提が仕様に明記されるので、監査で見るべき所がはっきりする |
| 版を上げると古いデータが読めない | [旧版が書いたすべてのメッセージを、新版が元の内容に復元できる](Examples/Compatibility.yuta) | 手元にある古いデータだけでなく、旧版が書きうるすべてのデータについて、公開前に確かめられる |
| データ移行で内容が変わる | [キューを別の実装に移しても、順序と、その後に追加した結果が一致する](Examples/Queue/Move.yuta) | 移行先でも同じ結果になることを、移行する前に確かめられる |
| 実装を書き直す | [2 通りの実装が、同じファイル形式の仕様を満たす](Examples/Format/Spec.yuta) | 利用側に影響しないことを、`Spec` に照らして確かめられる |
| AI や自動生成のコードを受け入れる | [`yuta fill` が見つけた実装と証明](#試す)も、人が書いたものと同じ検査を通る | 生成されたコードを 1 行ずつ追う代わりに、`Spec` のレビューに集中できる |

計算量とメモリは、`Spec` で決めたモデルの上で証明したもので、実際の秒数やプロセス全体のメモリではありません。実行ファイルを作る `yuta build` は試験中で、変換の正しさは未証明です。詳しくは[証明した範囲と、していない範囲](docs/scope.ja.md)を見てください。

## ほかの言語との違い

| 言語 | Yuta が優れている点 |
|---|---|
| [Dafny](https://dafny.org/) | **証明の合否が SMT ソルバーに左右されません。** Dafny の検証器は [Boogie と Z3](https://dafny.org/dafny/DafnyRef/DafnyRef) を使い、式によっては Z3 がタイムアウトします。Yuta では証明そのものが項として残り、合否は核の規則だけで決まります。 |
| [Verus](https://verus-lang.github.io/verus/guide/overview.html) | **証明の合否を Z3 に任せず、正しさを Lean で証明した検査器で決めます。** Verus は[検証器自体の検証を目標に含めていません](https://verus-lang.github.io/verus/guide/overview.html)。また、Verus では仕様を関数や[トレイト](https://verus-lang.github.io/verus/guide/traits.html)に付けますが、Yuta では独立した `Spec` に書き、実装も証明も別のモジュールとして差し替えられます。 |
| [Lean 4](https://lean-lang.org/) | **資源の使い方を型で強制できます。** Lean は資源を[参照カウント](https://lean-lang.org/doc/reference/latest/Run-Time-Code/Reference-Counting/)によって実行時に管理します。Yuta は、使い忘れと二重使用を型検査で断ります。`Spec`・`Impl`・`Proof` の分離も言語の構文に組み込んでいます。 |
| [Rust](https://www.rust-lang.org/) | **関数が意図どおりの値を計算することまで証明できます。** Rust ではこれを[テストで確かめます](https://doc.rust-lang.org/book/ch11-00-testing.html)。また、Rust は[メモリリークがないことを保証しません](https://doc.rust-lang.org/book/ch15-06-reference-cycles.html)が、Yuta の線形な値は捨てるとコンパイルエラーになります。 |

Yuta はまだ研究段階で、実績、ライブラリ、開発環境では、どの言語にも及びません。

## 試す

[elan](https://github.com/leanprover/elan) をインストールして、次のコマンドを実行します。ビルドには数分かかります。

```sh
git clone https://github.com/synomeai/yuta.git
cd yuta
lake build -q
```

```sh
# 実装と証明を検査する
.lake/build/bin/yuta Examples/CopyCost/Spec.yuta Examples/CopyCost/OnePass.yuta Examples/CopyCost/Proof.yuta
# checked

# 関数を実行する
.lake/build/bin/yuta run Examples/CopyCost/Spec.yuta Examples/CopyCost/OnePass.yuta Examples/CopyCost/Proof.yuta -- copy 'Cons(On, Cons(Off, Nil))'
# Read(Write(On, Read(Write(Off, Done))))

# Spec だけから、実装と証明を探す
.lake/build/bin/yuta fill Examples/CopyCost/Spec.yuta
```

この例では、`yuta fill` が実装と証明の両方を見つけます。探索は発見的な方法なので、大きな仕様では見つからないことがよくあります。

## 目標

目標は、OS のカーネルまでのシステムソフトウェアを、証明と一緒に Yuta で書けるようにすることです。まだ実現していません。そこに向けて、次の性質の証明を目指しています。

- 生成した実行ファイルが、解放済みの領域を読み書きしない
- 許されたどの実行順序でも、デッドロックが起きない
- 書き込み中に電源が落ちても、最後に確定した状態を復元できる

## さらに詳しく

- [実例](Examples/README.md)
- [証明した範囲と、していない範囲](docs/scope.ja.md)
- [言語ガイド](docs/language.md)
- [核とその証明](Yuta/Kernel/README.md)
- [実行ファイルの作り方](docs/surface/build.md)（試験中）
- [文書一覧](docs/index.md)

証明を検査し、言語のテストを走らせる手順です。

```sh
lake build Yuta               # 核と処理系の証明を全部検査する
sh Tests/Transparency/run.sh  # 参照透過性の証明、公理依存、実行例を検査する
lake build yuta Tests source-meaning one-link one-parser round-trip host qualified arithmetic-forms compiled yuta-wasm
python3 Tests/run.py          # 言語のテスト
```
