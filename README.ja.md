# Yuta

[English](README.md) · [試す](#試す) · [実例](Examples/README.md) · [理論の地図](docs/theory.md) · [Apache 2.0](LICENSE)

**この世界からバグをなくそう。**

Yuta は、プログラムの正しさに加えて、計算量、メモリ安全性、メモリ使用量などの非機能要件が守られることを証明できるプログラミング言語です。

## Yuta の性質

Yuta は次の性質を持っています。

**依存型（dependent types）** — 仕様、プログラム、証明を 1 つの言語で書けます。型検査に通った証明は、テストで試した入力だけでなく、仕様が許すすべての入力に効きます。計算量も仕様に書けるので、各ビットを 2 回読むコピー関数は、結果が正しくても[反例つきで断られます](Examples/CopyCost/README.ja.md)。

**線形型（linear types）** — 資源はちょうど 1 回使わなければならず、2 回使っても、使わずに捨ててもコンパイルエラーになります。API がメモリブロックやセッションを線形な値として渡せば、二重解放だけでなく、解放忘れも型検査で見つかります。

**参照透過性（referential transparency）** — 等しい式どうしを置き換えて、プログラムの性質を等式の変形で導けます。リファクタリングの前後で意味が同じことも、同じ方法で証明できます。置換が結果を変えないことは、核については Lean 4 で証明済みで、ソースについては[条件付きで](Yuta/Surface/Transparency/README.md)証明しています。

**`Spec`・`Impl`・`Proof` の分離** — 利用側は `Spec` だけに依存します。実装を速いものに差し替えても、それが同じ `Spec` を満たすことを証明すれば、利用側の証明は書き直さずに済みます。レビューでは、`Spec` を読めば何が保証されているかがわかります。

**小さな核（small kernel）** — AI や自動探索が書いた証明も、書き手を信用せずに受け取れます。どの証明も同じ検査を通り、受理の規則は[約 1,000 行の Lean](Yuta/Kernel/README.md) に収まっています。検査器がこの規則どおりに判定することは、Lean で証明済みです。

## 証明できること

ふつうはテスト、レビュー、監視で確かめる要件も、仕様に書いて証明できます。次の例は、いまの Yuta で検査が通ります。

| 要件 | 証明したこと |
|---|---|
| [計算量](Examples/CopyCost/README.ja.md) | n ビットのコピーに必要な読み書きは、ちょうど 2n 回である。 |
| [メモリ使用量](Examples/CopyCost/README.ja.md) | n ビットのコピーで書き込む出力セルは、ちょうど n 個である。 |
| [メモリリークの防止](Examples/Allocator/Client.yuta) | 入れ子の確保処理がすべて終わると、空き領域を含むメモリマップが元に戻る。 |
| [メモリの分離](Examples/Allocator/Laws.yuta) | あるブロックに書き込んでも、使用中の別のブロックから読み出す値は変わらない。 |
| [認可](Examples/SignedCommand.yuta) | 検証を通った署名が本物で、署名者が許可された命令だけに署名するなら、許可された命令だけを受理する。 |
| [後方互換性](Examples/Compatibility.yuta) | 旧版が書き出したすべてのメッセージを、新版が元の内容に復元できる。 |
| [データ移行](Examples/Queue/Move.yuta) | キューを別の実装に移しても順序が保たれ、同じ要素を追加した後も新旧の内容が一致する。 |

計算量とメモリは、`Spec` で決めたモデルの上で証明したもので、実際の秒数やプロセス全体のメモリではありません。実行ファイルを作る `yuta build` は試験中で、変換の正しさは未証明です。詳しくは[証明した範囲と、していない範囲](docs/scope.ja.md)を見てください。

## ほかの言語との違い

| 言語 | 困ること | Yuta なら |
|---|---|---|
| [Rust](https://www.rust-lang.org/) | コンパイルが通っても、[関数が意図どおりの値を返すかは確かめられない](https://doc.rust-lang.org/book/ch11-00-testing.html)。言語だけではテストに頼る。 | 仕様が許すすべての入力で、仕様どおりの値を返すと証明できる。 |
| [Dafny](https://dafny.org/) | 検証に使う Z3 が、[式によっては時間切れになり](https://dafny.org/dafny/DafnyRef/DafnyRef)、検証が落ちる。 | SMT ソルバーを使わないので、合否がソルバーの時間切れに左右されない。 |
| [Verus](https://verus-lang.github.io/verus/guide/overview.html) | [検証器自体の正しさは、検証の目標に入っていない](https://verus-lang.github.io/verus/guide/overview.html)。 | 検査器が核の規則どおりに判定することを、Lean で証明している。 |
| [Lean 4](https://lean-lang.org/) | 標準では、[値が共有されていないかを実行時に調べる](https://lean-lang.org/doc/reference/latest/Run-Time-Code/Reference-Counting/)。資源をちょうど 1 回使うことを型で強制しない。 | 線形型で宣言した資源は、使い忘れも二重使用も型検査で落ちる。 |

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
