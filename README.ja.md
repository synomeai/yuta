# Yuta

[English](README.md) · [実例](Examples/README.md) · [理論の地図](docs/theory.md) · [Apache 2.0](LICENSE)

**この世界からバグをなくそう。**

Yuta は、プログラムの動作、計算量、メモリ使用が仕様を満たすことを、実行前に証明するためのプログラミング言語です。仕様は依存型で書き、実装と証明は小さな核が検査します。証明が通れば、その性質は試した入力だけでなく、仕様が許すすべての入力で成り立ちます。

Yuta は研究開発版です。[証明した範囲と、していない範囲](#証明した範囲としていない範囲)を分けて載せています。

## Yuta の性質

**依存型（dependent types）** — 型が値に依存できるので、仕様を型として、その証明をプログラムとして、同じ言語で書けます。たとえば「出力は入力と等しい」「手数は 2n 回」がそのまま型になります。型検査に通れば、証明が正しいと確かめられたことになります。

**線形型（linear types）** — 資源として宣言した値は、ちょうど 1 回使わなければなりません。2 回使っても、使わずに捨ててもコンパイルエラーになります。メモリブロックやセッションを線形な値として渡す API なら、解放忘れと二重解放を実行前に防げます。

**参照透過性（referential transparency）** — 式をその値で置き換えても、結果は変わりません。等しいものどうしを置き換えながらプログラムの動きを追うことができ、同じ置き換えを証明にも使えます。核については Lean 4 で証明済みです。ソースについては[条件付きで](Yuta/Surface/Transparency/README.md)証明しています。

**`Spec`・`Impl`・`Proof` の分離** — 利用側のコードは、実装の中身を見ずに `Spec` だけを使って検査します。実装を差し替えても、新しい実装が同じ `Spec` を満たすことを証明すれば、利用側の証明はそのまま成り立ちます。何が保証されているかは、`Spec` を読めばわかります。

**小さな核（small kernel）** — 何を受理するかを決める規則は、[約 1,000 行の Lean](Yuta/Kernel/README.md) です。検査器がこの規則どおりに受理することと、受理した項の計算が必ず停止することを、Lean で証明しています。人、自動探索、AI のどれが書いた証明も同じ検査を通るので、書き手を信用する必要はありません。

## 例：計算量を仕様に書く

ビット列をコピーする関数の仕様です。結果の正しさに加えて、読み書きの回数と出力セルの数も決めています。

```text
Spec CopyCost {
  // ... データ型と、関数 output、steps、cells、length、twice

  fn copy(xs: Bits): Run;    // Run は Read と Write の列

  law correct(xs: Bits): output(copy(xs)) == xs;
  law work(xs: Bits): steps(copy(xs)) == twice(length(xs));
  law space(xs: Bits): cells(copy(xs)) == length(xs);
}
```

実装と、リストについての帰納法による証明です。

```text
Impl OnePass : CopyCost {
  fn copy(xs) {
    match xs { Nil => Done; Cons(b, r) => Read(Write(b, copy(r))); }
  }
}

Proof ByInduction : CopyCost(OnePass) {
  law correct(xs) { match xs { Nil => refl; Cons(b, r) => rewrite correct(r); refl; } }
  law work(xs) { match xs { Nil => refl; Cons(b, r) => rewrite work(r); refl; } }
  law space(xs) { match xs { Nil => refl; Cons(b, r) => rewrite space(r); refl; } }
}
```

各ビットを 2 回読む実装に変えると、コピーの結果は正しいままですが、Yuta は受理せず、反例を示します。

```text
the law work is false at xs = Cons(Off, Nil)
```

全文：[Spec](Examples/CopyCost/Spec.yuta) · [Impl](Examples/CopyCost/OnePass.yuta) · [Proof](Examples/CopyCost/Proof.yuta)

## 非機能要件を証明する

計算量、メモリの分離、認可、互換性は、ふつうテスト、レビュー、監視で確かめます。Yuta では、これらも法則として仕様に書き、証明できます。次の例は、いまの Yuta で検査が通ります。

| 要件 | 証明したこと |
|---|---|
| [計算量](Examples/CopyCost/Spec.yuta) | n ビットのコピーに必要な読み書きは、ちょうど 2n 回である。 |
| [メモリ使用量](Examples/CopyCost/Spec.yuta) | n ビットのコピーで書き込む出力セルは、ちょうど n 個である。 |
| [メモリリークの防止](Examples/Allocator/Client.yuta) | 入れ子の確保処理がすべて終わると、空き領域を含むメモリマップが元に戻る。 |
| [メモリの分離](Examples/Allocator/Laws.yuta) | あるブロックに書き込んでも、使用中の別のブロックから読み出す値は変わらない。 |
| [認可](Examples/SignedCommand.yuta) | 検証を通った署名が本物で、署名者が許可された命令だけに署名するなら、許可された命令だけを受理する。 |
| [後方互換性](Examples/Compatibility.yuta) | 旧版が書き出したすべてのメッセージを、新版が元の内容に復元できる。 |
| [データ移行](Examples/Queue/Move.yuta) | キューを別の実装に移しても順序が保たれ、同じ要素を追加した後も新旧の内容が一致する。 |

**証明しているのは、`Spec` に書いたモデルについての性質です。** 計算量とメモリは `Spec` で決めた単位で数えます。実際の秒数や、プロセス全体のメモリ使用量ではありません。アロケータの例も、メモリマップのモデルについての証明で、実機の RAM は対象外です。

## 試す

[elan](https://github.com/leanprover/elan) をインストールして、Yuta をビルドします。数分かかります。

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

## 証明した範囲と、していない範囲

| 部分 | 状態 |
|---|---|
| 受理した項は書かれた型を持ち、その計算は必ず停止する | Lean で証明済み |
| 検査器は、核の規則が認めるものだけを、漏れなく受理する | Lean で証明済み |
| 穴が残っていなければ、空の型を持つ項は受理されない（無矛盾性） | Lean で証明済み |
| `yuta run` の結果は、核の計算と一致する | 手数の上限が十分大きい場合について、Lean で証明済み |
| `.yuta` のソースから核の項への変換 | **一般には未証明。** プログラムごとに、別の手順でソースを読み直し、核が検査した項と照合する |
| WebAssembly の実行ファイルを作る `yuta build` | **試験中。** 結果を保つことの証明は未完成で、テストで確かめている |

そのため、保証の前提は核だけではありません。Lean 4 自体、Yuta の構文解析と名前解決、上の照合、そして `Spec` が意図を正しく表していることも前提になります。`checked, open: ...` と表示されたときは、並んだ項目を埋められることも仮定しています。定理の一覧、前提、残っているギャップは[理論の地図](docs/theory.md)にあります。

## 目標

OS のカーネルまでのシステムソフトウェアを、証明と一緒に Yuta で書けるようにすることが目標です。まだ実現していません。そこに向けて、次の性質の証明を目指しています。

- 解放済みの領域を、古い参照から読み書きできない
- 許されたどの実行順序でも、デッドロックが起きない
- 書き込み中に電源が落ちても、最後に確定した状態を復元できる

## さらに詳しく

- [実例](Examples/README.md)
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
