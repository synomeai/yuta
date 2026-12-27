# Yuta

[English](README.md) · [実例](Examples/README.md) · [証明の範囲](docs/theory.md) · [Apache 2.0](LICENSE)

**バグのない世界を作ろう。**

Yuta は、プログラムの動作や計算量、メモリの使い方が仕様を満たすことを証明できるプログラミング言語です。

- **依存型** — 仕様を型で表し、プログラムと数学的証明を同じ言語で書けます。
- **線形型** — メモリなどの資源をちょうど 1 回使うように指定し、コンパイル時に検査できます。
- **仕様・実装・証明の分離** — 仕様（`Spec`）を固定したまま、実装（`Impl`）ごとに証明（`Proof`）を書けます。[同じ仕様を満たす 2 つの実装](Examples/Format)

## n ビットのコピー

[CopyCost.yuta](Examples/CopyCost.yuta) では、コピー結果が元のデータと一致し、**読み書きは合計 2n 回**、**出力領域は n セル** になることを証明しています。1 ビットごとに読み出しと書き込みを 1 回ずつ数え、実行環境が使うメモリは含めません。

```text
law work(xs: Bits): steps(copy(xs)) == twice(length(xs)) {
  match xs { Nil => refl; Cons(b, r) => { rewrite work(r); refl }; }
}
```

各ビットをもう 1 回ずつ読み出すように変えると、コピー結果は同じでも、読み書きの回数を保証する `work` の証明が通らなくなります。

## 試してみる

[elan](https://github.com/leanprover/elan) をインストールして、次のコマンドを実行します。

```sh
git clone https://github.com/synomeai/yuta.git
cd yuta
lake build -q
.lake/build/bin/yuta Examples/CopyCost.yuta
# checked
```

## ほかの検証例

| 例 | 証明した性質 |
|---|---|
| [メモリの解放](Examples/Allocator/Client.yuta) | 入れ子の確保処理がすべて終わると、メモリマップが元に戻る。 |
| [メモリの分離](Examples/Allocator/Laws.yuta) | あるブロックに書き込んでも、別の使用中のブロックの内容は変わらない。 |
| [後方互換性](Examples/Compatibility.yuta) | 旧版が書き出したすべてのデータを、新版で元の内容に復元できる。 |
| [キューの移行](Examples/Queue/Move.yuta) | 別の実装に移行しても、要素の順序が保たれる。 |
| [コマンドの認可](Examples/SignedCommand.yuta) | 検証を通った署名が本物で、署名者が許可された命令だけに署名するなら、受信側は許可された命令だけを受理する。 |

## 証明の現状

Yuta は研究開発版です。計算結果を純粋な処理で共有できる条件を [Lean 4 で証明しています](research/SharedEvaluation.lean)。言語全体の参照透過性は研究中です。

[言語ガイド](docs/language.md) · [論理核の証明](Yuta/Kernel/README.md) · [文書一覧](docs/index.md)
