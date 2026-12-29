# 計算量を仕様に書く

[English](README.md)

ビット列をコピーする関数について、結果の正しさに加えて、計算量とメモリ使用量も証明する例です。仕様、実装、証明を分けて書きます。

まず `Spec` に、結果の正しさ、読み書きの回数、出力セルの数を法則（`law`）として書きます。

```text
Spec CopyCost {
  // ... データ型と、関数 output、steps、cells、length、twice

  fn copy(xs: Bits): Run;    // Run は Read と Write の列

  law correct(xs: Bits): output(copy(xs)) == xs;
  law work(xs: Bits): steps(copy(xs)) == twice(length(xs));
  law space(xs: Bits): cells(copy(xs)) == length(xs);
}
```

次に、実装を `Impl` に、リストについての帰納法による証明を `Proof` に書きます。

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

実装が仕様を破ると、Yuta は受理しません。たとえば各ビットを 2 回読む実装に変えると、コピーの結果は正しいままでも、回数の法則に反するので、反例を示します。

```text
the law work is false at xs = Cons(Off, Nil)
```

全文：[Spec](Spec.yuta) · [Impl](OnePass.yuta) · [Proof](Proof.yuta)

計算量とメモリは、`Spec` で決めた単位で数えます。`Read` と `Write` がそれぞれ 1 手、`Write` 1 回が出力 1 セルです。スタックや実行系の管理領域は数えません。
