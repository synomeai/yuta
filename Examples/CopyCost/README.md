# ビット列のコピーにかかる手数を証明する

[仕様](Spec.yuta)はコピーの実行を `Read` と `Write` の列 `Run` で表す。
[実装](OnePass.yuta)は先頭のビットを一度読み、一度書き、残りをコピーする。
[証明](Proof.yuta)は入力の長さによらず、次の3つの法則が成り立つことをリストの帰納法で示す。

| 法則 | 長さ n の入力に対する保証 |
|---|---|
| `correct` | 書いたビット列が入力と一致する |
| `work` | 読み書きの合計が 2n 回になる |
| `space` | 書き込む出力セルが n 個になる |

ここでは `Read` と `Write` を各1手、`Write` を出力1セルと数える。実行記録自体の確保、スタック、処理系の管理領域は計測に含まない。

リポジトリのルートで次のコマンドを実行する。

```sh
d=Examples/CopyCost
.lake/build/bin/yuta "$d/Spec.yuta" "$d/OnePass.yuta" "$d/Proof.yuta"
.lake/build/bin/yuta run "$d/Spec.yuta" "$d/OnePass.yuta" "$d/Proof.yuta" -- copy 'Cons(On, Cons(Off, Nil))'
```

2ビットの例では `Read(Write(On, Read(Write(Off, Done))))` が返る。

実装の `Read(Write(b, copy(r)))` を `Read(Read(Write(b, copy(r))))` に変えると、出力とセル数は変わらないが、1ビットでも3手かかる。検査器は `work` に対して次の反例を示す。

```text
the law work is false at xs = Cons(Off, Nil)
```
