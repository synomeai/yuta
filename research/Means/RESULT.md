| 主張 | 判定 |
|---|---|
| `alike` が真なら同じ実装 | 反例あり。同名の参照先の本体が違う |
| `is false` の入力 | 反例あり。元の仕様がその入力での等式を要求する |
| `it is no Impl to try here` | 同じ計算でも警告する例あり |
| 強弱・同値そのもの | 反例未発見。有限72組で全一致 |

CMN b4d38fce。以下は EVD 直下で実行する。

```sh
mkdir -p .work
m=research/Means
y() { python3 -B research/Evidence/limit.py ../CMN/.lake/build/bin/yuta "$@"; }
y compare "$m/a.yuta" "$m/i.yuta" "$m/eq.yuta" -- "$m/b.yuta"
y "$m/a.yuta" "$m/i.yuta" "$m/eq.yuta"
y run "$m/a.yuta" "$m/i.yuta" "$m/eq.yuta" -- S.f A
y run "$m/a.yuta" "$m/i.yuta" "$m/eq.yuta" -- S.f Z
y "$m/b.yuta" "$m/ok.yuta"
y compare "$m/c.yuta" "$m/k.yuta" -- "$m/d.yuta"
y "$m/c.yuta" "$m/k.yuta"
y "$m/d.yuta" "$m/k.yuta"
y "$m/reg1.yuta" "$m/regi.yuta" "$m/eq.yuta"
for bin in ../CMN/.lake/build/bin/yuta ../MN/.lake/build/bin/yuta; do
  python3 -B research/Evidence/limit.py "$bin" compare "$m/reg1.yuta" "$m/regi.yuta" "$m/eq.yuta" -- "$m/reg2.yuta"
done
python3 -B "$m/random_test.py"
```

[a](a.yuta) の `keep` は `f(A) == A`。[i](i.yuta) の `f(x) { g }` と [eq](eq.yuta) の `refl` を核が受理し、実行も A、A。それでも [b](b.yuta) の `l(x): f(x) == x` に対し `weaker … is false at x = A` と出る。元の反例は Z。b の `g` は Z なので、読み直した定数関数は a の keep を破る。b には [恒等実装](ok.yuta) が通る。逆順でも `stronger` に同じ誤表示が付く。向きはどちらも正しい。

`Kernel.explicit` は大域参照 `S.g` を残す。`alike` は実装外のその本体を比べず、`countered` は法則名だけ合わせて再検査側の入力に差し替える。末尾に `S.g` の差は表示される。

[c](c.yuta) と [d](d.yuta) は同じ D.B の A を返す L.g と R.g。[k](k.yuta) を移しても実際に残る義務は `A == Z` だけ。名前の異なる項を区別する保守的な警告で、法則が偽な点は正しい。

**変更で表に出る例**　[reg1](reg1.yuta) と [reg2](reg2.yuta) では [regi](regi.yuta) が `g(K)` を呼び、後者だけに同名の K を持つ U を足した。型から T.K に決まるのは正しいが、g の差が残る。旧方式の MN は Z と警告、CMN は A と断定する。MN は CMN の親そのものではない。

[無作為試験](random_test.py)（種227）。2値関数全4通りから条件を満たす表を取り出し、その実装と証明を核で検査。72組の包含判定は強13、弱11、同値20、比較不能28で全一致。別の80組は両側の全入力を実行し、反例を表示した54組中13組で元の入力では等式が成立した（Spec 内2、Library 3、別 Spec 3、型引数2、相互参照型3）。さらに13組は関数が変わってもその入力では偽。数の割当を入れ替えた直接の `cv(0)` は警告が出た。

**取り込み**　CMN は保留。併置時の入力を保持し、実装が参照する定義も追って照合したい。
