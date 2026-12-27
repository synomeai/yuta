| 主張 | 判定 |
|---|---|
| `alike` が真なら同じ実装 | 反例あり。同名の参照先の本体が違う |
| `is false` の入力 | 反例あり。元の仕様がその入力での等式を要求する |
| `it is no Impl to try here` | 同じ計算でも警告する例あり |
| 強弱・同値そのもの | ここまで反例なし |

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
```

[a](a.yuta) の `keep` は `f(A) == A`。[i](i.yuta) の `f(x) { g }` と [eq](eq.yuta) の `refl` を核が受理し、実行も A、A。それでも [b](b.yuta) の `l(x): f(x) == x` に対し `weaker … is false at x = A` と出る。元の反例は Z。b の `g` は Z なので、読み直した定数関数は a の keep を破る。b には [恒等実装](ok.yuta) が通る。逆順でも `stronger` に同じ誤表示が付く。向きはどちらも正しい。

`Kernel.explicit` は大域参照 `S.g` を残す。`alike` は実装外のその本体を比べず、`countered` は法則名だけ合わせて再検査側の入力に差し替える。末尾に `S.g` の差は表示される。

[c](c.yuta) と [d](d.yuta) は同じ D.B の A を返す L.g と R.g。[k](k.yuta) を移しても実際に残る義務は `A == Z` だけ。名前の異なる項を区別する保守的な警告で、法則が偽な点は正しい。

**取り込み**　CMN は保留。併置時の入力を保持し、実装が参照する定義も追って照合したい。
