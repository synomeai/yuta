**Spec だけで混用できるため、添字案は採用しない。** `Examples/Allocator/` は変更していない。以下は `identity/` の試作。

組を直接開く `cases/CrossHeap.yuta` は `Key(id, …)` と `Key(j, …)` の不一致で拒否される。一方、`Project.fresh(c)` の返り値は毎回 `State(name(init(c)))` と同じ型になる。同容量なら実装を知らずに `refl` で添字が一致する。異なる容量での一致は Spec からは得られないが、両実装が全容量に同じ `One` を返しても全法則が通る。

**実行結果**　`mixed` は容量1の A と B を確保し、A の札で B に 7 を書いて、B の札で読み返す。FirstFit、Last ともに `Seen(7)`。破れるのは「B の持ち主だけが B を変更できる」という期待で、以下の法則に反しない。

|法則|混用しても成り立つこと|保証しないこと|
|---|---|---|
|`starts`|指定容量の全セルが空き|呼び出しごとの Id の新しさ|
|`allocates`|渡した状態で連続した空きがある時だけ成功し、確保範囲をゼロ初期化する|別の状態で発行した札との区別|
|`reads`|渡した状態の模型から指定位置の値を返す|札の発行元か、生存中の塊かの確認|
|`writes`|渡した状態に模型の `update` を適用する|他のヒープの札による上書きの拒否|
|`frees`|渡した状態に模型の `release` を適用する|他のヒープの札による解放の拒否|

各操作は対象の `Holds` を前提とする。非重複・書込分離などの導出済みの法則も、同じ模型での `Live` や先頭番地の相違などの前提があれば有効。札だけではその前提を導けない。今回の両方の先頭は 0 なので `isolated` は適用できない。

**型で区別するには**　`Bundle.yuta` では Id と状態を一つの線形な `type Package` に入れ、`Pack(h,s)` で一緒に開いた。同じ変数を二度開く `cases/Twice.yuta` は拒否されたが、`start(1)` を別々に評価する `bundled` は両実装で `Seen(7)`。今の `type` は一つの値の使用回数を制限するだけで、取り出した状態の型を同じ式で再現できる。区別には、例えば開くたびにスコープ固有の新しい型名を導入し、その名前を共通の式に戻せない仕組みが要る。

```sh
i=research/scripts/world-allocator/identity
y() { python3 research/scripts/world-allocator/y.py "$@"; }
for impl in FirstFit Last; do
  for call in mixed bundled; do
    y run $i/{Spec,Project,Mixed,Bundle}.yuta $i/$impl.yuta -- "$call"
  done
done
y $i/Spec.yuta $i/cases/CrossHeap.yuta                 # 拒否
y $i/{Spec,Project,Mixed,Bundle}.yuta $i/cases/Twice.yuta  # 拒否
```

従来の利用側も検査済み。demo は順に `Seen(0, 7)` と `Seen(3, 7)`、fragmented はともに `Merged(1, 9, 5)`。
