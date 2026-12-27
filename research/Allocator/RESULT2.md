**抜け道あり。採用不可。** 元の Spec は変更しない。identity/ で試作。

Mini の同容量2回の初期化は、let と match で直接開くと Key(h) と Key(j) が合わない。しかし Split は Spec だけを使い、状態を State(name(init(c))) として取り出せる。異なる呼び出しでも同じ式になり、混用できる。

```sh
i=research/Allocator/identity
y() { python3 research/Allocator/y.py "$@"; }
y $i/{Mini,Split}.yuta
y run $i/{Mini,Constant,Split}.yuta -- cross 1  # Done
```
添字付きの Spec、Laws、Client は FirstFit と Last の双方で合格。全ヒープに同じ One を返しても全操作の法則が通る。demo は順に Seen(0, 7) と Seen(3, 7)、fragmented はともに Merged(1, 9, 5)。混用時の観測結果を検査中。
