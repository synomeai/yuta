|対象|書けたもの・証明できたこと|残り|
|---|---|---|
|Spec|任意の有限容量。線形な State と Key、範囲付き Offset。二重解放・解放後の読み・範囲外を型で拒否|別の init との札の混用は通る|
|Laws|範囲・容量不変・非重複、他の塊の保存、読戻し、再利用、失敗の必要十分条件|未証明の `?` なし|
|反例探索|証明前に独立な区間列で345状態。誤り4種を検出。常時失敗と記憶なしは後に yuta でも排除|探索は容量0〜4、値0/1|
|FirstFit / Last|同じ Spec の全操作を証明。両方で断片化と併合を実行確認|なし|
|Client|任意の深さ・回数の確保と解放で全体を復元。正容量なら初めに書いた値を最後に読める|対象は入れ子と連結。失敗時はその本体を飛ばす|

`Holds(s,m)` は状態が有限なセル列を表すという一つの関係。番地は0始まり、要求 n の実長は n+1。空き以外の各セルに先頭・n・値を記録し、全オフセットが同じ塊を指すことを `Live` とした。共通の番地があれば先頭も長さも一致する。`Step` は連続した空きがどこにもない時だけ失敗を許す。解放後は元の区間も候補に戻る。再確保の番地は自由。

FirstFit は使用セルの手前の空き長を並べ、最初に入る区間を選ぶ。更新時に展開して詰め直し、隣の空きを併合する。Last は平坦な列で最大の開始番地を選ぶ。通常の buddy は容量4の中央2セルだけ空くと長さ2を整列できない。採用するなら配置の条件を別仕様に分ける必要がある。

探索は確保1627、解放716、書込2088件。常時失敗と常時0読みは容量1、他の塊まで上書きする誤りは容量2、空き総数による判定は容量3の中央だけ使用中に破綻。`notAlwaysFull` と `remembers` は初回拒否が不可能なこと、同じ札で0と1を書いた後の状態が異なることを示す。

## 検査と実行
main 3636a847。下記の y はビルド済み `.lake/build/bin/yuta` を macOS 上で逐次実行する。LEAN_NUM_THREADS=2、90秒、RSS 2 GiB を監視。
```sh
a=Examples/Allocator
r=research/scripts/world-allocator
y() { python3 "$r/y.py" "$@"; }
python3 $r/explore.py
y $a/Spec.yuta
y run $a/Spec.yuta -- fits 'Next(Free,End)' 0 0  # Yes
y run $a/Spec.yuta -- fits 'Next(Free,Next(Mark(1,0,0),Next(Free,End)))' 0 1  # No
y run $a/Spec.yuta -- update 'Next(Mark(0,0,0),End)' 0 0 'First(0)' 1
y $a/{Spec,Laws,Client}.yuta  # 実装を伏せて検査
for impl in FirstFit Last; do
  y $a/{Spec,Laws,Client}.yuta $a/$impl.yuta
  y run $a/{Spec,Laws,Client}.yuta $a/$impl.yuta -- demo 4 'Then(Scope(1,Scope(0,Stop)),Scope(3,Stop))' 7
  y run $a/Spec.yuta $a/$impl.yuta $r/Trace.yuta -- fragmented
done
y run $a/{Spec,Last}.yuta $r/cases/CrossHeap.yuta -- mixed  # Done
# 各々拒否される
for f in DoubleFree UseAfterFree OutOfBounds; do y $a/Spec.yuta $r/cases/$f.yuta; done
for f in Impossible Discard DirectMatch IndexedRewrite; do y $r/cases/$f.yuta; done
```
demo は順に `Seen(0, 7)` と `Seen(3, 7)`。fragmented はともに `Merged(1, 9, 5)`。両端解放後の長さ2を拒否し、中央の番地1から9を読んだ。中央も解放後、長さ3を確保し末尾に5を書いて読んだ。

## 困った例と要望
最小例は `cases/`。削減数は現行コードで省けると見込む分岐の数。

|削減|例と要望|
|---:|---|
|19枝|Impossible。仮定を各枝で簡約し矛盾する枝を省きたい。Laws の空の match は e が8、ok が10、FirstFit の small が1。|
|6か所|Discard。`let _ = finish(t)` で t が未使用になる。線形引数を消費できれば、Done の場合分けと補題を Laws と Client で計5、Trace で1省ける。|
|0|DirectMatch。添字付きの返り値を直接 match すると札が未使用扱いになる。Trace では関数に渡してから開いた。|
|0|IndexedRewrite。線形な引数を取る関数で等しい資源の置換が型不一致になる。Client では長さを変数のまま証明し、最後に0を代入した。|
|0|CrossHeap は通る。札の線形性が保証するのは同じ札の再使用禁止まで。別のヒープとの混用も防ぐには init ごとに新しい型の識別子がほしい。|
