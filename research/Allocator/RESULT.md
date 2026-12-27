|項目|書けたもの・証明|残り|
|---|---|---|
|仕様|任意の有限容量、線形の状態・札、Holds と Step。誤用2件を型で拒否|なし|
|Laws|範囲・容量不変・非重複、確保/解放/書込時の他区間保存、読戻し・分離、再利用と成功の保証|なし|
|反例探索|345状態を調査、誤り4種に反例。常時失敗と記憶なしは notAlwaysFull と remembers でも排除|なし|
|実装|FirstFit と Last の全操作を証明。容量4・長さ2の先頭は0と2|なし|
|Client|任意の入れ子と連結で全体を復元する restored、正容量で初めに書いた値を最後に読む sentinel|なし|

番地は0始まり、引数 n は長さ−1。各セルは空きか、先頭番地・長さ−1・値を持つ。Holds でこの像を操作ごとに引き継ぐ。連続した空きがなければ失敗。空き総量だけでは容量3で中央のみ使用中に長さ2を誤受理する。整列を要求する buddy も容量4の中央2セルだけ空くと誤拒否するので、同じ仕様で圧縮した空き列と逆順探索を使う。

証明前に独立な区間列で容量0〜4、値0/1を全列挙。確保1627、解放716、書込2088件。常時失敗は空の容量1、常時0読みはそこで1を書いた直後、全域上書きは容量2の別々の1セルで破綻する。

## 検査
main 3636a847。y.py は LEAN_NUM_THREADS=2、90秒、RSS 2 GiB 監視、逐次実行。
```sh
a=Examples/Allocator
r=research/Allocator
y() { python3 "$r/y.py" "$@"; }
y $a/Spec.yuta
y $a/{Spec,Laws,Last}.yuta
y $a/{Spec,Laws,FirstFit}.yuta
for impl in FirstFit Last; do y run $a/Spec.yuta $a/$impl.yuta -- alloc "init(4)" 1; done
python3 $r/explore.py
y $a/{Spec,Laws,Client}.yuta
for impl in FirstFit Last; do
  y run $a/{Spec,Laws,Client}.yuta $a/$impl.yuta -- demo 4 "Then(Scope(1,Scope(0,Stop)),Scope(3,Stop))" 7
done  # Seen(0, 7), Seen(3, 7)
y run $a/Spec.yuta -- fits 'Next(Free,End)' 0 0
y run $a/Spec.yuta -- fits 'Next(Free,Next(Mark(1,0,0),Next(Free,End)))' 0 1
y run $a/Spec.yuta -- update 'Next(Mark(0,0,0),End)' 0 0 'First(0)' 1
# 以下は拒否を確認
y $a/Spec.yuta $r/cases/DoubleFree.yuta
y $a/Spec.yuta $r/cases/UseAfterFree.yuta
```

## 制約と要望
札は同一ヒープで使う。別の init との混用を防ぐ生成的な識別子はない。
