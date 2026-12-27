| 主張 | 判定 |
|---|---|
| typed | 通常実行の型検査には反例あり。証明内の型検査では未発見 |
| forced | 任意の known では反例あり。追加分と既知の対応が正しい場合は証明済み |
| more | 検査中 |
| answer | 反例あり。旧版からの入力の取り違え |

[base](base.yuta) に [pick](pick.yuta) の最後の法則だけを足す。EVD は `weaker … is false at h = W(pick(A))`、fill は `needed`。MN は `undecided`、fill も不明。`pick(once x: B) { A }` は x を使わず、核が index としてのみ受理する。添字から通常の欄へそのまま移すと、[Check.lean](Check.lean) で値と法則適用の `Kernel.accepts` は共に false、`Env.constant .index` は共に true。W の欄に `index` を付けるか pick を `{ x }` にすると全て true。法則の反証には使えるため、この例で強弱が誤ったとは言えない。

EVD 9c1d2721 と MN の両方で [Means の例](../Means/RESULT.md) が再現する。最初の仕様が要求し核が受理した `f(A) == A` を、A で偽と表示する。列挙の変更に由来するかを分けて調べる。

[Forced.lean](Forced.lean) の例では `r = var 0`、`i = A`、`xs = [A]` でも既存の `0 ↦ Z` を残す。任意の表での後半は証明できない。`forcedAdds` は置換結果から i に簡約できれば必ず成功し、新しい対応はどれも置換値の簡約先だと示す。`forcedComputed` は既存分にも同じ性質があれば全体に保つ。実際は空表に始まり、全添字を満たす同じ xs で順次使える。公理は指定の3つのみ。

```sh
mkdir -p .work
export LEAN_NUM_THREADS=2 LEAN_PATH="$PWD/.lake/build/lib/lean" TMPDIR="$PWD/.work"
python3 -B research/Evidence/limit.py lean -j2 -M1250 research/Evidence/Forced.lean
d=research/Evidence
python3 -B "$d/limit.py" lean -j2 -M1250 --run "$d/Check.lean" "$d/pick.yuta"
m=research/Means
for y in .lake/build/bin/yuta ../MN/.lake/build/bin/yuta; do
  python3 -B "$d/limit.py" "$y" compare "$d/base.yuta" -- "$d/pick.yuta"
  python3 -B "$d/limit.py" "$y" fill "$d/pick.yuta"
  python3 -B research/Evidence/limit.py "$y" compare "$m/a.yuta" "$m/i.yuta" "$m/eq.yuta" -- "$m/b.yuta"
done
```
