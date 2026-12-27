| 主張 | 判定 |
|---|---|
| typed | 検査中 |
| forced | 任意の known では反例あり。追加分と既知の対応が正しい場合は証明済み |
| more | 検査中 |
| answer | 反例あり。旧版からの入力の取り違え |

EVD 9c1d2721 と MN の両方で [Means の例](../Means/RESULT.md) が再現する。最初の仕様が要求し核が受理した `f(A) == A` を、A で偽と表示する。列挙の変更に由来するかを分けて調べる。

[Forced.lean](Forced.lean) の例では `r = var 0`、`i = A`、`xs = [A]` でも既存の `0 ↦ Z` を残す。任意の表での後半は証明できない。`forcedAdds` は置換結果から i に簡約できれば必ず成功し、新しい対応はどれも置換値の簡約先だと示す。`forcedComputed` は既存分にも同じ性質があれば全体に保つ。実際は空表に始まり、全添字を満たす同じ xs で順次使える。公理は指定の3つのみ。

```sh
mkdir -p .work
export LEAN_NUM_THREADS=2 LEAN_PATH="$PWD/.lake/build/lib/lean" TMPDIR="$PWD/.work"
python3 -B research/Evidence/limit.py lean -j2 -M1250 research/Evidence/Forced.lean
m=research/Means
for y in .lake/build/bin/yuta ../MN/.lake/build/bin/yuta; do
  python3 -B research/Evidence/limit.py "$y" compare "$m/a.yuta" "$m/i.yuta" "$m/eq.yuta" -- "$m/b.yuta"
done
```
