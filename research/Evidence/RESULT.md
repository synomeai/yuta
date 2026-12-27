| 主張 | 判定 |
|---|---|
| typed | 検査中 |
| forced | 任意の known では反例あり。呼出し側の不変条件を検査中 |
| more | 検査中 |
| answer | 反例あり。旧版からの入力の取り違え |

EVD 9c1d2721 と MN の両方で [Means の例](../Means/RESULT.md) が再現する。最初の仕様が要求し核が受理した `f(A) == A` を、A で偽と表示する。列挙の変更に由来するかを分けて調べる。

```sh
m=research/Means
for y in .lake/build/bin/yuta ../MN/.lake/build/bin/yuta; do
  python3 -B research/Evidence/limit.py "$y" compare "$m/a.yuta" "$m/i.yuta" "$m/eq.yuta" -- "$m/b.yuta"
done
```
