| 項目 | 判定 | 例 |
|---|---|---|
| (c) 計算の停止 | **実例あり** | [early.yuta](early.yuta) では Impl が先に計算すると後の法則と `fill` が失敗 |
| 大きな目標 | **低速化あり** | 深さ256、128回で9.3倍 |
| FN 併用 | **項に相互作用あり** | [hidden.yuta](hidden.yuta) では IR 単独で変わる項が FN 上では変わらない |
| 1 使い方 | 使用量だけの反例は見つからない | [indexed.yuta](indexed.yuta) は使用量を調べる前から動機の型が合わない |
| 2 受理の範囲 | **反例あり** | 添字、[ghost.yuta](ghost.yuta)、[erase.yuta](erase.yuta)、法則を含まない [dependent.yuta](dependent.yuta) |
| 3 警告 | **反例あり** | [silent.yuta](silent.yuta) は目標に変化がなく警告もない |
| 4 照合 | **反例は見つからない** | 生成した1,752件で検査を通ったものを再照合 |

## 先に計算すると止まる例

[early.yuta](early.yuta) の `cast(e:bit == On): V(bit)` は `rewrite e; C`。Impl が `J` を使うので目標は既に `V(On)`。main は本体を `C` にする。IR は変数 `e : On == On` の除去を残す。後の法則で `read(On,cast(e))` が止まり、`refl` では `On` に届かない。証明を穴に替えても main と FN の `fill` は `refl` を出して再検査に通り、IR と IRF は予算内に見つけられない。

[variable.yuta](variable.yuta) の引数や [opaque.yuta](opaque.yuta) の別 Spec の未実装の法則 `law ok: Z == Z;` でも同じ差。[hole.yuta](hole.yuta) は Proof に穴があり、4版とも後の法則が通らない。[dependent.yuta](dependent.yuta) は法則がなくても `V(cast(x,e))` と `V(x)` の比較で失敗する。

## 主張への反例

- [indexed.yuta](indexed.yuta) の `a,b : V(n)`、`e : a == b` に対し `a == a` を `rewrite <- e; refl` で示す。main と FN は通り、IR と IRF は使用量のエラーを出す。順向きなら4版とも通る。目標を `b == b` に替えると逆転する。[Motive.lean](Motive.lean) で `UK2.infer` の使用量検査を切っても、逆向きの動機は `V(var 7)` と `V(var 3)` で型不一致。添字を抽象化したのに自由な `a` は元の添字に属したまま。使用量だけに限定した主張1と、実際の合否を区別する必要がある。
- [ghost.yuta](ghost.yuta) の `ghost e` は `index` でも `once` でもない。IR で初めて実行時の使用として数えられ断られる。
- 逆に [erase.yuta](erase.yuta) は IR と IRF だけ通る。消える欄 `K(erase N)` の中で `erase e` を使う。表記は `once` でないが、`Mode.low` は消える使用を1回要求する。「1回必須」の意味ならこれも含まれる。
- [silent.yuta](silent.yuta) は `match f(x)` の `A` 枝で `x` を書き換えるが、目標は常に `A == A`。4版とも警告なし。`hidden` が構成子に確定した名前も拾い、変更ありを記録する。一方 `Scope.spell` は未確定の名前しか開かない。

## 4版の比較と時間

[生成試験](random_cases.py) は使用の印6種・両方向・組・関数など360件、乱数1,200件（種18630から、異なる文1,183件。資源型、添字、入れ子も含む）、名前付けとの組合せ192件。全版受理925、全版拒否603、main と FN のみ128、IR と IRF のみ60、FN と IRF のみ18、main と IR のみ18。受理した版では `Reread.everything` と各定義の核への再登録も成功。前回の `linear.yuta` は IR と IRF で通った。

全版受理のうち6件で警告位置が FN の有無だけで変化。[hidden.yuta](hidden.yuta) は `match f(x) as h` の両枝で main と IR に警告、FN と IRF は警告なし。核の本体は main と IR で異なり、FN と IRF で同一。`as h` を外すと4版とも警告なし・同じ項。

[bench.py](bench.py) で `Sⁿ(a) == Sⁿ(a)` に `e:b == b` の書き換えを k 回。各欄は main → IR の CPU ミリ秒、交互に3回ずつの中央値。

| n ＼ k | 0 | 8 | 32 | 128 |
|---|---:|---:|---:|---:|
| 16 | 11 → 10 | 10 → 11 | 9 → 17 | 14 → 48 |
| 64 | 9 → 9 | 9 → 17 | 13 → 42 | 20 → 146 |
| 256 | 16 → 16 | 18 → 48 | 26 → 145 | 55 → 508 |

n=256 で k を8、32、128と増やすと倍率は2.6、5.6、9.3。IR の0回からの増分は32、129、493 ms。目標の大きさと回数の積にほぼ比例し、指数的な伸びは見えない。

## (c) を避ける案と再現

空振り専用の項 `consumeEq(e,t)` を考える。核と照合では等式の型と `t:G` を別々に検査し、使用量は両方を足す。型の比較では `t` に投影し、実行時に必要な `e` は一度評価して消費する。動機も不要になる。変換で使用の記録を消してよい範囲と、線形性を保つ根拠が要るため、ここでは案に留める。

隣の RP・IR・IRF の実行ファイルは WB と同一だったので、3版ともソースのコピーを `.work/` で再ビルドした。main は RP、FN は隣のビルド。FN だけ字句の点の変更前なので、4版比較にはその差が出ない文を使った。NN 直下で次を実行（直列、2スレッド、57秒・RSS 2.3 GB まで）。

```sh
I=research/IdleRewrite
python3 -B research/NumberNames/build.py RP IR IRF
python3 -B "$I/common.py" "$I"/*.yuta ../SL/research/Slow/linear.yuta
for x in controls inspect_ir random_cases search bench count test_counts; do python3 -B "$I/$x.py"; done
```
