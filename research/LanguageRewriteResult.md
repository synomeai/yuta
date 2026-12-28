| 項目 | 判定 | 例 |
|---|---|---|
| (c) 計算の停止 | **実例あり** | [early.yuta](scripts/language-rewrite/early.yuta) では Impl が先に計算すると後の法則と `fill` が失敗 |
| 大きな目標 | **低速化あり** | 深さ256、128回で9.3倍 |
| FN 併用 | **合否・項に相互作用あり** | [combined.yuta](scripts/language-rewrite/combined.yuta) はどちらの修正でも同じ拒否が消える |
| 1 使い方 | 使用量だけの反例は見つからない | [indexed.yuta](scripts/language-rewrite/indexed.yuta) は使用量を調べる前から動機の型が合わない |
| 2 受理の範囲 | **反例あり** | 添字、[ghost.yuta](scripts/language-rewrite/ghost.yuta)、[erase.yuta](scripts/language-rewrite/erase.yuta)、法則を含まない [dependent.yuta](scripts/language-rewrite/dependent.yuta) |
| 3 警告 | **反例あり** | [silent.yuta](scripts/language-rewrite/silent.yuta) は目標に変化がなく警告もない |
| 4 照合 | **反例は見つからない** | 生成した1,752件で検査を通ったものを再照合 |

## 先に計算すると止まる例

[early.yuta](scripts/language-rewrite/early.yuta) の `cast(e:bit == On): V(bit)` は `rewrite e; C`。Impl が `J` を使うので目標は既に `V(On)`。main は本体を `C` にする。IR は変数 `e : On == On` の除去を残す。後の法則で `read(On,cast(e))` が止まり、`refl` では `On` に届かない。証明を穴に替えても main と FN の `fill` は `refl` を出して再検査に通り、IR と IRF は予算内に見つけられない。

[引数の等式](scripts/language-rewrite/variable.yuta) と [別 Spec の法則](scripts/language-rewrite/opaque.yuta) も同じ。[Proof の穴](scripts/language-rewrite/hole.yuta) は main と FN が `refl` で埋めて再検査も成功。IR と IRF は穴を埋めても Library から証明が見えず、後の法則で失敗する。[dependent.yuta](scripts/language-rewrite/dependent.yuta) は法則がなくても `V(cast(x,e))` と `V(x)` の比較で失敗する。

## 主張への反例

- [indexed.yuta](scripts/language-rewrite/indexed.yuta) の `a,b : V(n)`、`e : a == b`、目標 `a == a` では IR と IRF だけが `rewrite <- e; refl` を使用量エラーで断る。順向きなら全版通る。`b == b` では向きが逆転。[LanguageRewriteMotive.lean](LanguageRewriteMotive.lean) で `UK2.infer` の使用量検査を切っても、逆向きの動機は `V(var 7)` と `V(var 3)` で型不一致。添字を抽象化したのに自由な `a` は元の添字に属したまま。よって主張1を全体の合否には広げられない。
- [ghost.yuta](scripts/language-rewrite/ghost.yuta) の `ghost e` は `index` でも `once` でもない。IR で初めて実行時の使用として数えられ断られる。
- 逆に [erase.yuta](scripts/language-rewrite/erase.yuta) は IR と IRF だけ通る。消える欄 `K(erase N)` の中で `erase e` を使う。表記は `once` でないが、`Mode.low` は消える使用を1回要求する。「1回必須」の意味ならこれも含まれる。
- [silent.yuta](scripts/language-rewrite/silent.yuta) は `match f(x)` の `A` 枝で `x` を書き換えるが、目標は常に `A == A`。4版とも警告なし。目標を `D == D` にすると4版とも警告する。`hidden` が構成子に確定した名前も拾い、変更ありを記録する。一方 `Scope.spell` は未確定の名前しか開かない。

IR の Examples は `rewrite` のある32ファイル（コメント外361か所）を組合せ29通りで検査し、空振りの警告は0。交換の Move も内部記録5か所中0。Tests の CLI 4試験はすべて成功。受理例の警告は `one_limits` の7例9か所。意図した拒否例では延べ14件（`one_limits` 2、`one` 8、`spec_parts` 4、`search` 0）。構文だけの試験や照合用の差し替え文は除外した。上の警告漏れがあるため意味上の空振りの総数は未確定。

## 4版の比較と時間

[生成試験](scripts/language-rewrite/random_cases.py) は使用の印6種・両方向・組・関数など360件、乱数1,200件（種18630から、異なる文1,183件。資源型、添字、入れ子も含む）、名前付けとの組合せ192件。全版受理925、全版拒否603、main と FN のみ128、IR と IRF のみ60、FN と IRF のみ18、main と IR のみ18。受理した版では `Reread.everything` と各定義の核への再登録も成功。前回の `linear.yuta` は IR と IRF で通った。通常の探索では `S(a) == S(b)` に4版とも `rewrite e; refl` を出力し再検査も通った。

全版受理のうち6件で警告の有無が FN の有無だけで変化。[hidden.yuta](scripts/language-rewrite/hidden.yuta) は `match f(x) as h` の両枝で main と IR に警告、FN と IRF は警告なし。核の本体は main と IR で異なり、FN と IRF で同一。`as h` を外すと4版とも警告なし・同じ項。

[combined.yuta](scripts/language-rewrite/combined.yuta) は枝を `_` にまとめ、法則を `fn call` から呼ぶ。`once e` では main だけが `go` の使用を数えられず、法則からしか呼べないと断る。IR は空振りでも `e` を残し、FN と IRF は書き換えが効く。`ghost e` に替えると逆に main だけが通る。併用だけに固有の合否差は見つからない。

[bench.py](scripts/language-rewrite/bench.py) で `Sⁿ(a) == Sⁿ(a)` に `e:b == b` の書き換えを k 回。各欄は main → IR の CPU ミリ秒、交互に3回ずつの中央値。

| n ＼ k | 0 | 8 | 32 | 128 |
|---|---:|---:|---:|---:|
| 16 | 11 → 10 | 10 → 11 | 9 → 17 | 14 → 48 |
| 64 | 9 → 9 | 9 → 17 | 13 → 42 | 20 → 146 |
| 256 | 16 → 16 | 18 → 48 | 26 → 145 | 55 → 508 |

n=256 で k を8、32、128と増やすと倍率は2.6、5.6、9.3。IR の0回からの増分は32、129、493 ms。目標の大きさと回数の積にほぼ比例し、指数的な伸びは見えない。

## (c) を避ける案と再現

空振り専用の項 `consumeEq(e,t)` を設け、核と照合で等式と `t:G` を検査し使用量を足す。型比較では `t` に進み、実行時に必要な `e` は一度評価して消費する。線形性を保てるかは別途検証が必要。

隣の RP・IR・IRF の実行ファイルは WB と同一だったので、3版ともソースのコピーを `.work/` で再ビルドした。main は RP、FN は隣のビルド。FN だけ字句の点の変更前なので、4版比較にはその差が出ない文を使った。NN 直下で次を実行（直列、2スレッド、57秒・RSS 2.3 GB まで）。

```sh
I=research/scripts/language-rewrite
python3 -B research/scripts/language-numbers/build.py RP IR IRF
python3 -B "$I/common.py" "$I"/*.yuta ../SL/research/Slow/linear.yuta
sed 's/once e/ghost e/' "$I/combined.yuta" >.work/ghost-call.yuta
sed 's/?p/refl/' "$I/hole.yuta" >.work/filled.yuta
python3 -B "$I/common.py" .work/ghost-call.yuta .work/filled.yuta
for x in controls inspect_ir random_cases search bench count test_counts; do python3 -B "$I/$x.py"; done
```
