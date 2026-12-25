# P2 前の検証　公開モデルを統合核の証明項に落とせるか

2026-12-25。**計算・個別の法則・操作列の帰納原理について成立。Model 全体を置換できるという仮説は未確立。** 研究用の入力と証明生成器だけを追加した。製品の verify、UK2 の規則、P2 は変更していない。

## 検証の基準

[Model.lean](../YutaLang/Model.lean) はモデルを Lean の定義・命題・証明に翻訳し、Lean で再検査する。今回の問いはこの受理責任を UK2 に集約できるか。対象は操作列の帰納証明で、有限状態空間を網羅探索する機能は対象外。

環境 D と実装 f に対し、要求側から型 A(D,f) を作る。証明生成器の候補 p について、通常の UK2.Request.fill と replay で p : A(D,f) を検査する。証明方法は信頼しなくてよい。一方、A が元の要求を表すことは別の義務である。誤った観測関数を A に埋め込めば、その式に対する正しい証明が通り得る。今回の成功は UK2 の項の検査結果であり、Lean の Prop と UK2 の型との意味保存定理ではない。

## 実験結果

| Model の記法・操作 | 既存の構成 | 確認範囲 |
|---|---|---|
| number, zeroN, oneN, plus | 帰納族 N と構造再帰 | 型検査、加算を含む開いた式の証明 |
| listOf, nilList, singleton, cons, cat, size | 空列と先頭追加、依存消去 | 共有可能な自然数列と線形 Page 列の具体化。要素型全体の多相性は未証明 |
| less, choose | 再帰による比較、Bit の消去、真のときだけ証拠のある Holds | 比較値と証拠を区別。加算・比較・最小値の計算は 0〜4 の 25 組でも照合 |
| pairOf, pair, leftOf, rightOf | Σ と split | 共有可能な対で射影。線形な残りを勝手に捨てられない |
| same, both, implies, existsOf | 等式族とその消去、Σ、Π、添字付き Σ | 明示的な証人を伴う構成。前提の使用条件を指定する必要がある |
| matchOn, field, induct | 分岐の型を obligations で求め、derive と依存消去を利用 | 具体的な観測と帰納法。任意の入れ子パターンの翻訳は未実装 |
| truth, arith, useArith | 小さい証拠型、等式の移送と帰納法を試験 | Prop 全体の翻訳、一般算術の証明生成は未達 |

[Operations.lean](../research/UKModel/Operations.lean) では以下の自由変数をすべて束縛した証明項が通る。右辺の不等式は Holds を通して読む。

- size(cat(xs,ys)) = plus(size(xs),size(ys))
- size(xs) = 0 → xs = []。emptyBySize は長さの等式を「0 なら空列、それ以外なら xs」に沿って移送する。
- used + S(remaining) = bound → used < bound。空きの証人を与える方式で、任意の算術式の決定手続きは仮定しない。

[Replay.lean](../research/UKModel/Replay.lean) は UK35.Bridge で [Ring.yuta](../Examples/B63/Ring.yuta) の init を実際に取り込み、全容量で初期状態の形を証明する。さらに [FIFO.yuta](../Examples/P1/FIFO.yuta) の initial の引数と式を読み、等式を一度消去して履歴が空かつ観測が空列と空履歴の対だと示す。初期状態の参照式、コンストラクタ位置、items、events、observe、証明手順は実験用の手書き対応である。特に [Proof.yuta](../Examples/P1/Proof.yuta) の定義と証明を自動翻訳していない。七つのフィールドの位置はこの例に残る。核に配置の規則は加えていない。

別の [Tree.yuta](../Examples/B64/Tree.yuta) でも、全ての木 t について copy(t) = Done(t) を確認。二つの帰納仮定を等式消去で合成する。葉の値を等式の添字で参照するだけでは線形使用を満たさない。Item の各値を場合分けして消費すると通る。

## 操作列について何が残るか

[Trace.lean](../research/UKModel/Trace.lean) は Ops の data と参照された列挙型の shape を読み、任意の小さい述語 M について以下を一つの UK2 項にする。式では使用量の注釈を省略した。

~~~text
M(start)
→ (∀ p, M(p) → ∀ x, M(enqueue(p,x)))
→ (∀ p, M(p) → M(dequeue(p)))
→ ∀ p, M(p)
~~~

初期証拠は線形、各ステップは再利用可能。単項の skip を追加しても生成できる。二つの過去を合流させる操作では初期証拠を複製できず失敗する。これは選んだ使用条件の限界である。対象は直接再帰と単一の列挙型に限る。生成したのは条件付きの原理で、実際の Rel が各操作で保存される証拠は必要なまま。history、resources、latePut、lateGet は従来の経路に残る。

## 単純な一括翻訳が失敗する理由

- Lean の含意で捨てられた前提を一律に線形 Π にすると定数証明を拒否する。共有可能性を検査したデータと、物理資源に関する証拠を区別する。論理観測として許す参照も実行時の消費には数えられない。
- 現行の消去の動機は小さい型を返す。Bit の分岐結果として型そのものを返す直接の符号化と、宇宙を等式族の添字にする試みは型不一致になる。別の符号化の不可能性までは示していない。まず Rel を状態とモデルを添字に持つ帰納族として表す案を試す。
- 同じ定理でも等式の左右を交換すると既存の証明項はそのまま使えない。候補の失敗は仕様の偽を意味しない。未知の記号・生成不能・型不一致は区別して記録する。

## 再現と次の判定

~~~sh
lake build UKModelReview
lake env lean -DwarningAsError=true Tests/UKModel.lean
.lake/build/bin/yuta verify Examples/P1/FIFO.yuta Examples/B63/Ring.yuta Examples/P1/Proof.yuta
~~~

[Tests/UKModel.lean](../Tests/UKModel.lean) は誤った容量更新と左右交換をまず実装として受理した上で法則の不一致を確認する。初期履歴を Saved(Nil) に変えた要求、未知の記号、分岐欠落、不正な証人も拒否する。最後の verify は従来の P1 経路の対照試験である。

次は initial の手書き対応を、検査済み宣言と公開側の観測契約から生成する。フィールド順・観測定義・仕様を独立に変更し、同じ要求を検査したかを照合する。その後、保存補題を構成し、上の帰納原理に適用する。両経路の成功だけでは翻訳の正しさは示せない。各構文の意味保存と、実装から VM 観測までの対応を確認するまで、製品の受理経路を切り替えない。
