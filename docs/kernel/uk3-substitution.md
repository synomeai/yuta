# UK3　全構文の置換とι簡約の型保存

> この文書で使うコマンド(`yuta-old`、`yuta-gen`)とファイルの一部は、以前の構文と一緒に 2026-12-25 に外した。タグ `archive/yuta-old` で読める。[外したものと代わり](../history/removed-commands.md)

## 結論

型が合う任意の置換は型付けを保存する。資源については、使用量の配分も契約に合う置換を使う。二つの線形変数を同じ変数に置き換えると、各変数の型は正しくても、合計で二回の使用になる。置換後に常に検査器を同じ予算で走らせられるという主張も成立しない。

| 問い | Lean の定理 | 保証 |
|---|---|---|
| 変数の型を守る置換で型が保たれるか | [substitution](../../Yuta/Kernel/SignatureTransport.lean)、[checkedSubstitution](../../Yuta/Kernel/Signature.lean) | 整合する宣言表に相対的な Judges の全導出。Request.check の成功から必要な宣言表の条件も導く |
| 資源制約も保存されるか | [preservation](../../research/BudgetEndpoints.lean) | 受理された項と許容置換から、置換後の型付け、使用量の導出、全位置での予算適合を導く |
| ι簡約後も同じ型か | [iotaPreservation](../../Yuta/Kernel/Signature.lean) | 元の Request.check が成功し、elim の一段の step が結果を返せば、その結果に元の要求型の導出がある。簡約後の再検査を仮定しない |

## 型付けと置換

置換 σ は各局所変数に任意の開いた項を割り当てる。Maps は各変数の像が、元の型にも同じ置換を施した型を持つことを要求する。大域参照は同じ宣言表に残す。

$$
\Gamma\vdash t:A,\qquad \Delta\vdash\sigma:\Gamma
\quad\Longrightarrow\quad
\Delta\vdash t[\sigma]:A[\sigma].
$$

[Action](../../Yuta/Kernel/SubstitutionAction.lean) では束縛をまたぐ置換、同時置換の合成、対を開く操作との可換性を証明した。変数から変数への置換で弱化を先に証明し、それを開いた項を含む置換に使う。関数、対、帰納族は同じ引数列の関係 Inst を使う。

[Judgment](../../Yuta/Kernel/Judgment.lean) の型変換の定義を変更した。以前は、予算付き正規化で型の形を取り出すことを型付け規則の前提にしていた。置換後に新しい簡約箇所が生じると、同じ形を再度正規化して取り出せるとは限らない。そこで `Join` を型変換の前提とし、代入による保存を `Join.runBoth`、適用の合同を `Join.app` から得る。[Inversion](../../Yuta/Kernel/Inversion.lean) の `Judges.iff_shape` は、末尾の変換を一つにまとめても、各構文の導出に必要な前提が残ることを示す。

## 型付けと資源使用の違い

元の需要を u とする。M の各列は元の変数の置換先の使用量を表す。大域位置については局所文脈の長さの変化だけを反映する。各成分では 0、1、many の飽和演算を使う。

$$
v=M u,\qquad
\operatorname{low}(\Delta)\le M\operatorname{low}(\Gamma),\qquad
M\operatorname{high}(\Gamma)\le\operatorname{high}(\Delta).
$$

- [Spending](../../Yuta/Kernel/Spending.lean) の counts は実際の推論成功から Spends を構成する。引数列、変数を閉じる際の使用回数、複数回呼べる関数の捕捉、再帰分岐の需要を含む。
- [Linear](../../Yuta/Kernel/Linear.lean) と [Conservation](../../Yuta/Kernel/Conservation.lean) は各構文で需要を移す。再帰分岐では各成分の 0 と 1 が厳密に保存される。many は上限のため、置換先でより小さい計画が存在してもよい。
- [BudgetEndpoints](../../research/BudgetEndpoints.lean) の Endpoints.budget と necessary により、上の二つの不等式は全ての予算内の需要を予算内に移すための必要十分条件である。特定の一項だけならより弱い条件で足りる場合がある。上限から捕捉条件の保存も導く。
- [EnvironmentTests](../../research/EnvironmentTests.lean) の aliasTyped と aliasOverBudget は、型が合っても線形な対象を二重に使う例を示す。sharedMerge は同じ行列で対象を共有可能に変えた例。実行試験では変数の交換、二重使用の拒否、自由変数を含むι簡約も確認する。

ここでの v は置換後に成立する使用量の一つである。検査器が再推論した最小の需要と常に等しいとは主張しない。

## ι簡約

[Check](../../Yuta/Kernel/Environment.lean) で分岐の文脈を作る処理を grow に分けた。宣言の添字、格納欄、動機の型、大域の型について、許された文脈の外を参照しないことを監査する。外部から渡された環境のキャッシュも再検査する。

1. [Spine](../../Yuta/Kernel/Spine.lean) の argumentsGrow が、欄の型を先行する値で具体化し、選択された直接再帰欄には元の値と帰納仮説を順に渡す。任意の長さの欄列と再帰マスクを扱う。
2. applyArm が分岐関数に実際の引数列を適用し、要求された動機の型を導く。
3. [Subject](../../Yuta/Kernel/Spine.lean) が step の選択した分岐を取り出し、構築子の添字と正規化した添字の違いを解消する。宣言のスコープ条件を監査から導くことで、公開定理の前提を検査成功と一段の簡約に絞る。

## 残る境界

型保存は今回、検査済みの elim の先頭ι簡約について示した。その後の多段簡約の型保存、ι簡約前後の需要の比較、早期消去の観測一致は[次の検証](uk3-reduction.md)を参照。

論理核の証明に個別のデータ型名を使っていない。周辺には [identityProof](../../research/IdentityPreservation.lean) の定数・単項再帰限定、Rows 変換(`research/UK2/Bridge.lean`) の線形欄固定、[状態遷移](../../research/TermSimulation.lean) の三つの証明義務が残る。生成器の一般化と検査器の保証は別々に確認する。

## 再現

リポジトリ直下で `lake build Research` を実行する。UK2、Yuta.Term.5、UK3 の各対象を検査し、追加定理の公理依存を出力する。
