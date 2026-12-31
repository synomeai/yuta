# Phase B′　受理に必要な情報と利用文脈

[Phase B](phase-b.md) で得た残余条件を使い、どの判断を再構成できるかを調べた。
局所的に使ってよい項を選び、その使用量を合算し、最後に全体の予算で閉じる。
この分け方で単一要求と同時要求を扱える。型に固有の共有根拠は依然として局所判断に必要になる。

## B′1　何を残せば保証を復元できるか

[BatchAdmission](../../research/BatchAdmission.lean) の reconstruct は、環境形成 Built と
「ある使用量 u で Factor が成立し、u が予算内」という条件から、ValidEnv、Foundation、
Ready、Schema、Admits、同じ u の `Joint` と Account、元の項と展開した項の強正規化を復元する。
逆向きには Built と Admits だけを用いる。uniqueBill は形成済み環境で同じ文脈・要求型・項の使用量が一意と示す。

これは十分な情報の一組であり、最小性は未証明。Factor 自体に型と許可条件を含む。
[cannotDropAudit](../../research/AuditTests.lean) は Admits だけでは環境監査を通らない例を、[cannotDropPolicy](../../research/AdmissionPreservationTests.lean) は Built と Account だけでは局所方針を保証できない例を示す。

## B′2　共通の出力規則

[EnvironmentAdmission](../../research/EnvironmentAdmission.lean) の `Factor` に局所条件を集約した。
Factor は使用量を外へ渡し、RequestOK はその場で予算を検査する。同時要求では全出力を加算してから一度検査する。
[OutputReview](../../research/OutputReview.lean) の single と batch が旧規則との同値を任意長の列まで保証する。
Factor の証拠の連言の括りが変わったため、直接分解する Lean コードは修正が必要になる。
型付け、`Joint`、`Account` はそれぞれ異なる保証を述べる。

## B′3　捕捉と共有

[RepeatedDemand](../../research/RepeatedDemand.lean) の arbitrary は、捕捉分 x と周囲 r の和が予算内という仮定の下で次を示す。

- すべての変数で二成分の吸収 `w + x = w` が成立する（`Reusable`）。
- x を二回、r を一回使ってもよい。
- 任意の自然数 n について、x を n 回、r を一回使ってもよい。

三条件は混合使用権 `(ω, 1)` を含めて同値になる。回数ゼロも含む。lambda_iff はこの形をラムダの許可条件に適用する。
共有の証拠が必要になるモードは、消費を伴い、自身の重みを二回計上できるものに一致する。
share_iff と triggerOnly が示すように、証拠を要求する条件を満たしても、型の正規形が Shareable とは限らない。
型付け全体を量から導く主張は行わない。

## B′4　資源代数を変える

[BudgetAlgebra](../../research/BudgetAlgebra.lean) では合成を任意の二項演算 ⊕、受理条件を述語 P とした。

| 性質 | 必要な条件または反例 |
| --- | --- |
| 残余を二段で取っても一括と等しい | 全述語について成立することと ⊕ の結合則が同値 |
| 判定を左右独立に分割できる | 両側単位元があれば P(x ⊕ y) ↔ P(x) ∧ P(y) と同値 |
| 自然数加算と空でない有限区間 | 独立分割は上限ゼロのときに限る。[0,1] では左右の 1 は単独で通るが合計は通らない |
| 任意回の反復 | 有限上限では x = 0 かつ r が予算内と同値。[0,2] で x = 1、r = 0 は三回目に失敗 |
| 残余の計算と有限識別 | 自然数の区間を引く前に上限超過を判定する。任意の自然数を指定できる完全一致要求には一律の有限試験がない |

## B′5　観測を実際の項で実現する

[ProbeTerms](../../research/ProbeTerms.lean) の exactTests は、空の大域環境、一変数の文脈、任意の局所検査済み先頭列を対象にする。
消去位置と通常位置を一つずつ持つ同じ対型で、定数だけ、通常位置だけに変数、両位置に変数、消去位置だけに変数の四通りを試す。
二つの先頭列でこの四つの合否が一致することと、任意の追加使用量に対する予算判定が一致することは同値。
restricted は最初の二つだけでは index と ghost を区別できないことを示す。

[ModeMatrixTests](../../research/ModeMatrixTests.lean) はコピー印と混合使用権を含む七種類の使用権と六種類の先頭列で計 168 回の追加判定を照合する。
[Surface の試験](../../research/tests/m1_context_probes.py) は対の代わりに Bit の二引数構築子を用い、先頭の使用がない場合を CLI で確認する。

| 引数モード | Make(Z, Z) | Make(Z, x) | Make(x, Z) |
| --- | --- | --- | --- |
| index | 可 | 否 | 否 |
| once | 否 | 可 | 否 |
| erase | 否 | 否 | 可 |
| reuse | 可 | 可 | 可 |
| ghost | 可 | 否 | 可 |

この一致は資源の合否に限る。Surface から論理核への翻訳の保存・反映や、任意の依存文脈で同じ識別力を持つかは未証明。
次は、固定した文脈と要求型で表現可能な使用量の集合を求め、異なる残余ごとに両者を区別する項が存在するかを調べる。

再検証はリポジトリ直下で `lake build Research` を実行する。
