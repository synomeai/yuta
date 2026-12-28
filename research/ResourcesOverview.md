# 型・使用量・資源と実行時の権限

[総覧](PrinciplesBoundaryOverview.md) · [未解決点](PrinciplesOpenQuestions.md) · 本体計画(`docs/plan.md`)

以下の要約は各研究時点の記録。文中の「次」は当時の提案である。再現コマンドはリポジトリのルートで実行する。

## [依存、線形性、消去、資源管理の原理](ResourcesTypeOrigins.md)

依存する保証・使用・消去・外部資源を同じ候補上で検査する条件を整理した。現行の Fits と読取りなら使用量は5類で足りるが、実行計画の区別や任意の上限比較には使えない。6種類の表現を維持する。

証明と実例　[Origins](PrinciplesOrigins.lean)、OriginGrades(`research/CSZ/OriginGrades.lean`)、OriginCases(`research/CSZ/OriginCases.lean`)

`lake build Research`　[検算](scripts/finite/origins_finite.py)　`python3 research/scripts/finite/origins_finite.py`

## [資源使用の履歴から置換と抽象解釈を導く](ResourcesUsageTrace.md)

順序付きの使用履歴から代入行列と静的区間を導出した。検査済み部品の置換について、状態遷移と実行環境の契約の下で受理・予算・消去・資源遷移・VM の結果対応を証明した。クロージャ生成時の実読取りと静的需要は異なる。

証明と実例　UsageTrace(`research/CSZ/UsageTrace.lean`)、UsageFlow(`research/CSZ/UsageFlow.lean`)、UsageJoint(`research/CSZ/UsageJoint.lean`)、UsageVM(`research/CSZ/UsageVM.lean`)、UsageFactor(`research/CSZ/UsageFactor.lean`)、UsageCases(`research/CSZ/UsageCases.lean`)

`lake build UsageTraceReview`　[検算](scripts/finite/usage_trace_finite.py)　`python3 research/scripts/finite/usage_trace_finite.py`

## [線形性は何の保存則か](ResourcesObligations.md)

履行済みと残存の保存則、置換行列・上下限との対応、飽和後の残量復元の不可能性を証明した。VM では配分証拠付きの全命令と準備済みの帰納型分岐を扱った。

証明と実例　Obligation(`research/CSZ/Obligation.lean`)、ObligationVM(`research/CSZ/ObligationVM.lean`)

`lake build ObligationReview`　[検算](scripts/finite/obligation_finite.py)　`python3 research/scripts/finite/obligation_finite.py`

## [型検査から将来の資源移譲を導く](ResourcesTransfer.md)

線形束縛と消去を含む断片について、ソース検査・実行時の型検査・入力適合性から配分証拠と将来の呼出し保証を導いた。再利用引数では型の形だけでは足りない。

証明と実例　Future(`research/CSZ/Future.lean`)、FuturePlan(`research/CSZ/FuturePlan.lean`)、FutureCases(`research/CSZ/FutureCases.lean`)

`lake build FutureReview`　[検算](scripts/finite/future_finite.py)　`python3 research/scripts/finite/future_finite.py`

## [どの操作を型・使用量・義務から導けるか](ResourcesPermissions.md)

Capture と反復上限の同値、論理側の5分類と実行側の2観測に対する最小3分類を証明した。共有の保証を残す研究用の型で W5 の反例を解消した。同じ実装に複数の公開契約が適合する。次は強化型への投影と、prepare の前後での入力ごとの権限移譲を検証する。

証明と実例　Permission(`research/CSZ/Permission.lean`)、PermissionVM(`research/CSZ/PermissionVM.lean`)、PermissionCases(`research/CSZ/PermissionCases.lean`)

`lake build PermissionReview`　[検算](scripts/finite/permission_finite.py)　`python3 research/scripts/finite/permission_finite.py`
