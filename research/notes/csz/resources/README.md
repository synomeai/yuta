# 型・使用量・資源と実行時の権限

[総覧](../README.md) · [未解決点](../questions.md) · [本体計画](../../../../docs/plan.md)

以下の要約は各研究時点の記録。文中の「次」は当時の提案である。再現コマンドはリポジトリのルートで実行する。

## [T1〜T8](type-origins.md)

依存する保証・使用・消去・外部資源を同じ候補上で検査する条件を整理した。現行の Fits と読取りなら使用量は5類で足りるが、実行計画の区別や任意の上限比較には使えない。6種類の表現を維持する。

証明と実例　[Origins](../../../CSZ/Origins.lean)、[OriginGrades](../../../CSZ/OriginGrades.lean)、[OriginCases](../../../CSZ/OriginCases.lean)

`lake build OriginsReview`　[検算](../../../scripts/origins_finite.py)　`python3 research/scripts/origins_finite.py`

## [U1〜U8](usage-trace.md)

順序付きの使用履歴から代入行列と静的区間を導出した。検査済み部品の置換について、状態遷移と実行環境の契約の下で受理・予算・消去・資源遷移・VM の結果対応を証明した。クロージャ生成時の実読取りと静的需要は異なる。

証明と実例　[UsageTrace](../../../CSZ/UsageTrace.lean)、[UsageFlow](../../../CSZ/UsageFlow.lean)、[UsageJoint](../../../CSZ/UsageJoint.lean)、[UsageVM](../../../CSZ/UsageVM.lean)、[UsageFactor](../../../CSZ/UsageFactor.lean)、[UsageCases](../../../CSZ/UsageCases.lean)

`lake build UsageTraceReview`　[検算](../../../scripts/usage_trace_finite.py)　`python3 research/scripts/usage_trace_finite.py`

## [V1〜V8](obligations.md)

履行済みと残存の保存則、置換行列・上下限との対応、飽和後の残量復元の不可能性を証明した。VM では配分証拠付きの全命令と準備済みの帰納型分岐を扱った。

証明と実例　[Obligation](../../../CSZ/Obligation.lean)、[ObligationVM](../../../CSZ/ObligationVM.lean)

`lake build ObligationReview`　[検算](../../../scripts/obligation_finite.py)　`python3 research/scripts/obligation_finite.py`

## [W1〜W8](future.md)

線形束縛と消去を含む断片について、ソース検査・実行時の型検査・入力適合性から配分証拠と将来の呼出し保証を導いた。再利用引数では型の形だけでは足りない。

証明と実例　[Future](../../../CSZ/Future.lean)、[FuturePlan](../../../CSZ/FuturePlan.lean)、[FutureCases](../../../CSZ/FutureCases.lean)

`lake build FutureReview`　[検算](../../../scripts/future_finite.py)　`python3 research/scripts/future_finite.py`

## [X1〜X8](permissions.md)

Capture と反復上限の同値、論理側の5分類と実行側の2観測に対する最小3分類を証明した。共有の保証を残す研究用の型で W5 の反例を解消した。同じ実装に複数の公開契約が適合する。次は強化型への投影と、prepare の前後での入力ごとの権限移譲を検証する。

証明と実例　[Permission](../../../CSZ/Permission.lean)、[PermissionVM](../../../CSZ/PermissionVM.lean)、[PermissionCases](../../../CSZ/PermissionCases.lean)

`lake build PermissionReview`　[検算](../../../scripts/permission_finite.py)　`python3 research/scripts/permission_finite.py`
