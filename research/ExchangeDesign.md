# 構成・分業・変更と増分検証

[総覧](PrinciplesBoundaryOverview.md) · [未解決点](PrinciplesOpenQuestions.md) · 本体計画(`docs/plan.md`)

以下の要約は各研究時点の記録。文中の「次」は当時の提案である。再現コマンドはリポジトリのルートで実行する。

## [CS1〜CS8](../docs/design/construction-spec.md)

構成から書く仕様と振る舞いから書く仕様を同じ実装に課す条件を検証した。B2 の核は変更しない。結合時に公開する構成条件を選び、実行時の操作を要求する場合は観測の証拠を別途検査する方針を提案する。

証明と実例　ConstructionSpec(`research/ConstructionSpec.lean`)、ConstructionCases(`research/ConstructionCases.lean`)

`lake build ConstructionReview`　[検算](scripts/finite/construction_finite.py)　`python3 research/scripts/finite/construction_finite.py`

## [CS9〜CS16](../docs/design/requirements.md)

要求列の段階的な充足と二部品の法則を独立に検査できる条件を証明した。公開情報だけで完結しない法則は、選んだ実装を参照する結合時の義務として残す。現行の三欄の Codec で確認した範囲と、Lean 上の一般化を区別する。

証明と実例　Requirement(`research/Requirement.lean`)、RequirementLaws(`research/RequirementLaws.lean`)、RequirementCases(`research/RequirementCases.lean`)

`lake build RequirementReview`　[検算](scripts/finite/requirement_finite.py)　`python3 research/scripts/finite/requirement_finite.py`

## [交換してから実行すると、構成の何が分かるか](ExchangeDesignIntervention.md)

交換と実行を混ぜた観測から構成条件を判定できる範囲を証明した。独立検査を局所の交換試験で代用する場合は、合法な変更経路の連結性も確認する。操作から復元できない由来は結合記録に残す。

証明と実例　Intervention(`research/CSZ/Intervention.lean`)、InterventionCases(`research/CSZ/InterventionCases.lean`)

`lake build InterventionReview`　[検算](scripts/finite/intervention_finite.py)　`python3 research/scripts/finite/intervention_finite.py`

## [許される変更と保証から部品を導く](ExchangeDesignChanges.md)

独立に更新できる境界、許可を局所で決められる境界、保証の判定まで閉じる境界を区別した。旧版で保存した値を新版で読む試験では、各版内の往復証明に加えて版間の互換性が必要だった。

証明と実例　[Boundary](ExchangeDesignBoundary.lean)、BoundaryCases(`research/CSZ/BoundaryCases.lean`)

`lake build Research`　[検算](scripts/finite/boundary_finite.py)　`python3 research/scripts/finite/boundary_finite.py`

## [将来の変更からインターフェースを逆算する](ExchangeProtocol.md)

問い合わせと送信側を固定して読み手だけを交換できる条件を証明した。許したい将来の仕様の族から最小の返答を導き、4 項目の 15 案を合成した。

証明と実例　[Protocol](ExchangeProtocol.lean)、ProtocolCases(`research/CSZ/ProtocolCases.lean`)、[ProtocolTables](ExchangeProtocolTables.lean)

`lake build Research`　[検算](scripts/finite/protocol_finite.py)　`python3 research/scripts/finite/protocol_finite.py`

## [型の導出と CS41〜CS48](PrinciplesSemanticType.md)

観測同値と要求を満たす型を区別し、閉じた提供者検査のキャッシュを使う研究用リンカーと本体 link の結果一致を証明した。現在の選択と資源監査を維持する。次は名前解決と prepare を含めたソースからの再構築を扱う。

証明と実例　[SemanticType](PrinciplesSemanticType.lean)、Incremental(`research/CSZ/Incremental.lean`)、IncrementalCases(`research/CSZ/IncrementalCases.lean`)

`lake build Research`　[検算](scripts/finite/incremental_finite.py)　`python3 research/scripts/finite/incremental_finite.py`
