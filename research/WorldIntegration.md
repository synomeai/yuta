# 共通例・状態・合成・仕様と証明

[総覧](PrinciplesBoundaryOverview.md) · [未解決点](PrinciplesOpenQuestions.md) · 本体計画(`docs/plan.md`)

以下の要約は各研究時点の記録。文中の「次」は当時の提案である。再現コマンドはリポジトリのルートで実行する。

## [Z1 研究成果と前提の棚卸し](PrinciplesPremises.md)

全 Mode の合否と実行側の需要が高々1かを正確に判定するには需要6種類の区別が必要と証明した。同じ型・需要・権限収支でも結果の順序は異なる。論理側の情報を維持する。

証明と実例　Z1(`research/CSZ/Z1.lean`)

`lake build Z1Review`　検算(`research/scripts/z1_audit.py`)　`python3 research/scripts/z1_audit.py`

## [Z2 共通実用例 E1〜E10](WorldGuarantee.md)

検査時の合否と実行時の応答に必要な観測を区別した。許される答えが複数なら最も粗い十分な観測が存在しない場合がある。

証明と実例　[Z2](WorldGuarantee.lean)、[Z2Cases](WorldGuaranteeCases.lean)、Z2Bridge(`research/CSZ/Z2Bridge.lean`)

`lake build Research`　[検算](scripts/finite/z2_finite.py)　`python3 research/scripts/finite/z2_finite.py`

## [Z3 履歴・操作・観測](WorldHistory.md)

決定的な応答に必要な最小状態と操作の区別、旧形式からの移行と継続更新の条件を証明した。許容応答から一つを選ぶ場合、逐次更新できても最も粗い解は存在しないことがある。UG の既存5契約の合否だけに縮約すると、追加の混合契約の合否は復元できない。

証明と実例　[Z3](WorldHistory.lean)、[Z3Cases](WorldHistoryCases.lean)、Z3Grades(`research/CSZ/Z3Grades.lean`)

`lake build Research`　[検算](scripts/finite/z3_finite.py)　`python3 research/scripts/finite/z3_finite.py`

## [Z4 合成と置換](WorldHistoryCompose.md)

任意の出力の組と選択則を持つ配線合成から同時置換を相互復元した。既存の Component の成立条件と二段接続を照合し、使用量と消去後の列が同じでも借用の可否が異なる反例を確認した。

証明と実例　[Z4](WorldHistoryCompose.lean)、Z4Core(`research/CSZ/Z4Core.lean`)、Z4Cases(`research/CSZ/Z4Cases.lean`)

`lake build Research`　[検算](scripts/finite/z4_finite.py)　`python3 research/scripts/finite/z4_finite.py`

## [Z5 仕様・実装・証明](WorldContract.md)

依存対への往復、証拠や宣言を忘れても情報を復元できる条件、部分関係上の契約合成と精緻化を証明した。三役は独立開発用に維持する案とし、本体の構文は変更していない。

証明と実例　[Z5](WorldContract.lean)、[Z5Evidence](WorldContractEvidence.lean)、Z5Cases(`research/CSZ/Z5Cases.lean`)

`lake build Research`　[検算](scripts/finite/z5_finite.py)　`python3 research/scripts/finite/z5_finite.py`

## [Z5 補論 型と項の限界](WorldContractTypes.md)

全期待型で通常の合否が同じでも線形性が異なる例、資源検査後も出力順が異なる例を証明した。状態契約の依存関数化、モジュール計画の一意性と例外、証明消去、論理証拠の移送と予算付き検査の差を確認。2セルの状態契約と実コードとの対応は未検証。

証明と実例　Z5Type(`research/CSZ/Z5Type.lean`)、[Z5State](WorldContractState.lean)、Z5System(`research/CSZ/Z5System.lean`)

`lake build Research`　[検算](scripts/finite/z5_type_finite.py)　`python3 research/scripts/finite/z5_type_finite.py`
