# yuta 基礎研究の索引

本体の優先順位は開発計画(`docs/plan.md`)、全系列の結論は[研究総覧](PrinciplesBoundaryOverview.md)、初期の仮説と判断基準は[当時の研究計画](EarlyFoundationsPlan.md)に記録する。現在は R1 まで検証。R2 は下書きで、決定的な履歴の研究は [Z3](WorldHistory.md) に進んだ。既存の research/EarlyConversion.md 系列とは別に管理する。

交換の判断には B2・B4・B6、実行時の保証には B7〜B9、最小コアの再検討には Primitives・R1 から読む。

| 系列 | 研究記録 | Lean | 検算 |
|---|---|---|---|
| F19 | [関係・制約・戦略の比較](EarlyIndependentExchange.md) | YutaF19(`research/foundations/lean/YutaF19.lean`) | [実験](scripts/foundations/yuta_f19.py) |
| F20 | [要求と保証から構築できる範囲](EarlyRequirementsBuild.md) | YutaF20(`research/foundations/lean/YutaF20.lean`) | [実験](scripts/foundations/yuta_f20.py) |
| F21 | [独立開発の境界と増分検査](EarlyBoundariesFromSpec.md) | YutaF21(`research/foundations/lean/YutaF21.lean`) | [実験](scripts/foundations/yuta_f21.py) |
| Basis | [開いた系と交換時の同一性](EarlySoftwareIdentity.md) | YutaBasis(`research/foundations/lean/YutaBasis.lean`) | [実験](scripts/foundations/yuta_basis.py) |
| Primitives | [何を観測すれば区別できるか](EarlyPrimitiveConcepts.md) | YutaPrimitives(`research/foundations/lean/YutaPrimitives.lean`) | [実験](scripts/foundations/yuta_primitives.py) |
| Bridge | [構築と振る舞いをつなぐ条件](EarlyConstructionBehaviour.md) | YutaBridge(`research/foundations/lean/YutaBridge.lean`)、YutaBridgeTests(`research/foundations/lean/YutaBridgeTests.lean`) | Lean 内 |
| B2 | [局所証明と公開型の限界](EarlyPartsVerified.md) | YutaB2(`research/foundations/lean/YutaB2.lean`)、YutaB2Tests(`research/foundations/lean/YutaB2Tests.lean`) | Lean 内 |
| B3 | [編集単位を固定した独立分割](EarlyObservationStructure.md) | YutaB3(`research/foundations/lean/YutaB3.lean`)、YutaB3Tests(`research/foundations/lean/YutaB3Tests.lean`) | [実験](scripts/foundations/yuta_b3.py) |
| B4 | [同じ結果を持つ設計の変更経路](EarlyDesignChange.md) | YutaB4(`research/foundations/lean/YutaB4.lean`)、YutaB4Tests(`research/foundations/lean/YutaB4Tests.lean`) | [実験](scripts/foundations/yuta_b4.py) |
| B5 | [要求の置換と対話の保存](EarlyOneMathematics.md) | YutaB5(`research/foundations/lean/YutaB5.lean`)、YutaB5Tests(`research/foundations/lean/YutaB5Tests.lean`) | Lean 内 |
| B6 | [無限対話・更新・返却](EarlyServiceUpdate.md) | YutaB6(`research/foundations/lean/YutaB6.lean`)、YutaB6Tests(`research/foundations/lean/YutaB6Tests.lean`) | Lean 内 |
| B7 | [安全性と進行性、反戦略](EarlyServiceProgress.md) | YutaB7(`research/foundations/lean/YutaB7.lean`)、YutaB7Tests(`research/foundations/lean/YutaB7Tests.lean`) | Lean 内 |
| B8 | [戦略の分業と環境の最弱条件](EarlyStrategySplit.md) | YutaB8(`research/foundations/lean/YutaB8.lean`)、YutaB8Tests(`research/foundations/lean/YutaB8Tests.lean`) | [実験](scripts/foundations/yuta_b8.py) |
| B9 | [通信・記憶・期限の設計比較](EarlyArchitectureFromSpec.md) | YutaB9(`research/foundations/lean/YutaB9.lean`)、YutaB9Tests(`research/foundations/lean/YutaB9Tests.lean`) | [実験](scripts/foundations/yuta_b9.py) |
| R1 | [原始概念と合成に必要な観測](EarlyPrimitiveNarrowed.md) | YutaR1(`research/foundations/lean/YutaR1.lean`)、YutaR1Tests(`research/foundations/lean/YutaR1Tests.lean`) | [実験](scripts/foundations/yuta_r1.py) |
| K11 接続 | [統合判断](EarlyFoundationsReview.md) | YutaBufferObservation(`research/foundations/lean/YutaBufferObservation.lean`) | Lean 内 |

## 再現

Python 3.10 以上とリポジトリ指定の Lean を使い、yuta-next ルートで実行する。

```sh
python3 research/scripts/foundations/check.py all
python3 research/scripts/foundations/check.py lean --module YutaR1Tests
python3 research/scripts/foundations/check.py python
python3 research/scripts/foundations/check.py index
```

受領版は 69c973b を基準に研究ノート 15 本、Lean 25 モジュール、Python 10 本。統合版は K11 接続を加えて Lean 26 モジュール。[検査スクリプト](scripts/foundations/check.py)は外部依存を Lake で準備し、研究用の olean を一時領域で作る。通常のビルド対象は変更しない。原記録の OUT や /path/to は Lean なら lean/、Python なら experiments/ に対応する。記録中の過去の版や当時の制限は保持した。Python の実行と Lean の証明の間の翻訳は未検証。過去の各 CLI の全試験はこのコマンドに含まない。

新しい仮説には利用例、比較候補、最小の成功例と反例、再現手順、証明の範囲、採用と再検討の条件を記す。下書きは drafts/ に置き、検証後に notes/、lean/、experiments/ に移してこの表に追加する。
