# 既存研究との重複と未解決点

[総覧](PrinciplesBoundaryOverview.md) · [共通実用例](WorldGuarantee.md) · [初期研究の計画](EarlyFoundationsPlan.md)

2026-12-22　P1〜P10 は直前の提案を照合するための番号で、開始済みの研究系列ではない。以下の「残る問い」は、同じ証明を繰り返さずに進められる候補である。採用順は未決定。

## P1〜P10 の照合

| 提案 | 既にある成果 | 残る問い・扱い |
|---|---|---|
| P1 数学的基礎 | [F19](EarlyIndependentExchange.md) は関係・制約・戦略を比較。[Primitives](EarlyPrimitiveConcepts.md)・[R1](EarlyPrimitiveNarrowed.md) は観測と選択権の限界を示した | 比較を最初から繰り返さない。最小性を主張するなら、必要な判断と許す翻訳を先に固定する |
| P2 等しさと交換 | [型の導出と CS41〜CS48　どの区別を残せば証明を使い回せるか](PrinciplesSemanticType.md) と [履歴・操作・観測から状態を導く](WorldHistory.md) で試験・将来観測による同値、[Z5補論](WorldContractTypes.md) で同型付けの反例 | 「同じ型なら交換可」は反証済み。新たに比較するなら、具体的な利用側で変換可能性と VM 観測が一致する範囲 |
| P3 型・項・証明 | [CS9〜16](../docs/design/requirements.md)・[Spec・Impl・Proof は数学的に必然か](WorldContract.md)・[Z5補論](WorldContractTypes.md) で依存対への往復と証拠省略の条件を検証 | 三分割の必然性は再調査不要。未解決なのは個別の外部保証を yuta の型族へ写せるか |
| P4 再帰と停止 | [基礎 B6](EarlyServiceUpdate.md) の継続対話と本体 B2.5b・c(`docs/b25bc.md`) の依存除去・構造的減少が関連 | 構造的再帰を超える常駐処理と証明の正規化を同じ言語でどう隔離・接続するか |
| P5 資源・所有権 | [T〜X](ResourcesOverview.md) で使用量・義務保存・捕捉、[合成から置換をどこまで復元できるか](WorldHistoryCompose.md) で順序の反例、[混合使用](../docs/design/mixed-use.md) で束縛追加の条件 | E6 で実際の別名・権限移譲・回収を含めて消去後の実行と対応させる |
| P6 時間・進行性 | [基礎 B7](EarlyServiceProgress.md)〜[B9](EarlyArchitectureFromSpec.md) は進行保証・分業・通信と期限を扱った | E7・E8・E10 でスケジューラの仮定、期限、完了通知を実行モデルへ結び付ける |
| P7 最小情報 | [許される変更と保証から部品を導く](ExchangeDesignChanges.md)・[将来の変更からインターフェースを逆算する](ExchangeProtocol.md)・[ソフトウェアに必要な操作と保証](WorldGuarantee.md)・[履歴・操作・観測から状態を導く](WorldHistory.md) で境界と最小情報。複数の正答では最も粗い解が存在しない例もある | 決定的な質問の分類は再証明しない。部分観測や移行時の情報制約を変えるときに再開 |
| P8 仕様の妥当性 | [Spec・Impl・Proof は数学的に必然か](WorldContract.md) で実現可能性と空虚な精緻化を区別。[Z2 E3](WorldGuarantee.md) で整列と要素保存を分けた | 仕様が人の意図に十分かは別問題。意図の違いを区別する反例を仕様作成者に提示できるか |
| P9 実機までの保証 | 本体 B2.2(`docs/b22-review.md`)・B2.5(`docs/b25.md`)・[Z5補論](WorldContractTypes.md) に VM での成果と限界がある | まず2セルの状態契約から実行コードまで。VM から実機までの保証はさらに別の課題 |
| P10 数学的総括 | [Basis](EarlySoftwareIdentity.md)・[Bridge](EarlyConstructionBehaviour.md)・[CS1〜8](../docs/design/construction-spec.md) と[総覧](PrinciplesBoundaryOverview.md) | 総括はここへ追記。唯一の数学的定義が導かれたとは扱わない |

## 古い保留項目の読み替え

| 旧記録 | 後続研究との対応 |
|---|---|
| R2a〜c 履歴と最小状態 | [履歴・操作・観測から状態を導く](WorldHistory.md) の決定的モデルで到達状態・遷移と下界を扱った。[WorldHistory.lean](WorldHistory.lean) の distinguish、simulate、lower を先に読む |
| R2d〜f 非決定性・部分観測 | Z2・Z3 に最も粗い解がない反例がある。K11 の権限照会における内部状態と観測者の知識の比較は別途必要 |
| R2g〜h 更新と接続 | [交換してから実行すると、構成の何が分かるか](ExchangeDesignIntervention.md)・Z3 の移行条件が関連。B9 の再試行と K11 の終端操作への具体的な照合は未完 |
| R3〜R10 の旧構想 | 資源は T〜X、型・構築は Z4〜Z5、局所検証は CS、共通例は Z2 と重なる。旧構想の全項目が完了したという意味ではない |
| Z6 自動生成案 | [WorldContractEvidence.lean](WorldContractEvidence.lean) の search と coverage は判定可能な有限リスト内の探索。候補の分割後も共同解を落とさない条件は未確定。現時点では保留 |

## いちばん具体的な未接続箇所

[WorldContractState.lean](WorldContractState.lean) では左セルを更新し右セルを保存する条件を示した。`research/CSZ/Z5System.lean` の記号的な更新例は受理されるがコード発行に失敗する。別の恒等関数の例では発行できる。この三つを合わせても、更新契約を満たす実行コードの証明にはならない。

この課題を再開するなら、同じ実装について、本体での受理、コード発行、許容した各入力での実行、更新後の左セルと保存された右セルの対応を一続きで示す。右も破壊する実装を同じ条件で排除できるか確認する。これは実用例 E4 の一部に関係するが、二箇所の交換や実ヒープの証明全体ではない。
