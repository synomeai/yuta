# 型付けから所有権付きの一操作へ

リポジトリのルートで `sh research/AutoRegion/check-memory.sh` を実行する。
現行カーネルの `TermOK` と `Good.use` を利用する。研究用モジュールは一時ディレクトリで検証し、処理系にはリンクしない。

| 証明 | 保証と前提 |
|---|---|
| [CheckedRights](../ExecutionCommon/CheckedRights.lean) | `checkedSplit` と `select_eq`。所有者が登録された番地は線形な名前に対応すると仮定する。直接の消費対象との比較で、使用量からの権利分割と同じ結果が得られる。共有分の解放権は複製しない。 |
| [CheckedRightsTests](../ExecutionCommon/CheckedRightsTests.lean) | 使用量が同じでも引き渡しと消費は区別が必要になる。合計だけから分割前の左辺も復元できない。 |
| [IssuedMemory](IssuedMemory.lean)・[ContextMemory](ContextMemory.lean)・[TransportMemory](TransportMemory.lean) | 名前と物理的な解放権を分離し、文脈の分配と代入で必要な対応を扱う。 |
| [RuleMemory](RuleMemory.lean) | `generatedSafe`。型付け、権限の適合、初期状態の対応 `Fits` と操作の成功から、所有権の妥当性、外部のセルの不変性と世代の単調性を導く。 |

操作の成功や初期の対応はこの定理の前提になる。評価全体の進行、最終的な全領域の回収、出力バイナリとの一致には別途証明が必要になる。
