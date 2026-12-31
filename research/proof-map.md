# Lean の定義と証明の所在

現行の受理規則は [Terms](../Yuta/Kernel/Terms.lean) から読む。実行経路から到達しない定理にも、反例や独立した特徴付けがある。実行ファイルからの到達性だけでは削除を決められない。

[文脈・型付け・評価の一般定理と研究側の応用](README.md) には、比較の前提を確認できる入口と反例をまとめた。

## どの定義を変更するか

| 対象 | 正本 | 依存する証明・検査、独立に残す理由 |
|---|---|---|
| 束縛・式の再利用 | [Reuse](../Yuta/Kernel/Reuse.lean) | [Moving](../Yuta/Kernel/ContextMovement.lean) も同じ one_eq、two_eq、three_eq を使う。変数と宣言名の走査は異なる。 |
| 使用量・コピー可能性・型付け | [Typing](../Yuta/Kernel/Typing.lean) | [Rules](../Yuta/Kernel/PlacementPreservation.lean) の Admit.preservation、[Unique](../Yuta/Kernel/TypeUniqueness.lean) の typeUnique。型と使用量の片方だけが成立する場合も扱う。 |
| 項の受理 | [Terms](../Yuta/Kernel/Terms.lean) | [Closure/Agreement](Closure/Agreement.lean) の exactAll と minimalModel は独立した閉包との比較に使う。 |
| 宣言と複製条件 | [DataRules](../Yuta/Kernel/DataRules.lean) | [Copied](../Yuta/Kernel/Copied.lean) は宣言から値への保証。[CopyChannels.logical_iff](ResourceOrigin/CopyChannels.lean) が旧コピー判定を特徴付ける。[Acceptance.program_iff](Copyable/Acceptance.lean) は表・モジュール・項・使用量を含む受理の同値を示す。 |
| 判定の表現 | [Realization](../Yuta/Kernel/Realization.lean) の Via | Real は恒等写像の場合。[BatchAdmission](BatchAdmission.lean) と [ResidualBudget](ResidualBudget.lean) は複数要求と残余予算を扱う。 |
| 検査と実行 | [Walk](../Yuta/Kernel/Walk.lean) | [Runs](../Yuta/Kernel/Runs.lean) は実行の正当性。[Action](../Yuta/Kernel/Action.lean) は使用量の作用。[Consumption](../Yuta/Kernel/Consumption.lean) は論理スロットの消費を扱う。 |
| 物理的な所有権 | [Ownership](../Yuta/Ownership/Ownership.lean) と [AutoRegion](AutoRegion/CertifiedExecution.md) | 物理番地、権限、配置の仮定が加わる。論理使用量だけで置換できない。 |
| 原文と受理済みプログラムの照合 | [C3](C3.lean) と [C3/Contracts](C3/Contracts.lean) | [Coverage](C3/Coverage.lean) の Client は Contracts.Spec を使う。[Clients](C3/Clients.lean) にリンク後の保証がある。[試験](C3/Tests/Progress.lean) で部分正当性と全入口の停止を区別する。 |
| 版の移行 | [OneRule/Versioned](OneRule/Versioned.lean) | [反例](OneRule/Counterexample2.lean) と [修正定理](OneRule/Claims3.lean) は同じ Play に異なる移行条件を渡す。移行先ごとに FitsAll を要求すると、許される実行が真に減る（strict）。 |
| 旧検査器の比較 | [KernelCases](tests/KernelCases.lean) | [OneKernels](tests/OneKernels.lean) と [ColumnKernels](tests/ColumnKernels.lean) で入力変更と集計を共有。実験用の公理は各呼び出し側に限定。 |

## 索引の再生成

リポジトリのルートで実行する。作業中の未追跡ファイルも含め、.lake と .git を除く。

```sh
python3 -B research/proof_map.py .lake/proof-map
```

| 出力 | 読み方 |
|---|---|
| modules.tsv | 解決した import の依存順。level は最長経路の辺数、ancestors と dependents は推移的件数。cli は Surface.Main からの到達性、ilean はエディタ索引の採用有無。 |
| declarations.tsv | ソースに書かれた名前・種類・行。既存の [math_inventory.py](math_inventory.py) を再利用。名前空間の展開や生成宣言の列挙は行わない。 |
| imports.tsv | project は通常の import、sibling は同じディレクトリの短縮名、script は検証スクリプト内で割り当てた名前。generated、candidate、unresolved、外部ライブラリは推移的件数から除く。 |
| references.tsv | Lean の .ilean に記録されたプロジェクト内の参照箇所。ソースより古い索引は除外する。暗黙引数を含む証明項の完全な依存集合ではない。 |
| duplicates.tsv | 次の宣言までのテキストが一致した名前付き宣言。名前空間、変数、前提、独立検証の目的を照合してから統合する。 |

[ExecutionCommon の過去の実験](ExecutionCommon/README.md) は別のカーネルを使う。CommonKernel と ExecutionCommon が参照する Surface.Runs、Surface.Memory、Fragment と Live が参照する Memory.Compile、Memory.Readback はこのツリーにない。短縮名で生成する GoodWitness、TicketRoute、WalkWith は対応するスクリプトを imports.tsv に記載した。

## 旧 C3 の復元

現行の検証は `lake build research.C3.Tests.Progress` で実行する。旧版の平置きの Lean 11ファイルには、法則の扱いが異なる証明や以前の構文を使う試験もある。タグ `archive/C3-progress`（2c7903b61f29b06cba186e8b5434c0782180fa34）と [手元の差分](C3/legacy.patch) で復元できる。次の手順で旧版のノート2本を含む13ファイルを取り出せる。削除前に全件のバイト一致を確認した。復元だけでは当時の処理系の動作は保証しない。

```sh
dest=$(mktemp -d)
git archive archive/C3-progress research | tar -x -C "$dest"
(cd "$dest" && git apply -) < research/C3/legacy.patch
```

## 2026-12-31 の検査記録

作業中に別の変更も進んでいたので、索引の集計と隔離したビルドの対象時点は異なる。集計した1,054ファイルの内訳は Yuta 251、Tests 94、research 709。ソース上の theorem は9,114件、def は8,259件。769ファイルでソースが検査用コピーと一致し、.ilean から188,498件の参照を取得した。テキスト一致の候補は173組。これらの数は、実験と本体を合わせたもので、独立した数学的成果の件数ではない。

- 隔離したコピーで Yuta と Tests のビルドに成功。UK2 の3補題を共有した後は Reuse と Moving を別途検査した。
- OneRule の反例と修正定理、KernelCases を使う両検査器と OneContext、VerifiedContext、M1 の Batch、Residual、NormalContract を検査した。OneRule の有限探索は修正側で10万組を検討し、前提を満たす133組を確認した。
- C3 の照合は17組。全入口の証明が得られたのは16組、リンク済みの鍵は175件。残る Deep について停止の反例を得たわけではない。
- 通常の import で到達できる研究を広く検査し、修正と再実行後にも次の9モジュールでエラーを観測した。専用スクリプトや旧版のソースを前提にする実験も含まれる。すべての研究を同一の環境で再検証できた段階にはない。

| 研究 | エラーのあったモジュール |
|---|---|
| ExecutionCommon | ActionCore、ActionWalk、PlacedProjection |
| HoleConflict | Examples |
| Instances | Cases、Two |
| Means | Check |
| PublicSame | Kernel |
| tests | OneCodegen |

再検査で使用した主なターゲットは次の通り。

```sh
lake build Yuta Tests
lake build research.OneRule.Counterexample2 research.OneRule.Claims3
lake build research.tests.OneKernels research.tests.ColumnKernels.Main research.tests.OneContext.Main research.tests.VerifiedContext
lake build research.ResidualBudget research.NormalizationContract research.C3.Tests.Progress
python3 -B research/OneRule/check2.py
python3 -B research/OneRule/search3.py
```
