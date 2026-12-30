# 型検査と所有権付き実行の研究

リポジトリのルートで以下を実行する。

```sh
sh research/AutoRegion/check-memory.sh
sh research/ExecutionCommon/check.sh
```

## 現行の型付け規則から直接取り出せる性質

[CheckedRights.lean](CheckedRights.lean) は `TermOK` と使用量から、直接消費する権利と残る権利を分ける。
[物理メモリとの対応](../AutoRegion/Memory.md) に前提と保証をまとめた。

## 評価順序と実行の比較実験

| 調べたいこと | 読み始めるファイル |
|---|---|
| 型検査の再帰を共有し、生成する情報を選ぶ | [WalkWith](WalkWith.lean)・[WalkReference](WalkReference.lean)・[Fused](Fused.lean) |
| 依存関係が許す評価順序と所有権 | [Schedule](Schedule.lean)・[Weave](Weave.lean)・[OwnedOrder](OwnedOrder.lean) |
| 判定・配置・並列実行の関係 | [ResourceAlgebra](ResourceAlgebra.lean)・[DerivationIR](DerivationIR.lean) |
| 文脈分割と領域の寿命 | [Partition](Partition.lean)・[Lifetime](Lifetime.lean)・[RegionRun](RegionRun.lean) |
| 代入と返却可能な番地 | [PhysicalSub](PhysicalSub.lean)・[Absent](Absent.lean)・[ReleaseOrder](ReleaseOrder.lean) |
| 実行時に残る処理 | [Owned](Owned.lean)・[WalkEmit](WalkEmit.lean)・[check.sh](check.sh) の C 出力検査 |

比較用の型検査と評価器は研究ディレクトリで閉じている。
`check.sh` は現行のカーネルをビルドして研究モジュールを順に検証する。
旧作業ツリーからの抜粋に依存していた共通再帰を WalkWith に収めた。
生成された C の検査は余分な走査などに対する回帰テストであり、最適化後の全経路に対する形式証明ではない。
各定理の仮定、対象とする構文や命令の範囲は各ファイルを参照。
