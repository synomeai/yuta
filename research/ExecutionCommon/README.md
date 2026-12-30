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

## 追加の検証

```sh
sh research/ExecutionCommon/check-order.sh
sh research/ExecutionCommon/check.sh . extended
sh research/AutoRegion/check-joint.sh
sh research/AutoRegion/check-fusion.sh
```

[評価環境と子式の権利](FrameIssueHandoff.md) では、子式に必要な読み取りと権利を論理的に分配する。
`extended` では [使用量分解](UseSplit.lean)、[返却操作の統合](UnifiedRelease.lean)、
[入力の最小性](BillMinimal.lean) などの比較証明も検査する。
[領域推論と融合](../AutoRegion/README.md) は実験用の C 出力と比較できる。

## 処理系を整理するための判断基準（設計案）

1. 入力は名前解決済みの式と、その式を検査する文脈に置く。導出全体を実行時の木に保存する必要はない。型・使用量・命令を結ぶ証明は Lean の Prop に置き、検査だけの呼び出しでは命令を作らない。
2. 型検査の途中では開いた項の正規化が必要になる。未解決の変数・型・依存する結果を残す。実行側では閉じた入力から不要な型情報を消す。再帰フィールドの受け渡しは既存の Val.feed を共有できる。
3. 子式の使用量が手元にある規則の内部で、必要な分配を決める。合計からは左右を復元できない。物理配置が決まった段階で、捕捉環境からの到達可能性と解放権を検証する。レイアウト依存の検査は同等の保証が得られるまで維持する。
4. 宣言の再検査は必要な前提と判定結果を単位にする。並列実行では依存を満たす順序と、利用者に見せる結果の順序を分ける。検査結果の再利用と生成コードの再利用では、後者に対象環境・レイアウトの整合性も必要となる。
5. 閉じた実行対象に対し run と build が同じコード生成を使うことを目指す。旧 Machine を外す条件は、返り値・エラーの観測とメモリ安全性を出力側で保証できること。研究用の比較評価器を標準の経路に追加しない。
