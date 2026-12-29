# 核

`yuta` が受理するかどうかを決める規則と検査器、その正しさの証明。`Yuta/Surface` が `.yuta` から項を作り、ここの検査器がそれを受理する。フォルダの名前は Lean の namespace と同じで、できた順の番号を含む。

| 場所 | 内容 | 使う側 |
|---|---|---|
| `Usage/` | 使用量(0回、1回、何回でも)の代数 | 全部 |
| `Spec/` | **受理の規則。** 簡約、型付け、1つの文脈の `TermOK`・`ItemOK`・`Built`、宣言の `DataOK`。計算も判定もせず、検査器を import しない(`Tests/SpecBoundary.lean`) | `UK2/` から下 |
| `UK2/` | 項の構文、束縛、計算 `compute` | 全部 |
| `UK25/` | 実行結果のうち見える部分 | 実行機械 |
| `UK3/` | 置換、簡約、資源の保存 | `M1/` から下 |
| `M1/` | 停止の証明を使う正規化と、型の判定 | `Parameters/` |
| `Parameters/` | 型引数を持つ宣言。型付けの規則、強正規化 | `OneContext/` |
| `OneContext/` | **今の検査器。** 大域の宣言と局所変数を1つの文脈に置く形の定理、検査、接続。実行機械の正しさは `Yuta/Surface/Runs.lean` | `Yuta/Surface/Kernel.lean`、`Memory/` |
| [Memory/](Memory/Main.lean) | 定義を展開した項の消去と抽象ヒープ機械。[安全性、停止と核の計算との一致、漏れなし、所有の証明](../../docs/design/memory-safety.md) | [Yuta/Surface/Memory.lean](../Surface/Memory.lean) |

今の規則だけを読むなら `Spec/Terms.lean` から始める。必要な定義は `Spec/`、`UK2/Syntax.lean`、`Usage/` で全部。定理の一覧と証明の状態は[理論の地図](../../docs/theory.md)、1つの文脈の形の説明は[こちら](../../docs/kernel/one-context.md)。

今の証明も `yuta` も使わない以前の検査器と、その正しさの証明は [research の `Checker*.lean`](../../research/README.md) にある。
