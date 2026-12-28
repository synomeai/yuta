# 評価と正規化の実装はいくつ要るか

2026-12-25、UK-H23。`Surface.Machine` は 2026-12-26 から [1つの文脈](one-context.md) の項を計算し、`runs` もその形で証明し直した。

項を計算する実装が5つあった。役割が同じものはまとめ、違うものは対応を証明した。

| 実装 | 役割 | 判断 |
|---|---|---|
| `UK2.compute` | 環境と、変数で止まった値による正規化。型の比較、原文の検査、照合、探索で使う | 本体のない宣言が残る場合の実行にも使う |
| `UK3.Closed` | 閉じた項だけの環境評価 | `compute` の特別な場合。UK-H17 で削除 |
| `M1.Total.nf` | 停止の証明を受け取り、固定上限なしで正規形を返す | [Direct](m1-direct-normalization.md) で内部燃料・再試行も撤廃。M1 の共通実装 |
| `Surface.Machine` | 実行時に消えるものを省いたコードと、その実行機械 | 役割が違うので残す。必ず結果を返し、`compute` と一致することを証明した |
| `UK4` | 一階の関数のコンパイラと機械。以前の処理系の実行に使っていた | 今は消せない。下の「UK4 について」 |

[Surface の実行経路](../surface/surface-results.md)では、呼び出しごとに評価方法を先に選ぶ。すべての宣言に本体があれば実行機械を使う（`Kernel.view_safe`）。本体のない宣言が残る場合は `Scope.at_` で定義を展開し、`UK2.compute` で正規化する（`Kernel.compute_safe`）。大きな値の共有には `UK2.Shared.choose` を使う（`choose_eq`）。`Kernel.observe` は両者を比較するための独立した経路として残る。

## 証明したこと

| 内容 | Lean の名前 |
|---|---|
| 強正規化する項では、上限を十分大きくすれば `compute` が必ず結果を返す | `UK3.Compute.ends` |
| 検査に通った項は、開いた項でも、そうなる | `UK3.checkedComputes` |
| 燃料なしの正規形 `nf` は、`UK2.computeAt` が結果を返せばそれと一致する | `M1.Total.agrees` |
| 穴の残っていない部品で検査に通った項では、上限を十分大きくすれば `Surface.Machine` が必ず値を返し、その表示は核の計算の結果の表示と一致する。接続した部品でも同じ | `Surface.Machine.runs`、`Surface.Kernel.runs` |
| 上限の取り方によらず、`Surface.Machine` と `compute` がどちらも結果を示せば、同じ結果である | `Surface.Machine.agrees` |

どれも `sorry` はない。公理は `propext`、`Classical.choice`、`Quot.sound` だけ。

`ends` は、`compute` の再帰の呼び出しが、呼び出し元の項の簡約先か部分項だけを扱うことから出る。その順序は、強正規化する項では整礎である(`UK3.SN.below`)。

`Surface.Machine.runs` は、機械の値 `v` と、本体を入れた項 `t` の間の論理関係 `Has on v t` を使う。`on = false` は、実行時に無くてよい部分を表す。強正規化する項の簡約先と部分項についての整礎帰納法で、次を同時に示す。機械が値を返すこと、その値が項の簡約先と関係すること、実行時の使用量が0でない変数にだけ値があれば足りること。

## まだ言えないこと

- **固定の上限 `UK2.limit = 2^40` で足りること。** `ends` が保証するのは、項ごとに十分な上限があることだけである。尽きれば拒否になり、誤った受理にはならない。`Surface.Machine` の上限についても同じである。

## Surface.Machine の規則

以前の機械は、検査に通った項でも止まることがあった。反例は5種類見つかった([試験](../../Tests/OneMachine.lean))。

| 項 | 以前の結果 |
|---|---|
| 組の、実行時に残る部分が型である | 値がないと言って止まる |
| 型を引数に渡し、関数の中で読む | 同じ |
| 組の型の注釈が、計算すると Σ になる項である | 組の型が見つからない |
| `elim` の枝が、計算すると関数になる項である | 枝の形が違う |
| `ghost` の値を計算して、`ghost` の引数に渡す | 値がないと言って止まる |

最後のものは普通の `.yuta` で書ける。`fn outer(ghost p: Nat, n: Nat): Nat { keep(pred(p), n) }`(`keep` の1つ目の引数は `ghost`)は検査に通るが、`yuta run` が失敗した。

規則を次の2つにした。

- 実行時に無い値と型は、どちらも `absent` である。`absent` を分解したり呼んだりした結果も `absent` になる。計算の失敗は上限に届いたときだけで、表示のときに初めて「実行時に無い」と「関数である」を拒否する。
- `elim` の枝は、欄を受け取る関数としてそのままコードにし、欄と再帰の結果を1つずつ渡す(`feed`)。核の計算規則(`UK2.computeAt`)と同じ形である。枝の λ をはがす処理、枝の枠を作る処理、欄ごとの使い方の計算、欄の数が合わない場合の失敗はなくなった。

## UK4 について

`UK4` は `Surface.Machine` の一階の部分に当たる。`UK4.Agreement.complete` に当たる定理は `Surface.Machine.runs` になったので、まだ消せない理由は次の1つである。

増分コンパイルの再利用(`UK4.Increment`、`UK4.Dependencies`)は、`UK4.gen` が読む宣言についての定理で、`Surface.Machine` に対応するものがない。`M1.Dependence` と `M1.Refinement` が使っている。

以前の処理系 `yuta-old` は 2026-12-25 に外した(UK-H22)。`UK4` の定理は、どの構文から作った環境にも使えるように、検査済みの環境([UK35.Project](../../research/ExecutionReuseProject.lean))だけを前提にする形へ言い換えた。`yuta` のコマンドは `UK4` を使わない。

## 正規形の証明書

2026-12-26。旧 `UK2.norm` とその燃料の単調性を扱ったモジュールを削除した。
[Normalization.lean](../../Yuta/Kernel/UK2/Normalization.lean) の `UK3.NormalForm t` は次の三つだけを持つ。

| フィールド | 意味 |
|---|---|
| `term` | 結果の項 u |
| `reached` | `Star t u`。有限回の簡約で t から u に到達する |
| `stable` | `normal false u = true`。どの位置にも簡約が残らず、大域名も残らない |

`NormalForm.unique` は二つの証明書の結果が一致することを合流性から示す。
`Replay` は展開後の項に対するこの証明書に、入力と結果の検査証拠を加える。
[CheckerTotalNormalContract.lean](../../research/CheckerTotalNormalContract.lean) の `normalCertificate` は検査済みの要求から
内部燃料と再試行なしで同じ型の証明書を作る。`certificateAgrees` はどの成功した
`Result` とも結果が一致することを示す。大域名を残す一般の `nf` には
`Star` と既約性からなる `M1.Total.Normalizes` を使う。

### 計算方法と停止条件

[Compute.lean](../../Yuta/Kernel/UK2/Compute.lean) の `evalLayer`、`dispatchLayer`、`readLayer` が
評価、除去、読み戻しの規則を一度だけ定義する。未検査の項を扱う `computeAt` は深さを制限し、
[Direct.lean](../../Yuta/Kernel/M1/Direct.lean) は停止性から得た整礎再帰で同じ規則を実行する。
Surface の従来の型検査と予算指定の `replay` は前者を使う。
評価順序が変わったため、旧実装と同じ数値で成功する保証はない。

[ExecutionFirstOrderTermination.lean](../../research/ExecutionFirstOrderTermination.lean) の `Total` は正規形へ到達する経路の存在を表す。
未検査の項では捨てられる引数の計算が発散しうる。検査済みの項には
`checkedStrong` と `Compute.ends` を適用して、十分な深さでの計算成功を別に証明する。

[ExecutionFirstOrderObservation.lean](../../research/ExecutionFirstOrderObservation.lean) の `earlyEq` は強正規化する項で、
十分な深さから先の全ての早期観測が、任意の投影予算で正規形の投影と等しいことを示す。
早期観測と全正規化の必要な深さは別々に扱う。`Machine.lower` は早期観測と対応し、
`Machine.compile` は全正規化後のデータを命令に変換する。
[UK35 の実行](../../research/ExecutionReuseExecution.lean) では、データ経路が証明書の結果を直接使うため
再正規化は不要になった。動的経路の正しさも証明書の到達性と正規性から導く。

### 回帰検査

[NormalizerBoundary.lean](../../Tests/NormalizerBoundary.lean) は Surface の依存関係と未検査の自己適用を、
[CheckerTotalLayerTests.lean](../../research/CheckerTotalLayerTests.lean) は証明書から判定器への依存を検査する。
[m1_audit_paths.py](../../research/scripts/checker/m1_audit_paths.py) はビルドした現存モジュールの生成 C に
旧関数の直接参照がないことと、M1 の入口が Direct を使うことを確認する。間接呼び出しの網羅的な証明ではない。

```sh
lake build yuta Tests Research Yuta
lake build Research
python3 Tests/one.py
python3 Tests/ecosystem.py
```
