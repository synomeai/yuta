# 評価と正規化の実装はいくつ要るか

2026-12-25、UK-H23。項を計算する実装が5つあった。役割が同じものはまとめ、違うものは対応を証明した。

| 実装 | 役割 | 判断 |
|---|---|---|
| `UK2.compute` | 環境と、変数で止まった値による正規化。型の比較と `--run` で使う | Surface の従来経路と互換性証明に残す |
| `UK3.Closed` | 閉じた項だけの環境評価 | `compute` の特別な場合。UK-H17 で削除 |
| `M1.Total.nf` | 停止の証明を受け取り、固定上限なしで正規形を返す | [Direct](m1-direct-normalization.md) で内部燃料・再試行も撤廃。M1 の共通実装 |
| `Surface.Machine` | 実行時に消えるものを省いたコードと、その実行機械 | 役割が違うので残す。結果が `compute` と一致することを証明した |
| `UK4` | 一階の関数のコンパイラと機械。以前の処理系の実行に使っていた | 今は消せない。下の「UK4 について」 |

## 証明したこと

| 内容 | Lean の名前 |
|---|---|
| 強正規化する項では、上限を十分大きくすれば `compute` が必ず結果を返す | `UK3.Compute.ends` |
| 検査に通った項は、開いた項でも、そうなる | `UK3.checkedComputes` |
| 燃料なしの正規形 `nf` は、`UK2.computeAt` が結果を返せばそれと一致する | `M1.Total.agrees` |
| `Surface.Machine` と `compute` がどちらも結果を示せば、同じ結果である | `Surface.Machine.agrees` |

どれも `sorry` はない。公理は `propext`、`Classical.choice`、`Quot.sound` だけ。

`ends` は、`compute` の再帰の呼び出しが、呼び出し元の項の簡約先か部分項だけを扱うことから出る。その順序は、強正規化する項では整礎である(`UK3.SN.below`)。

`Surface.Machine.agrees` は型付けを仮定しない。機械が省いた値はどの値とも対応し、核の計算が止まった値もどの値とも対応するとみなす。どちらも、示せる結果の中には残らない。

## まだ言えないこと

- **固定の上限 `UK2.limit = 2^40` で足りること。** `ends` が保証するのは、項ごとに十分な上限があることだけである。尽きれば拒否になり、誤った受理にはならない。
- **検査に通った呼び出しで、`Surface.Machine` が必ず結果を返すこと。** 使用量の検査から「実行時に無い値は読まれない」を導く必要がある。`UK4` にはこれに当たる `UK4.Agreement.complete` がある。

## Surface.Machine の変更

命令とコードの形は変えていない。証明できるように、停止しない可能性のある定義(`partial`)を、深さの上限を受け取る定義に替えた。

拒否を1つ加えた。組の、実行時に残るはずの部分に値がないとき、以前は黙って省いた結果を示した。核の結果と違うので照合で止まっていたが、今はその場で止まる。

## UK4 について

`UK4` は `Surface.Machine` の一階の部分に当たるが、次の理由でまだ消せない。

1. 上の `complete` に当たる定理が `Surface.Machine` にない。
2. 増分コンパイルの再利用(`UK4.Increment`、`UK4.Dependencies`)は、`UK4.gen` が読む宣言についての定理で、`Surface.Machine` に対応するものがない。`M1.Dependence` と `M1.Refinement` が使っている。

以前の処理系 `yuta-old` は 2026-12-25 に外した(UK-H22)。`UK4` の定理は、どの構文から作った環境にも使えるように、検査済みの環境([UK35.Project](../research/UK35/Project.lean))だけを前提にする形へ言い換えた。`yuta` のコマンドは `UK4` を使わない。1 を示せば、残る理由は 2 だけになる。

## 正規形の証明書

2026-12-26。旧 `UK2.norm` とその燃料の単調性を扱ったモジュールを削除した。
[Normalization.lean](../research/UK2/Normalization.lean) の `UK3.NormalForm t` は次の三つだけを持つ。

| フィールド | 意味 |
|---|---|
| `term` | 結果の項 u |
| `reached` | `Star t u`。有限回の簡約で t から u に到達する |
| `stable` | `normal u = true`。どの位置にも簡約が残らず、大域名も残らない |

`NormalForm.unique` は二つの証明書の結果が一致することを合流性から示す。
`Replay` は展開後の項に対するこの証明書に、入力と結果の検査証拠を加える。
[NormalContract.lean](../research/M1/NormalContract.lean) の `normalCertificate` は検査済みの要求から
内部燃料と再試行なしで同じ型の証明書を作る。`certificateAgrees` はどの成功した
`Result` とも結果が一致することを示す。大域名を残す一般の `nf` には
`Star` と既約性からなる `M1.Total.Normalizes` を使う。

### 計算方法と停止条件

[Compute.lean](../research/UK2/Compute.lean) の `evalLayer`、`dispatchLayer`、`readLayer` が
評価、除去、読み戻しの規則を一度だけ定義する。未検査の項を扱う `computeAt` は深さを制限し、
[Direct.lean](../research/M1/Direct.lean) は停止性から得た整礎再帰で同じ規則を実行する。
Surface の従来の型検査と予算指定の `replay` は前者を使う。
評価順序が変わったため、旧実装と同じ数値で成功する保証はない。

[Termination.lean](../research/UK3/Termination.lean) の `Total` は正規形へ到達する経路の存在を表す。
未検査の項では捨てられる引数の計算が発散しうる。検査済みの項には
`checkedStrong` と `Compute.ends` を適用して、十分な深さでの計算成功を別に証明する。

[Observation.lean](../research/UK3/Observation.lean) の `earlyEq` は強正規化する項で、
十分な深さから先の全ての早期観測が、任意の投影予算で正規形の投影と等しいことを示す。
早期観測と全正規化の必要な深さは別々に扱う。`Machine.lower` は早期観測と対応し、
`Machine.compile` は全正規化後のデータを命令に変換する。
[UK35 の実行](../research/UK35/Execution.lean) では、データ経路が証明書の結果を直接使うため
再正規化は不要になった。動的経路の正しさも証明書の到達性と正規性から導く。

### 回帰検査

[NormalizerBoundary.lean](../Tests/NormalizerBoundary.lean) は Surface の依存関係と未検査の自己適用を、
[LayerTests.lean](../research/M1/LayerTests.lean) は証明書から判定器への依存を検査する。
[m1_audit_paths.py](../Tests/m1_audit_paths.py) はビルドした現存モジュールの生成 C に
旧関数の直接参照がないことと、M1 の入口が Direct を使うことを確認する。間接呼び出しの網羅的な証明ではない。

```sh
lake build yuta SurfaceTests UK2Review UK25Review UK3Review UK35Review UK4Review UKModelReview MachineReview M1Review M1TotalReview SignatureReview RefinementReview
bash Tools/verify-uk3.sh
bash Tools/verify-total.sh
python3 Tests/one.py
python3 Tests/ecosystem.py
```
