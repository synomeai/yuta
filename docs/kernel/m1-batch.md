# Phase A10　同時要求と合計予算

**結論**　同じ閉じた宣言環境と局所文脈で、互いの出力を参照しない非空の要求列を同時に検査できる。全出力を一緒に提供する場合を扱う。単一要求の判定と同じ型・共有・捕捉規則を用いる。

## 使用例

`import research.BatchAdmission` の下で次を実行できる。

```lean
open UK2
#eval show Bool from
  let a := Expr.univ 1
  let x : Binder := ⟨lin,a⟩
  Yuta.Decision.Total.checkBatch {} [x,x] [a,a] [.var 0,.var 1]
```

この例は true。文脈の二つの線形変数を二出力に分けて使う。各出力を一つずつ閉じると、もう一方の変数が余る。

| 文脈 | 出力 | 個別判定 | 同時判定 |
|---|---|---|---|
| 線形 x | x, x | 両方成功 | 二重使用で失敗 |
| 線形 x, y | x, y | 両方失敗 | 成功 |
| 再利用可能な x | x, x | 両方成功 | 成功 |

最初の二例は [BatchTests.lean](../../research/BatchTests.lean) の doubleUse と complementary で証明した。

## 宣言と判定

[EnvironmentAdmission.lean](../../research/EnvironmentAdmission.lean) の Factor は文脈の形成、期待型の形成、項の型、文脈と期待型の許可、項の使用量をまとめる。`factor_joint` は項の部分が `Joint d g g true t a u` と同値であることを示す。個々のラムダでの束縛や捕捉はここで検査する。

[BatchAdmission.lean](../../research/BatchAdmission.lean) の Factors は要求と回答を位置で対応させ、空列では使用量 0、先頭の追加ではその使用量と残りの和を返す。片方だけが空の場合の規則はない。

```text
BatchOK d g As ts =
  Built d ∧ As ≠ [] ∧
  ∃ u, Factors d g As ts u ∧ InBudget (resources d g) u
```

予算は局所変数と大域定義の双方を含む。二つのチャネルで使用義務と上限を同時に調べる。検査器は [AdmissionRealization.lean](../../research/AdmissionRealization.lean) の factorR を単一要求と共有し、環境・文脈の検査結果を同じ列の各出力に渡す。

| 入口または定理 | 保証 |
|---|---|
| checkBatch_iff | 任意の環境と列で checkBatch の成功と BatchOK が同値 |
| checkBatchIn_eq | Checked を再利用しても全監査と同じ結果 |
| singleton_eq | 一出力では accepts と同じ結果 |
| Factors.length、Factors.unique | 列長が一致し、Built の下で合計使用量は一意 |
| factors_append、append_iff | 同じ位置で列を分割・再結合できる。各部分の導出があれば合否は合計予算だけで決まる |
| checkNamed_iff | 名前付き提出は要求名が重複せず、提出名の列が順序込みで一致し、かつ BatchOK のときだけ受理 |
| batch_readmission | [N7](m1-preservation.md) により、出力を有限簡約しても再受理。全構文 |

利用側が要求の型列と名前を固定する。位置だけの checkBatch は同じ項を複数回提出できる。名前での欠落・重複・取り違えも拒否したい場合は checkNamed を使う。名前を並べ替える処理は行わない。

## 検証範囲

`lake build Research` で証明、判定器への依存、生成された C の旧評価経路を確認する。二変数のモード 5×5、二出力の候補 5×5 の計 625 通りを、独立に数えた使用回数と比較した。監査済み環境、順序を反転した両列、空列、列長不一致、不正な共有・捕捉、偽の環境、深い項も試験する。

判定の完全性は与えられた候補列についての結果である。候補の自動探索、後続の型が先行回答に依存する列、選択分岐、未解決の宣言、Surface や CLI の移行は範囲外。旧 Yuta.Term.checkBatch との一般的な互換性は仮定しない。
