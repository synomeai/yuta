# M1-N1　燃料なしでどこまで判定できるか

**判定は条件付き成立。** UK-H7 の強正規化を使い、UK3 の型付けを全12構文で判定した。検査前の項をいきなり正規化すると止まらない例がある。先に部分項から型を合成し、正規化できる根拠が揃った比較だけを実行すれば、不正な入力にも答えられる。

## 何を受理するか

[decideType_iff](../../research/TelescopeDecision.lean) は、環境の監査に成功した証拠 `ok : d.audit true = .ok ()` から、任意の文脈 `g`、項 `t`、期待型 `a` について次を保証する。`asSig` は各宣言の名前と型を保ち、大域宣言を定数として扱う。

```lean
decideType ok g t a = true ↔
  Yuta.Typing.Formed (asSig d) g ∧
  Yuta.Typing.TypeOf (asSig d) g a ∧
  Yuta.Typing.Types (asSig d) g t a
```

監査前の環境も扱う `verifyComplete` は `Judges` を使う。監査済みなら `auditTyping` と `formed_iff` により、両方の記述から同じ判断が得られる。

`Formed` は文脈内の各型がそれより前の文脈で型になること、`TypeOf` はどれかの宇宙に属することを表す。文脈が既に形成済みなら `complete`、空環境・空文脈なら追加の証明なしで `closedComplete` が使える。どの場合も入力項の型付け証明は要求しない。

| 段階 | 証明したこと | 実装 |
|---|---|---|
| 正規化 | `SN t` があれば、[整礎再帰](m1-direct-normalization.md) で `nf` を計算する。十分な上限があることは証明にだけ使う(`Yuta.Metatheory.Compute.ends`、UK-H23)。旧 `norm` が成功したときの値とは常に一致する | [Normalize](../../Yuta/Kernel/Conversion.lean) |
| 変換 | 両辺が強正規化するなら正規形の一致と `Join` は同値。到達可能性と正規形であることも示す | [Conversion](../../Yuta/Kernel/Conversion.lean) |
| 型合成 | `Answer.yes` は型と導出と型の形成を、`no` はどの型も付かない証明を返す。型の一意性から別の期待型との比較を正当化する | [TypeDecision](../../research/TypeDecision.lean) |
| 宣言と文脈 | 引数を順に代入し、分岐の要求を生成する。構文の大きさで再帰し、文脈・期待型・項を検査する | [Schema](../../research/ArgumentDecision.lean)、[EnvironmentInference](../../research/EnvironmentInference.lean) |

大域名を残す比較と、定義を展開した後の正規化を区別する。Bit の定義 zero は前者では名前のまま、後者では第0構築子になる。UK-H17 で扱う実装の速度や本番への切り替えは今回の判定に含めない。

## 反例と残る前提

1. 自己適用 Ω は強正規化しない。従って `nf` 自体の定義域を生の全項には広げられない。型判定器は Ω を拒否できる。
2. `fake = (λ _ . Type₁) Ω` は外側を簡約すると Type₁ になる。このため変換規則から `Type₀ : fake` は導けるが、Ω を内部に持つ fake は強正規化せず、型として形成できない。`targetRequired` は導出が存在しても `closed` が拒否することを証明する。
3. `opaqueReuse` は抽象型の値を再利用可能と指定する Π 型。型付けと予算条件は `reuseJudgment` で成立するが、共有の根拠がなく `Request.check` は実行時に拒否する。完全性を本番の受理へ広げるには共有や捕捉などの制約を仕様に含める必要がある。
4. `Schema` は大域型、添字とフィールドの依存する引数型、構築結果、除去の動機・各分岐・結果が正しく形成されるという環境の性質。[SchemaEnumeration](../../research/SchemaEnumeration.lean) では添字・フィールドがなく大域型が形成済みの場合に導いた。[N2](m1-admission.md) で依存する宣言を含めて閉じた環境の監査から導出した。既存の環境監査にも燃料が残る。

## 再現

リポジトリのルートで `lake build Research` を実行する。Lean のビルド、警告のエラー化、主要定理の公理の表示、[実行試験](../../research/TotalDecisionTests.lean) を含む。実験タグは `archive/M1-N1`。

Bit 環境の正負24件に加え、開いた項、不正な文脈、分岐・組の簡約、大域展開、共有拒否を検査する。恒等関数を128段重ねた期待型と Π を540段重ねた項では、`computeAt 96` と `infer 512` が燃料切れになること、この判定が成功すること、UK-H17 の後の `Yuta.Term.same` と `Request.check` も成功することを確認する。停止証明は実行時間や物理メモリの上限までは保証しない。
