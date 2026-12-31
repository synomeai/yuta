# UK の強正規化と無矛盾性の証明

UK3 の検査に通った項は必ず計算が終わり、矛盾は証明できない。その証明の内容と仕組みの記録である(2026-12-25、[UK-H6、UK-H7](../hypotheses.md#uk-h部分解の交換と引き継ぎ))。

## 結論

1. **検査に通った項は、どの順番で計算しても必ず止まる。** 変数、宇宙、Π、Σ、添字のある帰納族、大域参照を含む全構文が対象で、開いた項でもよい。
2. **矛盾は証明できない。** 構築子のない型の閉じた項は、どんな定義や帰納族を足した環境でも検査に通らない。
3. **閉じた項は、型に応じた値に必ず計算される。** 自然数の型の項なら、必ず 0 か、何かの次の数になる。
4. **対象は本物の規則である。** 型の規則は `Yuta.Metatheory.Judges`、検査は `Yuta.Term.Request.check`、簡約は UK2 のものを使った。核の規則は変えていない。

## 証明したこと

| 内容 | Lean の名前 |
|---|---|
| 検査に通った項は、定義の展開の前でも後でも強正規化する | `Yuta.Metatheory.checkedStrong` |
| 検査に通った項の定義を展開すれば、`Yuta.Term.computeAt` は十分な上限で必ず同じ正規形を返す | `Yuta.Metatheory.checkedHalts` |
| 検査に通った閉じた項は、型に応じた形の値に計算される | `Yuta.Metatheory.canonicity` |
| 構築子のない型の閉じた項は、検査に通らない | `Yuta.Metatheory.consistency` |
| 監査に通った環境で、整った文脈の上で型の付く、定義を展開した項は強正規化する | `Yuta.Metatheory.strongNormalization` |
| 検査に通った呼び出しでは、UK4 の実行と `Yuta.Term.computeAt` の両方が結果を返し、値が一致する | `Yuta.ProgramEvaluation.Agreement.settles` |
| 強正規化する項では、`Yuta.Term.computeAt` が有限の上限で結果を返す | `Yuta.Metatheory.SN.halts` |
| 正規形があるだけでは、`Yuta.Term.computeAt` は止まるとは限らない(型のない項の反例) | `Yuta.Metatheory.Discarded.neverHalts` |

`sorry` はなく、公理は `propext`、`Classical.choice`、`Quot.sound` だけである。

| ファイル | 内容 |
|---|---|
| [Strong.lean](../../Yuta/Kernel/StrongReduction.lean) | 一段の簡約、強正規化、未検査の自己適用の反例 |
| [Reducible.lean](../../Yuta/Kernel/Reducible.lean) | 型の解釈と、宇宙の階層 |
| [Families.lean](../../Yuta/Kernel/FamilyArguments.lean) | 帰納族の解釈 |
| [Elimination.lean](../../Yuta/Kernel/ReducibleElimination.lean) | 帰納族の除去 |
| [RegistryAudit.lean](../../research/RegistryAudit.lean) | 検査から宣言の登録順と型付けを取り出す |
| [OrderedDeclarations.lean](../../research/OrderedDeclarations.lean) | 大域定義の展開後に、項・引数・分岐・宣言をパラメータ数ゼロの規則へ移す |
| [FreshDeclarations.lean](../../research/FreshDeclarations.lean) | 予約名との衝突を避け、改名前の項に強正規化を戻す |
| [Fundamental.lean](../../Yuta/Kernel/FamilyFundamental.lean) | 多項の基本定理とその単項への特殊化 |
| [EnvironmentNormalization.lean](../../research/EnvironmentNormalization.lean) | 強正規化、停止、無矛盾性 |
| [NormalizationTests.lean](../../research/NormalizationTests.lean)、[ReducibilityTests.lean](../../research/ReducibilityTests.lean) | 実際に検査に通る例と、拒否される例 |

## 検査済みの項と抽象モデルの関係

`Yuta.Metatheory.checkedStrong` と `Yuta.Decision.Total.Foundation.expandedSN` は、ともに
`Yuta.Typing.Ordered.strongRegistered` を通じて `Yuta.Typing.strong` を使う。
Parameters は空文字を宣言中の族のために予約する。UK3 では空文字も有効な族名なので、
証明の中で全ての族名に同じ接頭辞を付ける。この操作は一段の簡約を保存するため、
改名後の項の強正規化から元の項の強正規化が従う。検査器の入力や実行経路には改名を加えない。

名前を変えずに解釈そのものを比較する場合は、空文字の族がないという仮定が要る。
[DeclarationModel.lean](../../research/DeclarationModel.lean) の `auditFundamental` はこの条件で
従来の意味論の結論を復元する。`reserved` は条件を外した場合の反例である。
任意の抽象モデルを扱う [旧基本定理](../../research/EnvironmentFundamental.lean) は独立に残した。
[OrderedDeclarationTests.lean](../../research/OrderedDeclarationTests.lean) で、検査済みの項についての
強正規化と解釈の対応が旧基本定理を経由しないことを証明項から検査する。

## 分からないこと

- **必要な上限の大きさ。** 十分大きい上限があることは示したが、その値を計算する方法は示していない。検査器の固定の上限を超えて拒否される項はありうる。
- **ソースについての保証。** `.yuta` から UK2 への変換の正しさは別の問題で、未証明である。
- **Lean 自体の無矛盾性。** 証明は Lean を信頼している。

## 必要なのは強正規化

`Yuta.Term.computeAt` は、適用の関数と引数の両方を値に評価してから本体へ進む。このため、後で捨てられる引数の計算にも入る。

たとえば `(λx. λy. x) A Ω` は、`Ω` を捨てれば `A` になる。しかし `Yuta.Term.computeAt` は `Ω` の計算に入り、終わらない(`Yuta.Metatheory.Discarded.neverHalts`)。`Ω` には型が付かないので、これは検査に通る反例ではない。

無矛盾性だけなら、正規形に届く計算の順番が一つあれば足りる(`Yuta.Metatheory.Canonical.emptyUnreachable`)。`Yuta.Term.computeAt` の停止も示すために、どの順番でも止まる強正規化を証明した。`Yuta.Metatheory.SN.halts` が両者をつなぐ。

## 証明の仕組み

型 `A` を、項の集まり `P` に対応させる関係 `Yuta.Metatheory.Interp` を作る。

- `A → B` に入るのは、`A` の項を渡すと必ず `B` の項を返す関数。
- `Type l` に入るのは、`l` より下の階層だけを使って解釈でき、それ自身も止まる型。
- Σ 型に入るのは、組に計算されるなら両成分がそれぞれの型の集まりに入る項。
- 変数で止まった型に入るのは、止まる項すべて。
- 計算して別の型になる型は、計算後の型と同じ解釈を持つ。

この集まりに入る項は止まる。そのうえで、型の付く項が自分の型の集まりに入ることを、型の規則に沿って示す。

UK 系に合う点は三つある。

- **変換が共通の簡約先で定義されている。** `Interp.join` 一つで `conv` と `View` を処理できる。`conv` は取り替え先の型が整っていることを求めないが、それでも証明は通る。
- **合流が証明済みである。** 解釈が一つに決まることは `Yuta.Metatheory.diamond` から出る。
- **項が型注釈を持つ。** 注釈も部分項として止まることを同時に示せる。

### 宇宙

`Type 0 : Type 1 : Type 2 : …` の階層 `l` は、Lean の自然数として渡す。解釈は `Expr → Prop` で、`Prop` は量化しても大きくならない。階層 `l` の定義は `l` より下の階層だけを使う再帰なので、循環しない。

`λ` の規則では、引数ごとに戻り型の階層が違ってもよいように、すべての階層を許す解釈 `Yuta.Metatheory.Means` を使う。階層の上限を探す必要がなくなる。

### 帰納族

帰納族に入るのは、止まる項のうち「構築子に計算されるなら、各欄が正しい集まりに入り、添字が共通の簡約先を持つ」ものである。この条件を満たす最小の集まりを `Yuta.Metatheory.Data` で作る。除去は、この集まりについての帰納法で処理する。

難しいのは、宣言中の族が自分自身を子として含むことである。次の区別で循環を避けた。

- **宇宙に入る族は、先に宣言したものだけにする。** 保存する欄の型は `Type 0` に属するので、先に宣言した族だけで解釈できる。
- **文脈では、宣言中の族も使える。** 子の欄の型は、この広い方の解釈で扱う。

族の解釈は宣言の順番に沿って一つずつ作る(`Yuta.Metatheory.model`)。監査に通った環境が必要な条件を満たすことは `Yuta.Metatheory.auditAdequate` で示した。

### 大域参照

定義をすべて展開し、大域表が空の環境で証明する。展開しても簡約の段は消えないので(`Yuta.Metatheory.Red.expand`)、展開前の項も止まる。

## 規則の点検

止まらない項を生むことが多い四つの形を、今の検査器が拒否することを試験で確かめた。

| 危ない形 | 今の規則 | 試験 |
|---|---|---|
| `Type l : Type l` | `Type l` は `Type (l+1)` にだけ属する | 拒否 |
| 小さい族に大きい型を保存する | 保存する欄と添字の型は `Type 0` に限る | 拒否 |
| 族が自分自身からの関数を保存する | 保存する欄は、先に宣言した族しか使えない | 拒否 |
| 帰納族の値で型を選ぶ | 除去の動機の値域は `Type 0` に固定 | 拒否 |

組の分解だけは、任意の階層に値を返せる。たとえば `(B, B)` から型 `B` を取り出せる。これは証明の対象に含まれており、停止性を壊さない。

証明は、族を `Type 0` に固定すること、除去の動機の値域を `Type 0` に限ること、子が直接の再帰だけであることを使っている。核のこれらの規則を緩めるときは、証明も見直す必要がある。

環境の監査は前提から外せない。監査なしでは `Yuta.Metatheory.Termination.insufficient` が反例になる。`Request.check` は監査を含むので、検査に通った項では常に満たされる。

## 先行研究

| 研究 | 対象と結果 | UK への当てはめ |
|---|---|---|
| [Liu・Chan・Weirich「Short and Mechanized Logical Relation for Dependent Type Theories」](https://electriclam.com/files/mltt.pdf)([コード](https://github.com/yiyunliu/mltt-consistency)) | Coq。可算個の宇宙と、型のない項の簡約による変換。無矛盾性と正規形の存在。強正規化ではない | 最も近い。型の解釈を `Prop` の帰納的関係で書く方法を使った |
| [Liu ほか「Algorithmic Conversion with Surjective Pairing」](https://electriclam.com/papers/conf.pdf)(POPL 2026) | Rocq。Π、Σ、宇宙、自然数。強正規化を証明。全体で約1万行、論理関係の部分は約1500行 | Σ の扱いの参考。UK に η はないので、大半を占める η の部分は要らない |
| [Abel・Öhman・Vezzosi「Decidability of Conversion for Type Theory in Type Theory」](https://www.cse.chalmers.se/~abela/popl18.pdf) | Agda。宇宙1つ。帰納再帰的定義を使う | Lean に帰納再帰がないため、そのままは使えない |
| [「Martin-Löf à la Coq」](https://arxiv.org/pdf/2310.06376) | Coq。約3万行。Π、Σ、自然数、等式、宇宙1つ。対象の宇宙が n 個なら、理論上 n+2 個のメタの宇宙を使う | 階層を有限に区切ることになるので採らない |
| [Barras「Sets in Coq, Coq in Sets」](https://jfr.unibo.it/article/download/1695/1316) | 集合論のモデル。宇宙の無限列には、対応する集合論の宇宙を仮定する | 仮定が増えるので採らない |

論文は要約と本文の抽出で確認し、証明を追試してはいない。調べた範囲では、一般の帰納族を含む強正規化を Lean で機械化した既存の実装は見つからなかった。網羅的な調査ではない。
