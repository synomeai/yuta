# M1-N6　型と使用量の同時導出

[空環境からの監査](m1-audit.md) に続き、項の受理と簡約後の保証を調べた。
[導出と保存の証明](../../research/CheckerTotalUnified.lean) と [反例・有限試験](../../research/CheckerTotalUnifiedTests.lean) を
`lake build Research` で再検査できる。

## 一つの導出から二つの情報を得る

\[
  \Delta;\Gamma \vdash t : A \triangleright u
  \quad\Longleftrightarrow\quad
  \mathrm{Judges}(\Delta,\Gamma,t,A) \land
  \mathrm{Allow}(\Delta,\Gamma,\mathrm{true},t,u).
\]

左辺を Lean の `Unified` とした。内部の `Joint`、`JointArgs`、`JointArms` は相互帰納的に定義した。
例えばラムダの規則は、引数型に対する共有許可、型注釈と本体の導出、束縛変数の使用条件、何度も呼べる場合の自由変数の捕捉条件を要求し、外側に本体の使用量の先頭を除いたものを返す。
適用は関数の使用量と、引数モードの重みを掛けた引数の使用量を足す。
型注釈や添字も検査するので内部には live の引数がある。
依存対を分解する際、型の導出で見た型と課金側で正規化した型は構文上異なり得る。
内部の二文脈がその差を表す。入口では両方とも Γ を渡す。

`Joint.project` は同時導出から二つの判断を取り出す。`fuse` は既存の型導出を帰納し、引数列と分岐列も含めて使用の証拠を対応づける。
`unified_iff` に環境監査の前提はない。`Head` などは既存の宣言的判断を参照する。
検査器への依存は LayerTests で検出する。

`accepts_unified` で要求判定にも接続した。受理にはさらに Built、文脈と期待型の整合性、文脈と期待型の共有条件、外側の予算適合が要る。
`uniqueOutputs` により Built の下で型は Join まで一意、使用量は関数として一意。
型の構文的一意性は `distinctTypes` が反証する。使用量の一意性は同じ項の同時導出についての結果で、変換同値な項の間や任意の Spends の証拠には拡張していない。

## 簡約で何を保存するか

`Account` は Judges、Spends、InBudget をまとめる。既存の
[ResourceSteps](../../Yuta/Kernel/UK3/ResourceSteps.lean) の証明から旧監査の仮定を分離し、スコープと大域名の一意性を Built から供給した。
`acceptedReduction` は受理された項からの任意の有限な Star 簡約で、同じ型と元の予算に合う使用量 v の存在を保証する。
v と元の u の間には各変数・各チャネルで次が成り立つ。

| u | Within が許す v |
|---|---|
| 0 | 0 |
| 1 | 1 |
| many | 0、1、many |

`strictBeta` では再利用可能な変数 y に対して、引数 x を使わない
`(λ (x : U₁) [reuse]. U₀) y → U₀` の両端が受理される。
元の課金は many、結果の課金は 0 となる。これは実際の実行回数を測るカウンタではない。
単なる減少だけでは線形の 1 が 0 になることも許すため、予算保存には足りない。
この静的保証を示すのに消費済み資源の状態は使わなかった。実行時の累積消費や外部効果は対象外。

## 置換と合成

`transportAccount` は型・変数像・線形性・大域参照・捕捉を満たす Assignment と、予算適合を移す Safe の下で置換先の使用量 F(u) を与える。
`composeAccount` は二つの置換を順に適用して G(F(u)) を得る。
`unsafeSubstitution` では線形変数一つの文脈を保ったまま、変数を閉じた U₀ に置換する。使用量を全て 0 に写す Assignment は成立するが、置換先で必須の一回が失われる。Safe を無条件に外せない。

## 反例探索と限界

五つの文脈モード、五つの引数モード、二つの呼び出しモード、未使用・複製・捕捉等の十三の本体、二つの実引数を直積した。
1,300 件のうち簡約前に受理された 224 件は全件が簡約後にも受理され、再計算した使用量も Within を満たした。32 件で少なくとも一成分が減少した。実引数の変数を対の両側に置く受理例は 2 件。簡約後だけ受理されたものは 366 件あった。

一般定理の到達点は Account。簡約先と置換先でも Unified が得られることは、その後 [N7](m1-preservation.md) で示した。
次に検証するのは、正規形上の Shareable、文脈の変換、非実行位置を含む Allow の置換安定性である。
