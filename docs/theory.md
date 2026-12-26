# 理論の地図

yuta の数学的な部分を、基本の定義、判定規則、主定理の順に並べる。後の節は前の節を使う。証明の説明は各節の「詳しい文書」にあり、ここでは何が示されていて何が示されていないかだけを書く。

仮説と実験の結果は [仮説と検証結果の一覧](hypotheses.md)、完成の条件は [yuta v5 の完成条件と実装順序](v5-completion.md)、探索の考え方は [数学的な研究から本体設計へ](math.md) にある。

## 読み方

| 状態 | 意味 |
|---|---|
| 定義 | 証明の対象になる定義や規則 |
| 証明済み | Lean の定理。前提は「検査に通った」「環境の監査に通った」など、検査器が自分で確かめるものだけ |
| 仮定付き | Lean の定理。ただし検査器が保証しない前提が要る。前提は表に書く |
| 未証明 | 定理がない。実験で確かめた場合はそう書く |

証明済みと仮定付きの定理に `sorry` はなく、使う公理は Lean の標準のものだけである(2026-12-25 に確認)。

## どの核についての結果か

核は UK の1本である。場所は `research/UK2`、`UK3`、`UK25`、`UK35`、`UK4`、`UKModel`。2026-12-26 から、`yuta` の受理の判定は、同じ項に対して宣言を1本の列として検査する `research/Parameters` が行う([UK-H27](declarations.md))。この地図の §1〜§10 は、宣言を2つの一覧で持つ `UK2.Env` についての定理である。以前は `YutaCore` という別の核(旧核)もあり、2026-12-25 に [外した](uk-migration.md)。

UK2 は構文と検査器、UK3 はその性質の証明、UK3.5 は検査結果の再利用、UK4 は一階の関数の実行と増分コンパイル、UKModel は部品を置換で埋めることの証明を担当する。`yuta --run` が使う実行機械は `Surface/Machine.lean` にある。名前は違うが、対象の項は同じ `UK2.Expr` である。§1〜§10 と §12 は UK、§11 は外した旧核について書く。

K2、K7、K10 は旧核より前の試作である。その結果は [K2](k2.md) などの各文書にあり、この地図には含めない。

## 全体の一本の道

後の段は前の段だけを使う。矢印の向きは Lean の定理が実際に参照している向きと同じで、取り出し方は依存の一覧(定数ごとの参照)による。

| 段 | 内容 | 前の段から使うもの | 主定理 |
|---|---|---|---|
| 0 | 使用量の代数。`D = Q × Q`、加法、`ρ·`、順序 `Within`、分岐の合計 `Bill` | なし | `Linear.bill` |
| 1 | 構文と2つの作用。代入 `σ` とシグネチャの射 `θ` | なし | `fusion`、`confluence` |
| 2 | 判断。型 `d;g ⊢ t : a`(`Judges`)、使用量 `t ▷ u`(`Spends`)、共有の印(`Evident`) | 0、1 | `sound`、`counts`、`inferEvident` |
| 3 | 作用の定理。`t ↦ (θ·t)[σ]` が3つの判断を保つ | 2 | `acts`、`carry`、`Evident.move`、`Evident.sub` |
| 4 | 簡約が3つの判断を保つ | 3、`confluence` | `multiType`、`Usage.multiFrom`、`Evident.reduce` |
| 5 | 論理関係。強正規化、標準形、無矛盾性 | 3、4 | `strongNormalization`、`canonicity`、`consistency` |
| 6 | 判定可能性。最小の使用量と、受理の必要十分条件 | 4、5 | `exactConversion`、`chargeLeast`、`accepts_iff`、`account_iff` |
| 7 | 受理が保たれること | 3、4、6、8 | `readmission`、`RequestOK.fill`、`linkedRequest`、`production` |
| 8 | 接続と穴埋め。段3の `θ` の例 | 3 | `weaveSound`、`weaveShares`、`Filled.preserves` |
| 9 | 実行と核の計算の一致 | 4、5 | `Surface.Machine.runs`、`UK4.Agreement.settles` |
| 10 | 部品の交換。状態機械の模型の上の理論 | なし | `Sim.compose`、`exchange`、`linearClients`、`copyingClients` |
| 11 | 隠した型のパラメトリシティ。型を関係として読み、段10の交換を yuta の項である利用側に広げる | 1、2 | `Many.abstraction`、`Many.interchange` |

弱化、代入、大域定義の展開、穴埋め、接続は、段3の `(θ,σ)` の選び方の違いである。型の側は `acts`、使用量の側は `carry` の、それぞれ1回の帰納法から全部を導く。使用量の側では、重み付きの和 `F` が `Linear`(零、和、`ρ·`、`Bill` を保つ)であることだけを使う。

## 1. 構文と置換

| 内容 | Lean の名前 | 状態 |
|---|---|---|
| 項。宇宙、変数、Π、λ、適用、Σ、組、分解、大域参照、帰納族、構築子、除去の12種 | `UK2.Expr` | 定義 |
| 変数への項の割り当てと、その適用 | `UK3.Sub`、`UK3.run` | 定義 |
| 変数の付け替えを二度行うことと、合成して一度行うことは同じ | `UK3.fusion` | 証明済み |
| 代入を二度行うことと、合成して一度行うことは同じ | `UK3.runRun`、`UK3.runSub` | 証明済み |
| 弱めた項に代入すると元に戻る | `UK3.cancel` | 証明済み |
| 組を分解する型への代入が、組そのものへの代入と一致する | `UK3.unpack_expose` | 証明済み |

詳しい文書: [置換](uk3-substitution.md)

## 2. 計算

| 内容 | Lean の名前 | 状態 |
|---|---|---|
| 先頭の一段の計算(β、組の分解、除去) | `UK2.step` | 定義 |
| 上限回数付きの正規化 | `UK2.computeAt` | 定義 |
| 並行簡約、その繰り返し、共通の簡約先を持つこと | `UK3.Par`、`UK3.Star`、`UK3.Join` | 定義 |
| 正規化の結果は、簡約を繰り返して届く | `UK3.Compute.star` | 証明済み |
| 一段の並行簡約で分かれても合流する | `UK3.diamond` | 証明済み |
| 何段で分かれても合流する | `UK3.confluence` | 証明済み |
| 共通の簡約先を持つ正規形どうしは等しい | `UK3.Join.unique` | 証明済み |
| 上限を増やしても結果は変わらない。上限が違っても、結果が出れば同じ | `M1.Direct.computeMore`、`UK3.Compute.agrees` | 証明済み |

詳しい文書: [簡約](uk3-reduction.md)

## 3. 使用量

| 内容 | Lean の名前 | 状態 |
|---|---|---|
| 0回、1回、複数回の3値と、その足し算・掛け算 | `YutaUsage.Q` | 定義 |
| 論理上の使用と実行時の使用の組 | `YutaUsage.D` | 定義 |
| 使い方の指定と、使用量がそれに収まること | `YutaUsage.Mode`、`YutaUsage.Fits` | 定義 |
| 項が変数をどれだけ使うか | `UK3.Spends` | 定義 |
| 使用量の全体が文脈の指定に収まること | `UK3.InBudget` | 定義 |
| 1つの除去の合計 `k` が枝の使用量に合うこと。どの枝も `k` に収まり、`k` がちょうど1回なら1回使う枝がある | `UK3.Bill` | 定義 |
| 重み付きの和は `Bill` を保つ | `UK3.Linear.bill` | 証明済み |
| 検査器が計算する合計は、`Bill` を満たすもののうち `Within` で最小 | `M1.Total.chargeLeast` | 証明済み |
| 枝が収まることだけを条件にしても、0、1、複数回の階数では同じ合計が最小 | `UK3.leastCharge` | 証明済み |
| 枝が収まるだけで合計を決めると、使わない変数に1回の使用を課せる | `M1.Total.paysLoose` | 反例。`Bill` の2つ目の条件が要る理由 |

詳しい文書: [使用量の代数](grade-contracts.md)、[UK3.G1〜G9](uk3g1-9.md)

## 4. 宣言と環境

| 内容 | Lean の名前 | 状態 |
|---|---|---|
| 帰納族の宣言。構築子の欄は「子」か「保存する値」 | `UK2.Family`、`UK2.Row`、`UK2.Field` | 定義 |
| 宣言の登録と、環境全体の監査 | `UK2.declare`、`UK2.declareData`、`UK2.Env.audit` | 定義 |
| 監査に通った環境では、宣言に未束縛の変数がない | `UK2.Env.auditScoped` | 証明済み |
| そのような環境の宣言は、置換で変わらない | `UK3.signature` | 証明済み |

子の欄は宣言する族そのものに限る。負の位置や、別の型の中に入れ子になった再帰は書けない。

## 5. 型の判定規則

判定は `UK3.Judges d g t a` と書き、「環境 `d` と文脈 `g` のもとで、項 `t` は型 `a` を持つ」と読む。使用量は `UK3.Spends` が別に扱う。

| 規則 | 内容 |
|---|---|
| `var`、`global` | 変数と大域参照は、宣言された型を持つ |
| `univ` | `Type l` は `Type (l+1)` に属する |
| `pi`、`sigma` | 両側の階層の大きい方に属する |
| `lam`、`app` | 関数を作る。関数に引数を渡すと、戻り型に引数を代入した型になる |
| `pack`、`split` | 依存する組を作る。両方の成分を一度に取り出す |
| `fam`、`intro` | 帰納族は `Type 0` に属する。構築子は宣言どおりの引数を取る |
| `elim` | 構築子ごとに枝を一つ持つ。どの子で再帰するかは枝ごとに選ぶ。再帰した子は、何度でも使えるものなら結果と一緒に使え、そうでなければ型の中でだけ使える([理由](kept-parts.md))。動機は、任意の階層 `Type l` の型を返してよい([大きな除去](large-elimination.md)) |
| `conv` | `UK3.Converts` で結ばれる型に取り替えてよい |

引数の列は `UK3.Inst`、除去の枝は `UK3.Methods` が判定する。規則はすべて [Judgment.lean](../research/UK3/Judgment.lean) にある。

| 内容 | Lean の名前 | 状態 |
|---|---|---|
| 型の取り替えで結ばれる項は、共通の簡約先を持つ | `UK3.Converts.meaning` | 証明済み |
| 項の型は、共通の簡約先を持つことを除いて一つに決まる | `UK3.typeUnique` | 証明済み |

## 6. 検査器の正しさ

要求 `UK2.Request` は、文脈と求める型の組である。

| 内容 | Lean の名前 | 状態 |
|---|---|---|
| 型の推論、要求の検査、検査に通った解 | `UK2.infer`、`UK2.Request.check`、`UK2.Solution` | 定義 |
| 推論が成功すれば、§5の規則で型が付く | `UK3.sound` | 証明済み |
| 検査に通れば、求めた型が付く | `UK3.checkedType` | 証明済み |
| 検査に通れば、使用量も文脈に収まる | `UK3.inventory` | 証明済み |
| 検査に通ることと、使用量を計算できて収まることは同じ | `UKModel.Unification.acceptance` | 証明済み |
| 検査に通った解は、環境、型、使用量のすべてを満たす | `UKModel.Unification.sound` | 証明済み |
| 固定した推論上限で、正しい要求をすべて受理する | `M1.Total.Trials.everyLimit`、`productionGap` | **反証**。任意の固定上限に対して深い Π 型の反例がある |
| 監査済み環境で型判定と文脈・期待型の形成および型付けが同値 | `M1.Total.auditedSchema`、`decideType_iff` | 証明済み。環境監査から Schema を導出 |
| 強正規化する項の一意な正規形を内部燃料なしで得る | `M1.Total.nfSpec`、`uniqueNF`、`interchangeable` | [直接正規化](m1-direct-normalization.md)。全生項への一般化は Raw.noRaw が反証 |
| 監査済み環境で型・資源・共有・捕捉を合わせた Admits と新検査器の受理が同値 | `M1.Total.acceptIn_iff`、`accept_iff`、`soundAcceptance` | 証明済み。環境の監査には既存の上限が残る |
| 空環境から正しく拡張したことと、固定上限なしの閉じた監査が成功することは同値 | `M1.Total.audit_iff`、`Built.valid` | 証明済み。ValidEnv だけでは定義内部の共有条件が不足する |
| 新しい監査を含む受理と Built ∧ Admits が同値 | `M1.Total.accepts_admits`、`checkIn_iff` | 証明済み。[N5](m1-audit.md) では監査の固定上限も不要。CLI は従来の経路 |
| 同時要求の成功と BatchOK が同値。一出力では accepts と一致 | `M1.Total.checkBatch_iff`、`singleton_eq` | [A10](m1-batch.md) で証明済み。共通文脈の独立な非空要求列 |
| 検査済み先頭列から後続の最弱条件を計算し、一括判定と同じ合否を得る | `M1.Total.exactPart`、`finish_eq`、`stagedBatch` | [Phase B](phase-b.md) で証明済み。A10 の共通文脈と位置順の列 |
| 型と使用量の同時導出は Judges ∧ Allow と同値。受理からの有限簡約で型・予算・Within が保存される | `M1.Total.unified_iff`、`acceptedReduction` | [N6](m1-unified.md) で証明済み |
| 資源の全分岐試験を保存することと Within は同値 | `M1.Total.within_iff_clients` | [N7](m1-preservation.md) で証明済み |
| 統合判断が予算内で成り立つことと、共有の印、型、`Spends`、予算が別々に成り立つことは同値 | `M1.Total.account_iff` | 証明済み。`Built` な環境と、形成された文脈 |
| 受理された項を何段簡約しても、同じ要求に受理される | `M1.Total.readmission` | 証明済み。全構文 |
| 穴を残して受理された要求は、穴を埋めた後も受理される | `M1.Total.RequestOK.fill` | 仮定付き。埋めた環境が `Built`、未知の型を elim しない、共有の印を保つ(`Marks`)、予算を保つ。印の条件が要ることは反例 `marksNeeded` |
| 本番の検査器が通した要求は、`accepts` も通す | `M1.Total.production` | 証明済み。環境の監査も含む(`auditBuilt`)。逆は固定の上限では偽(`productionGap`) |

UK-H17 で以前の推論512段、型の比較96段の制限が緩和された。推論の固定上限の反例は、比較に使う `UK2.compute` の停止性とは独立である。`UK2.compute` は、検査に通った項では、十分な上限で必ず結果を返す(`UK3.checkedComputes`)。新検査器は研究用だが、本番が通したものは必ず通す(`production`)ので、受理について示した定理は本番の受理にも使える。[燃料なしの型判定](m1-fuel-free.md)、[統合判断と検査器](m1-admission.md)

## 7. 代入と部品の合成

| 内容 | Lean の名前 | 状態 |
|---|---|---|
| 代入とシグネチャの射の作用は型を保つ。次の `weaken`、`substitution`、`Morphism.typed` はこの系 | `UK3.acts` | 証明済み |
| 同じ作用は、重み付きの和にした使用量を保つ。`weakenUse`、`spendSub`、`Morphism.spends` はこの系 | `UK3.carry` | 証明済み |
| 同じ作用は共有の印を保つ | `UK3.Evident.move`、`UK3.Evident.sub` | 証明済み |
| 文脈に変数を足しても型は保たれる | `UK3.weaken` | 証明済み |
| 型の合う代入は型を保つ | `UK3.substitution`、`UK3.checkedSubstitution` | 証明済み |
| 使用量も合う代入なら、型と使用量の両方を保つ | `UK3.conservation`、`UK3.preservation` | 仮定付き。代入の型と使用量が合うこと |
| どんな使用量でも収まるためには、行列の端点の条件が必要 | `UK3.necessary` | 証明済み |
| 合う代入どうしを合成しても合う | `UKModel.Unification.composeAssignments` | 証明済み |
| 二段に分けて部品を埋めても、型と使用量を保つ | `UKModel.Unification.staged` | 仮定付き。各段の代入が合うこと |
| シグネチャの射(代入、穴埋め、定義の展開、部品の接続)は型と使用量を保つ | `UK3.Morphism.typed`、`UK3.Filled.preserves` | 仮定付き。[射の条件](uk-substitution.md#射であるための条件) |
| 部品の検査と接続の条件が通れば、つないだ環境の全部の定義に型が付き、使用量の条件も成り立つ | `UK3.surveySound`、`UK3.weaveSound` | 証明済み |
| つないだ環境でも、何回でも使える束縛は全部、共有の根拠を持つ | `UK3.weaveShares` | 証明済み |
| つないだ環境は、再監査なしで `Built` である | `M1.Total.linkedBuilt` | 証明済み。使用回数を数えない法則を含まない環境 |
| 部品の側で、穴を残して受理された要求は、つないだ後も受理される | `M1.Total.linkedRequest` | 仮定付き。未知の型を elim しない、大域の使用量が予算に収まる |
| 穴を1つ埋めるときは、中身を穴の型に対して検査するだけでよい | `UK3.fillOneSound` | 証明済み |
| 共通の未完成シグネチャで別々に検査した中身は、どの順に合わせても同じ項になり、型と使用量を保つ | `UK3.anyOrder`、`UK3.Merged.accepted` | 仮定付き。循環しないこと、未知の型を elim しないこと、環境の `Signature`。[穴を埋める順序](uk-hole-order.md) |
| 部品の操作が1つの置換で表せることと、後からの結合と順序を入れ替えられることは同値 | `M1.Wiring.characterize` | 証明済み |
| 引数の列を途中で分けて検査しても、まとめて検査した結果と同じ | `UKModel.Unification.cutArgs` | 証明済み |

詳しい文書: [置換](uk3-substitution.md)、[部分解の引き継ぎ](uk-handoff.md)、[共通の判断と境界](uk-unification.md)

## 8. 計算しても型と使用量が保たれること

| 内容 | Lean の名前 | 状態 |
|---|---|---|
| 除去を一段計算しても、型と使用量を保つ | `UK3.iotaPreservation`、`UK3.iotaSafety` | 証明済み |
| 何段計算しても型を保つ | `UK3.multiType`、`UK3.checkedMulti` | 証明済み |
| 何段計算しても、使用量は増えず、文脈に収まる | `UK3.multiSafety` | 証明済み |
| 正規化の結果についても同じ | `UK3.normSafety` | 証明済み |
| 何段計算しても、共有の印は残る | `UK3.Evident.reduce` | 証明済み |
| 大域参照を定義に置き換えても型を保つ | `UK3.Delta.auditedExpansion` | 証明済み |
| 置き換えた後に計算しても型を保つ | `UK3.Delta.expandedMulti` | 証明済み |

詳しい文書: [簡約](uk3-reduction.md)、[資源保存と停止性](uk3-execution.md)

## 9. 停止性と矛盾しないこと

| 内容 | Lean の名前 | 状態 |
|---|---|---|
| 検査に通った項の正規化が結果を返せば、それは正規形である | `UK3.checkedNormal` | 証明済み |
| 停止の判定に通った項は必ず止まる | `UK3.Termination.certified` | 証明済み |
| 検査と停止の判定の両方に通れば、止まり、型と使用量を保つ | `UK3.Termination.certifiedSafety` | 証明済み |
| 構築子のない型を持つ閉じた項は、構築子の形の値に評価されない | `UK2.emptyBoundary` | 証明済み |
| 強正規化する項では、`UK2.computeAt` が有限の上限で結果を返す | `UK3.SN.halts` | 証明済み |
| 定義を展開した型の付く項は、どの順で計算しても必ず止まる(強正規化) | `UK3.strongNormalization` | 仮定付き。環境が監査に通り、文脈の各型にも型が付くこと |
| 検査に通った項は、定義の展開の前でも後でも、どの順で計算しても必ず止まる | `UK3.checkedStrong` | 証明済み |
| 検査に通った項の定義を展開すれば、`UK2.computeAt` は十分な上限で必ず正規形を返す | `UK3.checkedHalts` | 証明済み |
| 強正規化する項どうしでは、正規形が一致することと、型変換でつながることは同じ | `M1.Total.exactConversion` | 証明済み |
| 強正規化する項の正規形は、`UK2.computeAt` が結果を返せばそれと一致する | `M1.Total.agrees` | 証明済み |
| 検査に通った閉じた項は、型に応じた形の値に必ず計算される | `UK3.canonicity` | 証明済み |
| 型の付く閉じた正規形は、型に応じた形をしている(Π なら λ、Σ なら組、帰納族なら構築子、宇宙なら型) | `UK3.Canonical.value` | 証明済み |
| 検査に通った閉じた項は、定義を展開して正規形に届けば、その形をしている | `UK3.Canonical.checkedValue`、`reachedValue` | 証明済み |
| 構築子のない型として検査に通った閉じた項は、どの順で計算しても正規形に届かない | `UK3.Canonical.emptyUnreachable`、`emptyDiverges` | 証明済み |
| 構築子のない型として検査に通った閉じた項は、停止の判定に通らない | `UK3.Canonical.certifiedEmpty` | 証明済み |
| `UK2.equality` で作る等式の型に閉じた正規形の証明があれば、両辺は共通の簡約先を持つ | `UK3.Canonical.equalityValue` | 証明済み |
| 構築子のない型の閉じた項は、検査に通らない(無矛盾性) | `UK3.consistency` | 証明済み |
| 監査に通った環境で、何も消費しない検査は、構築子のない型の閉じた項を受理しない | `UK3.unspentConsistency` | 証明済み |
| 監査に通った環境で、異なる構築子の間の等式に閉じた証明はない | `UK3.apart` | 証明済み。添字のない型の等式だけ |
| 監査をしていない、つないだ環境でも、閉じた項は値になり、構築子のない型に項は付かない | `UK3.Good.canonical`、`UK3.Good.consistent` | 証明済み |

停止の判定 `UK3.Termination.certifies` は、通れば止まると言えるが、止まる項をすべて通すわけではない。`checkedHalts` により、検査に通った項ではこの判定がなくても停止が分かる。ただし、必要な上限の大きさを前もって計算する定理はない。

ここでの正規形 `UK2.normal` は大域参照を含まない。`UK2.computeAt` は大域参照を展開しないので、定義を展開せずに計算すると `global "c"` のまま止まることがある。これは構築子の形ではないため、展開は省けない。

無矛盾性は、停止と閉じた正規形の形から導いた。構築子のない型の閉じた項があるとすれば、それは計算が終わらない項に限られる(`emptyDiverges`)。検査に通った項は必ず止まるので、そのような項はない。環境に足した定義や帰納族は、監査に通っている限り何でもよい。これは Lean の中での証明であり、Lean 自体が矛盾しないことに依存する。

詳しい文書: [強正規化と無矛盾性の証明](uk-normalization.md)、[使用回数を数えない法則](uk-uncounted.md)

## 10. 実行と再利用

| 内容 | Lean の名前 | 状態 |
|---|---|---|
| 正規化してから値を読むことと、計算しながら読むことは一致する | `UK3.Observation.earlyEq` | 証明済み |
| 型の比較と照合に使う `UK2.compute` の結果には、核の簡約で届き、結果は正規形である | `UK3.Compute.correct` | 証明済み |
| 異なる深さの `UK2.computeAt` がどちらも結果を返せば、同じ項になる。開いた項でもよい | `UK3.Compute.agrees` | 証明済み |
| 検査に通った項では、上限を十分大きくすれば `UK2.compute` が必ず結果を返す | `UK3.checkedComputes`、`UK3.Compute.ends` | 証明済み |
| 検査に通った閉じた項では、上限を十分大きくすれば `yuta --run` の実行機械が必ず値を返し、その表示は `UK2.compute` の結果の表示と一致する。片方が表示できないときは、もう片方もできない | `Surface.Machine.runs` | 証明済み |
| 接続した環境でも、監査をやり直さずに同じことが言える | `Surface.Machine.runsLinked` | 証明済み |
| 上限の取り方によらず、機械と `UK2.compute` がどちらも結果を示せば、同じ結果である | `Surface.Machine.agrees` | 証明済み |
| 共通の簡約先を持つ項は、評価できれば同じ結果になる | `UK3.Delta.resultCoherent` | 証明済み |
| 停止の判定に通った項では、VM の結果が正規形の値と一致する | `UK3.Termination.certifiedExecution` | 仮定付き。コードが生成できていること(`Ready`) |
| UK4 のコンパイラの出力は、項の意味を解釈した結果と一致する | `UK4.Meaning.compileSound` | 証明済み |
| 検査に通った呼び出しでは、UK4 のコードは十分な燃料で必ず値を返し、核の簡約も同じ値のデータに届く | `UK4.Agreement.complete` | 証明済み |
| 実行と `UK2.computeAt` がどちらも結果を返せば、同じ値になる | `UK4.Agreement.agreement`、`UK4.Agreement.observeAgrees` | 証明済み |
| `UK2.computeAt` が結果を返せば、実行も十分な燃料で同じ値を返す | `UK4.Agreement.converse` | 証明済み |
| 検査に通った呼び出しでは、実行と `UK2.computeAt` の両方が十分な燃料で必ず結果を返し、値が一致する | `UK4.Agreement.settles` | 証明済み |
| `invoke` が成功した入力では、VM の実行が値を返し、その値は UK2 の正規形から読んだ値と一致する | `UK4.Program.invoke_success` | 証明済み |
| 部品ごとの検査をまとめた結果は、一括検査と一致する | `UK35.Segment.exactCheck`、`UK35.dischargeAll` | 証明済み |
| 公開部分が同じ環境へは、検査に通った解を検査なしで移せる | `UK35.SameInterface.inference`、`UK35.replayOpaque` | 証明済み |
| 増分コンパイルの結果は、最初からのコンパイルと一致する | `UK35.cleanEq` | 証明済み |
| 編集を重ねた問い合わせの再利用は、毎回の再計算と一致する | `UK4.Increment.Q.historyEq` | 証明済み |
| 同じ公開モデルに従う二つの実装は、どの操作列でも同じ観測を返す | `UK4.Certificate.exchange` | 仮定付き。モデルの応答が履歴ごとに一意で、有限の証明書が検査に通り、操作の代表が全操作を覆い、両方がモデルを保つこと |
| 同じ仕様を満たし、必ず答える部品は、仕様の応答が履歴ごとに一意なら履歴が一致する。次の状態の一意性は要らない | `PolicyRefinement.exchange` | 証明済み |

詳しい文書: [評価と正規化の実装](evaluators.md)、[入力の深さの上限](input-size.md)、[UK3.5](uk35.md)、[UK4](uk4.md)、[公開モデル](uk-model.md)

## 11. 旧核

旧核にも同じ種類の定理があった。§1〜§10 とは別に証明されたもので、今の main にはない。タグ `archive/old-kernel` にある。

| 内容 | Lean の名前 | 状態 |
|---|---|---|
| 計算の合流 | `YutaCore.confluence` | 証明済み |
| 計算しても型を保つ | `YutaCore.Typed.preserve` | 証明済み |
| 型は、共通の簡約先を持つことを除いて一つに決まる | `YutaCore.HasType.unique` | 証明済み |
| 受理された項では、型の一意性に加えて使用量の計画も一つに決まる | `YutaCore.Accepted.unique` | 証明済み |
| 型と使用量の合う代入は受理を保つ | `YutaCore.Accepted.substitute` | 仮定付き。代入が合うこと |
| 検査器が通した項は受理される | `YutaCheck.sound` | 証明済み |
| 強正規化、無矛盾性、検査の完全性 | なし | **未証明** |

## 12. ソースから核まで

ここには、全体をつなぐ定理がまだない。

| 内容 | 状態 |
|---|---|
| `.yuta` の構文から UK2 への変換が意味を保つ | **未証明**。書いた文を変換とは別の手順で読み直し、核が検査した項と [照合](language.md#書いた通りに訳されたかの照合) している。仕様は[定義した](uk-source-meaning.md) |
| ソースの意味から VM の結果までの一つの定理 | **未証明**。§6、§8、§10 の定理をつなぐには上の一つが要る |

旧核から UK への一本化については [移行の記録](uk-migration.md) に書いた。

## ギャップと、埋める順

前の定理の結論が、次の定理の前提に届いていない箇所である。小さい順ではなく、依存の順に並べる。

1. **上限を大きくしたときの本番の完全性。** `accepts d q t = true → ∃ n, 上限 n の本番の検査が通る`。型の比較の側は `UK3.Compute.ends` で足りる。残るのは、推論の上限についての単調性と、項の深さによる上界である。
2. **`.yuta` から UK2 への変換。** 元の構文の評価 `e ⇓ v`、型と命題の意味、変換の仕様 `Faithful` は[定義した](uk-source-meaning.md)(UK-H35)。`e ⇓ v` の `v` が高々1つであることは証明した。残るのは、照合が通れば `Faithful` が成り立つことである。照合が保証するのは「ソースに値があれば核と同じ」までなので、構造的な再帰だけのソースに値があることを別に示す。最後に `Surface.Machine.runs` とつなぐと、ソースから実行結果までが1つの定理になる。

3. **UK2 の定理を、`yuta` が今使う検査器へ移す。** 2026-12-26 から、`yuta` は宣言を1本の列として検査する([UK-H27](declarations.md)、`research/Parameters`)。この列については、型と使用量の保存、強正規化、無矛盾性、受理の必要十分条件、穴埋めと接続の後も受理が保たれることを、穴と使用回数を数えない法則を含めて証明した。段9の `Surface.Machine.runs`、段11の `Many.interchange`、段7の `production` は `UK2.Env` についての定理のままで、列とはまだつながっていない。

`UK2.Env` では、未解決の宣言(`.external`)を含む環境と、使用回数を数えない法則を含む環境は、段6と7の対象外である。どちらも列では対象に入る。

## ビルドの対象

すべての Lean ファイルが、`lakefile.toml` のどれかの対象に入っている。以前は59個が外れていたが、2026-12-25 に加えた。既定の `lake build` が作るのは `Yuta` と `KernelTests` だけなので、広い範囲に影響する変更をしたときは、対象の名前を並べて全体をビルドする。
