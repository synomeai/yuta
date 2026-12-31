# 理論の地図

yuta の数学的な部分を、定義、判定規則、主定理の順に並べる。後の段は前の段だけを使う。ここには何が示されていて何が示されていないかだけを書き、証明の説明は各段の「詳しい文書」に置く。

[Lean で確認できる索引](../Tests/Foundations.lean) には、文脈と代入、型付け、使用量、保存則、検査器の主要な宣言をまとめた。初回は `lake build Tests.Foundations` を実行し、以降は `lake env lean Tests/Foundations.lean` で型と主要定理の定義元を表示できる。これらの定理については依存する公理も検査する。

仮説と実験の結果は [仮説と検証結果の一覧](hypotheses.md)、完成の条件は [yuta v5 の完成条件と実装順序](v5-completion.md)、探索の考え方は [数学的な研究から本体設計へ](design/math.md) にある。

| 状態 | 意味 |
|---|---|
| 定義 | 証明の対象になる定義や規則 |
| 証明済み | Lean の定理。前提は「検査に通った」など、検査器が自分で確かめるものだけ |
| 仮定付き | Lean の定理。検査器が保証しない前提が要る。前提は表に書く |
| 未証明 | 定理がない。実験で確かめた場合はそう書く |

証明済みと仮定付きの定理に `sorry` はなく、公理は `propext`、`Classical.choice`、`Quot.sound` だけを使う。

## 核の形

核は1本で、`data` の閉じた表 `D` と、1つの文脈 `Γ` だけを持つ([1つの文脈の形](kernel/one-context.md))。

```text
D ::= · | D, data F^S (Δ) : Ix → Type
Γ ::= · | Γ, x^s :ᵐ A [:= t]
```

定義、仕様の関数、法則、隠した型、局所変数は、どれも `Γ` の変数である。穴は本体のない変数。穴を使う `data` は、使う穴を型引数 `Δ` に取る。受理は、型、複製の証拠、使用量の3つの判断からなる。

## 全体の一本の道

「前の段から使うもの」は、Lean の証明が参照している定数をたどって確かめた。

| 段 | 内容 | 前の段から使うもの | 主定理 |
|---|---|---|---|
| 0 | 使用量の代数。`D = Q × Q`、加法、`ρ·`、順序 `Within`、分岐の合計 `Bill` | なし | `Linear.bill` |
| 1 | 構文、代入、簡約 | なし | `fusion`、`confluence` |
| 2 | 判断。型 `D;Γ ⊢ t : a`(`Types`)、複製の証拠(`Shown`)、使用量(`Admit`) | 0、1 | `typeUnique` |
| 3 | 作用の定理。型の合う代入が3つの判断を保つ。弱化、代入、穴埋めはこの例 | 2 | `substitution`、`Shown.sub`、`Admit.move` |
| 4 | 簡約が3つの判断を保つ | 3 | `multiType`、`multiShown`、`multiUse`、`Built.safe` |
| 5 | 型を述語として読む。強正規化、標準形、無矛盾性 | 3、4 | `strong`、`Built.canonical`、`Built.consistent` |
| 6 | 判定可能性。検査器は規則が受理するものをちょうど受理する | 4、5 | `dataR`、`push_iff`、`termR` |
| 7 | 部品。穴埋めと接続の後に再検査が要らない | 3 | `Built.fill`、`TermOK.fill`、`linkAll`、`Linked.term` |
| 8 | 実行。`yuta run` の機械は必ず結果を返し、核の計算と一致する | 4、5、6 | `Surface.Machine.runs`、`agrees` |
| 9 | 型を関係として読む。隠した実装を交換しても答えが同じ | 3、4、5 | `Many.abstraction`、`Many.interchange`、`Many.modules` |
| 10 | `.yuta` の意味と、変換の正しさの主張 | 8 | `Runs.unique`。**変換の正しさ `Right` は未証明** |

段3では、帰納法が判断ごとに1回ずつある。段5と段9は、どちらも型の解釈と「受理された `data` はその解釈を保つ」(`adequate`)からなるが、別の証明である。[1つにしていない理由](kernel/uk-hidden-types.md#以前の証明uk-h34と比べて)。

## 0. 使用量

| 内容 | Lean の名前 | 状態 |
|---|---|---|
| 0回、1回、複数回の3値と、その足し算・掛け算 | `YutaUsage.Q` | 定義 |
| 論理上の使用と実行時の使用の組 | `YutaUsage.D` | 定義 |
| 使い方の指定と、使用量がそれに収まること | `YutaUsage.Mode`、`YutaUsage.Fits` | 定義 |
| 文脈の各変数について両成分の上下限を満たす | [`Yuta.Typing.Budget`](../Yuta/Kernel/Typing.lean) | 定義 |
| 名前の添字での判定と有限添字での判定 `Yuta.Metatheory.InBudget` は同値 | [`Yuta.Typing.Budget.iff_fin`](../Yuta/Kernel/Budget.lean) | 証明済み |
| 使用量の変化 `Within` は各変数の `Fits` と文脈全体の予算を保つ | `Yuta.Metatheory.Usage.fits`、`Yuta.Typing.Budget.within` | 証明済み |
| 予算から論理的使用量の上限が従う。逆は未使用の線形変数で成立しない | `Yuta.Typing.Budget.upper`、[反例](../Tests/Foundations.lean) | 証明済み |
| 1つの除去の合計 `k` が枝の使用量に合うこと。どの枝も `k` に収まり、`k` がちょうど1回なら1回使う枝がある | `Yuta.Metatheory.Bill` | 定義 |
| 重み付きの和は `Bill` を保つ | `Yuta.Metatheory.Linear.bill` | 証明済み |
| `spent` は `Bill` を満たす | `Yuta.Admission.spentBill` | 証明済み |

証明したい命題が分かっているときは、Lean の `exact?` で適用できる定理を探せる。例えば、簡約前の予算 `b` と使用量の変化 `h` から簡約後の予算を示すには、次の例で `exact Budget.within b h` が見つかる。

```lean
import Yuta.Kernel.Budget
open UK2 UK3 Param

example {g : Ctx} {u v : Uses} (b : Budget g u) (h : Within v u) :
    Budget g v := by exact?
```

詳しい文書: [使用量の代数](design/grade-contracts.md)

## 1. 構文と計算

| 内容 | Lean の名前 | 状態 |
|---|---|---|
| 項。宇宙、変数、Π、λ、適用、Σ、組、分解、大域参照、帰納族、構成子、除去の12種。受理された項に大域参照はない | `Yuta.Term.Expr` | 定義 |
| 変数への項の割り当てと、その適用 | `Yuta.Metatheory.Sub`、`Yuta.Metatheory.run` | 定義 |
| 代入を二度行うことと、合成して一度行うことは同じ | `Yuta.Metatheory.fusion`、`Yuta.Metatheory.runRun` | 証明済み |
| 並行簡約、その繰り返し、共通の簡約先を持つこと | `Yuta.Metatheory.Par`、`Yuta.Metatheory.Star`、`Yuta.Metatheory.Join` | 定義 |
| 何段で分かれても合流する | `Yuta.Metatheory.diamond`、`Yuta.Metatheory.confluence` | 証明済み |
| 計算の実装 `Yuta.Term.compute` の結果には簡約で届き、結果は正規形である | `Yuta.Metatheory.Compute.correct` | 証明済み |
| 強正規化する項では、上限を十分大きくすれば `Yuta.Term.compute` が必ず結果を返す | `Yuta.Metatheory.Compute.ends` | 証明済み |

詳しい文書: [置換](kernel/uk3-substitution.md)、[簡約](kernel/uk3-reduction.md)、[評価の実装](kernel/evaluators.md)

## 2. 規則

| 内容 | Lean の名前 | 状態 |
|---|---|---|
| 型の判定。宇宙、変数、Π、λ、適用、Σ、組、分解、族、構成子、除去、型の取り替え | `Yuta.Typing.Types` | 定義 |
| `data` の宣言。型引数、添字、構成子、欄。子の欄はその族だけを指し、型引数は変えない | `Yuta.Typing.Decl`、`Yuta.Typing.Declared` | 定義 |
| 型の値を複製してよいこと | `Yuta.Admission.Copyable` | 定義 |
| 項が複製の証拠を示すこと | `Yuta.Admission.Shown` | 定義 |
| 項が証拠を示し、使用量 `u` を払うこと | `Yuta.Admission.Admit` | 定義 |
| 文脈の項目、文脈、項が受理されること | `Yuta.Admission.ItemOK`、`Built`、`TermOK` | 定義 |
| 項の型は、共通の簡約先を持つことを除いて1つに決まる | `Yuta.Typing.typeUnique` | 証明済み |

除去の動機は、任意の階層 `Type l` の型を返してよい([大きな除去](kernel/large-elimination.md))。再帰した子は、何度でも使えるものなら結果と一緒に使える([理由](kernel/kept-parts.md))。子の欄は宣言する族そのものに限るので、負の位置や、別の型の中に入れ子になった再帰は書けない。

本体のある変数は、型の比較では本体に置き換え、使用量は名前のまま数える。

## 3、4. 代入と簡約

[文脈の定義から縮小までの案内](../Yuta/Kernel/README.md) に、型と使用量の変換を分けてまとめた。

| 内容 | Lean の名前 | 状態 |
|---|---|---|
| 型の合う代入は型を保つ。弱化はその例 | `Yuta.Typing.substitution`、`Yuta.Typing.weaken` | 証明済み |
| 項と型の自由変数を残し、残す変数の型への依存も閉じたときの最小の位置集合 | [`CheckedTerm.required_iff`、`CheckedTerm.projectCtx_ok`](../Yuta/Kernel/Dependencies.lean) | 証明済み。型の正しさには宣言と文脈の整合性を使う |
| 配置後の文脈と消去前の使用権の同時最小性 | [`Yuta.Minimality.joint`](../research/DerivationMinimum.lean) | 研究側で証明済み。`Walk` と `TermOK` を仮定 |
| 型の合う代入は複製の証拠を保つ | `Yuta.Admission.Shown.sub` | 証明済み |
| 穴埋め、弱化、代入は受理と使用量を保つ | `Yuta.Admission.Admit.move` | 証明済み |
| 本体を入れた項の使用量は、名前のまま数えた使用量を超えない | `Yuta.Admission.Admit.pays` | 証明済み |
| 簡約は、型、複製の証拠、使用量を保つ | `Yuta.Typing.multiType`、`Yuta.Admission.multiShown`、`Yuta.Typing.multiUse` | 証明済み |
| 受理された項は、本体を入れて何回簡約しても、3つとも保つ | `Yuta.Admission.Built.safe` | 証明済み |

## 5. 停止性と矛盾しないこと

| 内容 | Lean の名前 | 状態 |
|---|---|---|
| 型の付く項は、開いていても、どの順で計算しても必ず止まる | `Yuta.Typing.strong` | 証明済み |
| 受理された `data` の宣言は、どれも型の解釈を保つ | `Yuta.Typing.adequate` | 証明済み |
| 穴のないモジュールの項は、型に応じた形の値に計算される | `Yuta.Admission.Built.canonical` | 証明済み |
| 穴のないモジュールの上で、構成子のない型の項は受理されない | `Yuta.Admission.Built.consistent` | 証明済み |

これは Lean の中での証明であり、Lean 自体が矛盾しないことに依存する。穴のあるモジュールでは、穴の法則が矛盾していれば、構成子のない型の項も受理される。

## 6. 検査器

| 内容 | Lean の名前 | 状態 |
|---|---|---|
| `data` の宣言を受理するかの判定 | `Yuta.Admission.dataR` | 証明済み |
| 文脈の項目を受理することと、規則が成り立つことは同値 | `Yuta.Admission.push_iff` | 証明済み |
| 項を受理するかの判定。固定の上限はない | `Yuta.Admission.termR` | 証明済み |

検査器はこの1つだけで、`yuta` が使う。型の比較の計算には、段5から終わることがわかる正規化を使う。

## 7. 部品

| 内容 | Lean の名前 | 状態 |
|---|---|---|
| 穴に項を与えた後、後の項目と項に再検査は要らない | `Yuta.Admission.Built.fill`、`TermOK.fill` | 証明済み。与える項は、穴の型に対して検査する |
| 項目を途中に足しても、2つの部品を並べても、再検査は要らない | `Yuta.Admission.Built.insert`、`Built.beside` | 証明済み |
| 表を広げても、受理したものは受理されたまま。同じ名前の宣言が等しい2つの表は1つにまとめられる | `Yuta.Admission.Built.grow`、`union` | 証明済み |
| 部品を並べて穴を埋めた列は受理される。部品の項も受理される | `Yuta.Admission.linkAll`、`Linked.term` | 証明済み |
| 型付き代入と名前の対応で、検査済みの部分式の型と使用量を移せる | `Yuta.Admission.Extends.reuse`、`Extends.bill` | 証明済み。成功した使用量が対象 |
| 文脈を拡張した後の再受理は、追加した名前が使用 0 回を許すことと同値 | `Yuta.Admission.Extends.accepted_iff`、`Extends.recheck_eq` | 証明済み。元の項が受理され、`Extends` が成立する場合 |
| 穴の実装だけを検査して、後続の宣言をそのまま使える | `Yuta.Admission.Module.install_iff` | 証明済み。穴を含む列の検査が前提 |

穴埋めは代入なので、埋める順序によらないことは代入の合成から出る。

## 8. 実行

| 内容 | Lean の名前 | 状態 |
|---|---|---|
| 穴のないモジュールの上で受理された項は、上限を十分大きくすれば `yuta run` の機械が必ず値を返し、その表示は `Yuta.Term.compute` の結果の表示と一致する | `Surface.Machine.runs`、`Surface.Kernel.runs` | 証明済み |
| 上限の取り方によらず、機械と計算がどちらも結果を示せば、同じ結果である | `Surface.Machine.agrees` | 証明済み |

機械が動かすのは、核が受理した項そのものである。固定の上限 `2^40` で足りることは示していない。

## 9. 部品の交換

| 内容 | Lean の名前 | 状態 |
|---|---|---|
| 型の付く項は、隠した型に与えた関係を保つ | `Many.abstraction` | 仮定付き。穴の値が関係を保つこと |
| 答えが一階のデータなら、どの実装でも同じ値を示す | `Many.interchange`、`Many.modules` | 仮定付き。同上 |
| 状態機械のシミュレーションの1歩は、`S → O × S` の関係に入ることと同値 | `Many.simulation` | 証明済み |
| 状態機械の模型での、部品の交換、合成、順序付きの利用 | [Yuta.Decision.Refinement](../research/RequirementRefinement.lean) | 証明済み。模型の上の定理 |

詳しい文書: [隠した型](kernel/uk-hidden-types.md)

## 10. ソースから核まで

| 内容 | Lean の名前 | 状態 |
|---|---|---|
| `.yuta` の式の値、型の意味、2つの値が同じこと | `Surface.Meaning` | 定義 |
| 式の値は高々1つ | `Surface.Meaning.Runs.unique` | 証明済み |
| 部品ごとに調べた事実から、接続したプログラムの核の項がソースの値を表す。前提は `certify` がプログラムごとに判定する | `Surface.Reread.Ground.here`、`linkedEntry`、`Program.join` | 仮定付き |
| 変換の正しさの主張。穴のあるモジュールと型引数を含む | `Surface.Translation.Right` | **未証明**。無作為な8,000本と例で違い0件 |

書いた文を変換とは別の手順で読み直し、核が検査した項と[照合](language.md#書いた通りに訳されたかの照合)している。詳しい文書: [構文の意味](kernel/uk-source-meaning.md)

## ギャップと、埋める順

1. **`.yuta` から核への変換。** `Right` の証明。変換そのものではなく、照合が通ったことを仮定する。
   1. 照合した項と、核の受理した項(`Surface.write` で名前を文脈の番号に直したもの)の対応を示す。項目や族を1つ足すときは証明済み(`Surface.Kernel.entryPush`)。部品を接続するときは、前提をプログラムごとに判定する形で証明済み(`linkedEntry`、`Program.join`、[部品を接続するとき](kernel/uk-source-meaning.md#部品を接続するとき))。族を足した後も前提 `Tidy` が保たれることが残る。
   2. 照合が通れば、ソースに値があるとき核の値と一致する。照合が「等しい」と答えた2項は、`fn(...)` が引数を待っていなければ、どの閉じた一階のデータの中でも同じ値になる(`Surface.Reread.equalSame`、`Agree.inside`、証明済み)。閉じた値は、比べた場合のどれかに必ず当たる(`Surface.Reread.Covered.good`、証明済み)。照合の読み取りは型の要素を作り(`reads`)、どの閉じた引数でも、核の項と、読んだ項が等しい(`compared`)。どちらも証明済み。読んだ項はソースの値を表し(`speaks`)、関数全部についての帰納で、ソースに値があれば核の項はその値を表す(`Program.right`、証明済み)。前提はプログラムごとに `certify` が判定し、成り立てば証明を返す。例の19組のうち17組で成り立つ。残りは、前提がどのプログラムでも成り立つことと、本体に `fn(...)` がある関数(残る2組)。法則の証明の書き方は、ほとんど比べない(54個のうち2個だけ)。
   3. 構造的な再帰だけのソースには、型に合う引数の全部で値があり、核の項はその値を表す(`Program.halts`、`Program.total`、証明済み)。前提はプログラムごとに `total?` が判定する。残りは、引数の関数を呼ぶ関数、組み立て直した引数での再帰、`fn(...)`([値があること](kernel/uk-source-meaning.md#値があること))。
   4. `Surface.Kernel.runs` とつなぎ、ソースから実行結果までを1つの定理にする。
2. **操作が関係を保つことの確かめ方。** `Many.modules` の前提は、実装ごとに Lean で示す。`yuta exchange` は有限の範囲で比べるだけで、この定理とはつながっていない。
3. **実行の上限。** `runs` の上限は項ごとに十分大きい数で、`2^40` で足りるとは言っていない。

以前のギャップのうち、本番の検査器の固定の上限は、検査器が `termR` になってなくなった。

## 消した証明と、残した候補

2026-12-26 に、段0〜10の主定理と `yuta` の `main` から使われる定数を全部たどり、届かない Lean のうち402ファイル、57,666行を消した。直前の main のタグは `archive/before-proof-cleanup`。次のように読む。

```sh
git show archive/before-proof-cleanup:research/UK3/Hidden.lean
```

消したもの。残した Lean、`yuta`、残した試験のどれも import していない。

| まとまり | 要らなくなった理由 |
|---|---|
| UK より前の試作核 K2、K7、K10、K11、K92〜K99、`Candidate`、`Foundations`、`research/foundations/lean` と、それらに依存する実験と試験(380ファイル) | 核は UK の1本 |
| 隠した型の以前の証明 `Yuta.Metatheory.Hidden`、`Abstraction`、`Interchange` と、その試験 `HiddenExchange`、`HiddenSearch` | 段9 |
| 宣言の列を δ で展開する試作 `research/Declarations` と、その試験 `Declaration*` | 1つの文脈の形 |
| `Yuta.Metatheory.Patches`、`Yuta.ProjectChecking.Logic`、`Yuta.ProjectChecking.Tests`、`Yuta.EvaluationModel.Operations`、`Yuta.EvaluationModel.Trace` | 残した証明のどれも使わない |

主定理は使っていないが、残したもの。2026-12-26 に、`Yuta` の証明が使うものは `Yuta/Kernel/` に、残りは `research/` に分けた。

| まとまり | 行数 | 要らなくなった理由 | 残した理由 |
|---|---|---|---|
| `Yuta.Decision.Total.production` とその前提 `Audit`、`AuditSound`、`Decision`、`Infer`、`Unified`、`Preservation`、`Unpack`、`Foundation`、`Declarations` | 2,885 | 検査器は1つになった | `Yuta.Decision.Linked`、`Yuta.Decision.Batch`、`Yuta.Decision.Scopes`、`Parameters.Renaming` が使う |
| 接続の以前の証明 `Yuta.Metatheory.Weave`、`Weaving`、`Morphism`、`MorphismUsage`、`Connection`、`Sharing` | 1,718 | 段7。接続は変数への代入になった | `Yuta.Decision.Linked` などが使う |
| `Yuta.Term.Env` についての判断 `Yuta.Metatheory.Evidence`、`Resources`、`Budget`、`Normalization`、`NormalForm`、`Expansion`、`GlobalProof`、`FamilyClean`、`Check`、`Unique`、`Translation`、`ArmCosts`、`ClosedEvaluation` | 1,420 | 段2〜5 | UK4 と M1 が使う |
| 停止の判定 `Yuta.Metatheory.Termination`、`TotalArms`、`TotalPrograms`、`Certificate` | 964 | 型の付く項は必ず止まる | UK4 が使う |
| `UK35` と `UKModel` の残り | 約1,200 | `yuta` は使わない | UK4 と試験が使う |
| 名前の付け替えによる接続 `Parameters/Linking` | | 1つの文脈の形 | `Yuta.Typing.RequestOK` を使う変更が進行中 |
| UK4 | | `yuta` は使わない | コンパイラの正しさの唯一の証明 |

上の4行を消すには、使う側の `Yuta.Decision.Linked` と UK4 を、1つの文脈の核の上に書き直す必要がある。旧核に依存しない単独の模型(`research/CSZ`、`research/Ecosystem.lean` など)は、証明の重複ではないので残した。

消した中から、核の種類によらず、main に代わりがない模型を `research/Recovery` と `research/Frames` に戻した。以前の核を import しない。

2026-12-26 にはさらに、リリースのために約120ファイルを消した。使われていなかった最初の核(`Yuta/Kernel` の旧版と `KernelTests`)、UK より前の試作 `B51`〜`B65` と `UK0`、以前の構文の例、クラウドに残っていた資料、`Tools/` の検査スクリプトである。直前の main のタグは `archive/before-release`。

## ビルドの対象

対象は3つある。`Yuta`(処理系、核、証明)、`Tests`(作るときに検査される例)、`Research`(模型と以前の核)。引数のない `lake build` は、コマンド `yuta` だけを作る。段2〜10の定理は次で確かめる。

```sh
lake build Yuta
```

ふだんは、触った所に応じて1つだけ作れば足りる。

| 変えた所 | 作る対象 |
|---|---|
| 1つの証明を書いている途中 | そのファイルだけ(例 `lake build Yuta.Surface.Keeps`) |
| 処理系の動き | `lake build` |
| 処理系か核の定義、証明 | 終わりに `lake build Yuta` |
| `main` に入れる前 | `lake build Yuta Tests` |
| `Research` が使う定義 | `lake build Research` |
