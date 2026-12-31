# research の案内

[Lean の定義と証明の所在](proof-map.md) から、現行の定義、独立した比較対象、依存関係の索引、旧 C3 の復元方法を確認できます。

研究の結論から探すときは [研究・開発索引](../docs/index.md) を参照してください。ここではファイルの種類から探せます。ノートに `docs/b32h.md` のようにリンクなしで書いてあり、`docs/` にない文書は、タグ `archive/old-docs` で読めます([読み方と、残した結論](../docs/history/archived-docs.md))。

## 数学的な問いから読む

[核](../Yuta/Kernel/README.md) は処理系が使う定義と一般定理を持つ。ここには別の仮定での証明、独立した特徴付け、反例、比較用の実装を置く。同じ名前空間に属する定理でも、核から研究への import はない。

| 問い | 基本となる定義・一般定理 | 研究側の結論・検査 |
|---|---|---|
| 文脈の写像だけで何が復元できるか | [ContextMap](../Yuta/Kernel/ContextMap.lean)、[TypingSubstitution](../Yuta/Kernel/TypingSubstitution.lean) | [ContextBasis](ContextBasis.lean) の `typeSection`、`copySection`、`budgetSection` と `aliasGap` |
| 変数の型と使用権のうち何が必要か | [ContextStrengthening](../Yuta/Kernel/ContextStrengthening.lean)、[Minimality](Minimality.lean) | [DerivationMinimum](DerivationMinimum.lean) の `joint` と、消去で情報を失う `erasedGap` |
| 別の型付け体系でも代入を保てるか | [EnvironmentJudgment](EnvironmentJudgment.lean)、[EnvironmentSubstitution](EnvironmentSubstitution.lean) | [EnvironmentNormalization](EnvironmentNormalization.lean) と [ResourceConservation](ResourceConservation.lean) |
| 型と使用量を同じ帰納法で扱えるか | [Typing](../Yuta/Kernel/Typing.lean) の `Derivation` | [JointDerivation](JointDerivation.lean)、[JointDerivationTests](JointDerivationTests.lean) |
| 簡約と受理はどこまで分解できるか | [RootReduction](RootReduction.lean)、[JudgmentSchema](JudgmentSchema.lean) | [AcceptanceReconstruction](AcceptanceReconstruction.lean)、[導出の境界検査](DerivationBoundary.lean) |
| 部品を交換しても検査結果を使えるか | [ProjectInterface](ProjectInterface.lean)、[DeclarationLinking](DeclarationLinking.lean) | [InterfaceReuse](InterfaceReuse.lean)、[IncrementalProject](IncrementalProject.lean)、[ProgramIncrement](ProgramIncrement.lean) |
| 評価結果は何を観測すれば一致するか | [ValueProjection](ValueProjection.lean)、[ProgramMachine](ProgramMachine.lean) | [MachineAgreement](MachineAgreement.lean)、[EvaluationUnification](EvaluationUnification.lean) |

## 検証と配置

現行の核と一緒に検査する数学のモジュールは、この階層に対象と性質で命名して置く。たとえば `import research.ContextBasis` と書く。配置や名前空間から仮定の違いが見えにくいときは、上の表から定理の型に戻る。

```sh
lake build research.ContextBasis research.DerivationMinimum research.EnvironmentSubstitution
lake build research.FoundationTests research.JointDerivationTests research.DerivationBoundary
```

所有権付き実行は [AutoRegion の手順](AutoRegion/CertifiedExecution.md) で検査する。[ExecutionCommon](ExecutionCommon/README.md) には現行の核で検査するものと旧版を固定した実験がある。独自のモジュール探索パスや別のチェックアウトを使う実験は、それぞれの手順に従う。

| 場所 | 内容 |
|---|---|
| [数学的基盤](mathematical-foundations.md) | 簡約、受理、最小性、観測の関係と反例 |
| `YutaRun/` | 比較用の実行機械 |
| `CSZ/`、`B64D/` | 要求、資源、状態の模型 |
| `Recovery/` | 中断、再送、取消、途中からの再開、進行性の模型。UK より前の証明から戻した |
| `Frames/` | 資源を分け合う部品の一般論と反例。UK より前の証明から戻した |
| `Copyable/` | 複製できる型の判断の、前の規則との同値(UK-H51) |
| `tests/` | 上の定理の試験と反例探し |
| [foundations](foundations/README.md) | 基礎研究の Python とノート |
| [notes](#ノート) | 実験の説明と判断の記録 |
| `scripts/` | Python の有限探索と計測。リポジトリ直下から実行する |
| `data/` | 計測結果の CSV |

## ノート

### CS・T〜Z 系列　部品の境界、資源、統合

[研究総覧](notes/csz/README.md)から、[構成と変更](notes/csz/construction/README.md)、[型と資源](notes/csz/resources/README.md)、[統合](notes/csz/integration/README.md)の各ノートへ進める。Lean は `CSZ/`、有限探索は `scripts/` にある。

### 計算の意味

- [yuta の計算を何によって同一視するか](notes/computation.md)　原文、核、機械の計算を、型のある項とその使い方で結ぶ。[Computation.lean](Computation.lean)
- [通常の受理からどこまで意味保存が従うか](notes/c3.md)　UK-H59。受理だけでは足りない2つの反例と、閉じた呼び出しごとの検査器。[C3.lean](C3.lean)
- [受理された世界を1回照合して、多数の呼び出しを保証する](C3/acceptance.md)と、その[続報](C3/progress.md)　UK-H59 の続編。全入口の照合、停止、リンク後への持ち越しと、成り立たない主張の反例

### 部品をつなぐ

- [同じ Spec を何回でも埋める](Instances/README.md)　UK-H62。`use` ごとに埋め方を選ぶ設計と、[反例と証明](Instances/RESULT.md)。
- [道具の約束を、起きたことの記録で言う](Record/README.md)　UK-H41 の続き。`Careful` の[証明と反例](Record/RESULT.md)、写し、wc、grep を1つの形 `Flow` で埋めたもの。
- [文脈・判断・置換・簡約からどこまで導けるか](Four/README.md)　UK-H64。交換、部分適用、要求の分解をこの4つから導く定理と、導けないもの(公開名、解の選択、運用方針)の反例
- [文脈・判断・置換・簡約のうち何を原始とするか](Primitive/README.md)　UK-H65。4つのどれが他の観測から一意に復元できるかと、復元できない場合の反例
- [yuta の規則と観測をどこまで削れるか](mathematical-foundations.md)　UK-H66。一段簡約は3つの根の規則と、構文から作る19の位置で足りる。型と資源の規則を引数として `TermOK` と `Built` を組み直す。決めた観測と操作を保つ最も粗い状態の区別。Lean、`yuta` は変えない。
- [型・資源・計算を1つの原理で導けるか](Closure/README.md)　UK-H67。全部の判断を局所規則の最小閉包として組み直す。配線の順とモードの選び方は決まらない。
- [何が同じなら、何を交換できるか](PublicSame/README.md)　UK-H68。`compare` と `exchange` の条件。開始からの動きが同じでも移行できない例と、移行がある必要十分条件。
- [何を一緒に移せば、使い方を保てるか](ContextExchange/README.md)　UK-H69。一般の Spec の交換と再利用。値や型ごとに確かめるだけでは足りない反例。
- [資源は何から出るか](ResourceOrigin/README.md)　UK-H70。変数への経路を5つに分ければ、使用の判断を組み直せる。
- [文脈と置換から局所規則はどこまで決まるか](StructuralOrigin/README.md)　UK-H71。置換で閉じる使用回数の許可の完全な分類。

### K 系列　論理核の実験

- [K1　型から参照したら、権限を使ったことになるか](notes/k/k1.md)
- [K1b　型の中で権限に何度言及しても、消費は一度にできるか](notes/k/k1b.md)
- [K2 の前に何を核に残すか](notes/k/k1cde.md)
- [K3 前の反例探索　消去されるクロージャと β 簡約](notes/k/k2-counterexamples.md)
- [K3 前の確認　何を保存するか](notes/k/k3-boundaries.md)
- [K3e　弱頭評価と消去の対応](notes/k/k3-head.md)
- [K4b　取得を一度だけ実行し、結果を共有する](notes/k/k4-acquisition.md)
- [K4i〜K4l　割り当てに失敗しても元の権限を返せるか](notes/k/k4-linked.md)
- [K4a　何を再利用するのか](notes/k/k4-reuse.md)
- [K4c〜K4h　取得の履歴、残る資源、失敗時の引き渡し](notes/k/k4-stateful.md)
- [K5　検査した操作を実行し、提供者を交換する](notes/k/k5.md)
- [K6 続編　依存対をいつ取得し、いつ開くか](notes/k/k6-binding.md)
- [K6　取得した対を受け手に渡して解放する](notes/k/k6-handoff.md)
- [K6　長さ付きバッファを一つの値として渡す](notes/k/k6.md)
- [K6a　長さによる分岐と線形資源](notes/k/k6a.md)
- [K6b〜K6e　取得した値を安全に渡すために必要な規則](notes/k/k6bcde.md)
- [K8.2〜K9　拒否された操作を安全に再試行する](notes/k/k9.md)
- [K4.5d　部品の差し替えで何が壊れるか](notes/k/k45d.md)
- [K4.6a　提供者を決めずに移行処理を検査する](notes/k/k46a.md)
- [K4.6b　書き手を交換しても利用側の保証を保てるか](notes/k/k46b.md)
- [K4.6c　抽象型を含む部品の交換](notes/k/k46c.md)
- [K4.6d　同じ仕様を複数回使うときの結合](notes/k/k46d.md)
- [K4.6e　証明を共有するときの線形資源](notes/k/k46e.md)
- [K4.6f　内部状態の異なるストアを交換する](notes/k/k46f.md)
- [K7.0a〜d　対を分けると所有権も分かれるか](notes/k/k70.md)
- [K7.1　消去後にも借用を終えられるか](notes/k/k71.md)
- [K7.2　回収の返り値を使わないとき、何を残すか](notes/k/k72.md)
- [K7.3　型付き置換と線形な対の分解](notes/k/k73.md)
- [K7.4　正しさはどこまで普通の型として書けるか](notes/k/k74.md)
- [K7.5　分岐と帰納法をどこに置くか](notes/k/k75.md)
- [K7.6　添字付き構築子の最小規則と七つの仮説](notes/k/k76.md)
- [K7.7　借用の回収を例に、実装を交換できる条件を調べる](notes/k/k77.md)
- [K7.8　独立した部品を結合し、交換し、更新する条件](notes/k/k78.md)
- [K7.9　独立して検証した部品に誰が権限を渡すか](notes/k/k79.md)
- [K8.0　操作を置換すると、継続の線形性は保たれるか](notes/k/k80.md)
- [K8.1　公開操作を、別の添字体系を持つ実装に置き換える](notes/k/k81.md)
- [K9.1a〜e　帰納族の実装前に決めること](notes/k/k91-next.md)
- [K9.1　帰納型の最小原理](notes/k/k91.md)
- [K9.2　同じプログラムを実行し、性質を検査する](notes/k/k92.md)
- [K9.3a〜f　部品を交換しても上位の証明を使えるか](notes/k/k93-next.md)
- [K9.3　宣言を共有しながら実装を交換する](notes/k/k93.md)
- [K9.4　宣言環境と置換の保存条件](notes/k/k94.md)
- [K9.5g〜i　起動できる入力、クロージャの捕捉、置換との対応](notes/k/k95-next.md)
- [K9.5a〜f　型付き置換と実行環境による結合](notes/k/k95.md)
- [K9.6　部品を交換できる小さな Key-Value Store](notes/k/k96.md)
- [K9.7　局所証明から利用側全体の保証を導く](notes/k/k97.md)
- [K9.8a〜d　実装と証拠を共通の穴に入れる](notes/k/k98.md)
- [K9.8d.1〜4　共通の補完器で正しい候補を残しながら重複作業を減らす](notes/k/k98d.md)
- [K9.9a・c・e　要求を固定し、実装と根拠を一緒に構築する](notes/k/k99.md)
- [K10.1a〜e　仕様・実装・証明のどこを自動で補えるか](notes/k/k101-pilot.md)
- [K10.2f　公開契約を通して利用側の証明を再利用する](notes/k/k102f.md)
- [K10.6 追試　型に依存しても、権限を消費しないために](notes/k/k106-phases.md)
- [消費ゼロの独立候補　置換と部品交換の境界](notes/k/k106-zero-boundaries.md)
- [K10.6　消費ゼロを持つ独立候補](notes/k/k106-zero.md)
- [K7.10　同じ権限を二度渡さず、実行中の保証を保つ](notes/k/k710.md)

### F 系列　構築・置換・実行環境

- [F4〜F7　構築を置換で表し、保証を精緻化で運ぶ](notes/f/f4-f7.md)
- [F4　未完成の項と残る要求](notes/f/f4.md)
- [F5　穴を埋める置換と実行時の結合](notes/f/f5.md)
- [F6　証明付き規則で実装と証拠を組み立てる](notes/f/f6.md)
- [F7　証拠付き置換と意味保存の境界](notes/f/f7.md)
- [F8〜F12　実行環境をいつ、誰が埋めるか](notes/f/f8-f12.md)
- [F8　実行環境を要求として残す](notes/f/f8.md)
- [F9　操作への割り当てはどこまで変換を決めるか](notes/f/f9.md)
- [F10　リンク・配置・初期化を部分適用として扱う](notes/f/f10.md)
- [F11　動的応答の束縛と静的な補完](notes/f/f11.md)
- [F12　下位実行器までの証明付き変換](notes/f/f12.md)

### R4 系列　型変換と検査費用

- [R4　計算すると一致する型を引数に使う](notes/r4/r4.md)
- [R4a　型族を具体化した後の型変換](notes/r4/r4a.md)
- [R4b　型変換を含む依存対と消去](notes/r4/r4b.md)
- [R4c　型変換付き検査器](notes/r4/r4c.md)
- [R4d　型変換で書けるプログラムと検査費用](notes/r4/r4d.md)
- [R4.5　検査器はどこで同じ作業を繰り返すか](notes/r4/r45.md)
- [R4.6　依存型の添字を計算するとき、型のどこまで等しさが伝わるか](notes/r4/r46.md)
- [R4.6b　束縛の型を変えても同じ本体を使える条件](notes/r4/r46b.md)
- [R4.6c　型付けに依存しない等しさをどこまで使えるか](notes/r4/r46c.md)

### 主題別

- [M0-H16〜H21　何を型に含め、何を利用時に要求するか](notes/topics/architecture.md)
- [三軸を外したら何が失われるか](notes/topics/axes.md)
- [ソフトウェアの単位を、交換したいものから考える](notes/topics/behavior.md)
- [最初の核で見落としやすい二つの境界](notes/topics/boundaries.md)
- [消去されるクロージャの捕捉をどこで検査するか](notes/topics/capture-policy.md)
- [M0-H11〜H15　期待された呼び出し契約と型の簡約](notes/topics/contracts.md)
- [P6〜P8　型を調べる計算と、実行に残す引数](notes/topics/conversion.md)
- [検査器の前に確認したこと　P1〜P5](notes/topics/gates.md)
- [R4-H1　型の再利用可能性を何から導くか](notes/topics/r4-h1-sharing.md)
- [R4-H2　型を書き換えるとき、実装を差し替えるとき](notes/topics/r4-h2-capabilities.md)
- [M0-H01〜H05　論理核を作る前に確認した境界](notes/topics/m0-h01-h05.md)
- [IS-1　要求・応答・次の状態を共通にする](notes/topics/is1.md)
- [R2　所有権の発行と排他性](notes/topics/ownership.md)
- [置換を中心にした論理核の試作　Π断片](notes/topics/pi.md)
- [M0-H06〜H10　依存対の実装後に見つかった境界](notes/topics/post-sigma.md)
- [M0.35e　代入で何が保存されるか](notes/topics/preservation.md)
- [R3　消去後の評価と検査の費用](notes/topics/simulation.md)
- [評価戦略と消去　S-H1〜H9 の再検証](notes/topics/strategy.md)
- [T7 追試　相互作用構造に高階の帰納型は必要か](notes/topics/t7-program.md)
- [T1〜T8　Spec・Impl・Proof を何で統一するか](notes/topics/transforms.md)
- [ZS-01〜03　型付き置換の後、実際の走査はどの資源を数えるか](notes/topics/zs.md)
