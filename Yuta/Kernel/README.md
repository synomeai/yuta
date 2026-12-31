# 核の定義と証明

`Yuta.Kernel` の下には数学的な対象ごとにファイルを直接置く。例えば `import Yuta.Kernel.TypingSubstitution` で型付けの代入定理を使える。ファイル名は扱う問題、Lean の名前空間は定理を適用する対象を表す。[Lean の索引](../../Tests/Foundations.lean) で宣言に移動するか、[理論の地図](../../docs/theory.md) で前提と範囲を確認できる。

## 名前空間

| 名前空間 | 扱う対象 |
|---|---|
| `Yuta.Term` | 項、束縛、文脈、値 |
| `Yuta.Metatheory` | 代入の作用、改名、簡約、正規化の性質 |
| `Yuta.Typing` | 依存型と使用量の導出、型を保つ代入、文脈縮小 |
| `Yuta.Admission` | 書かれた名前から項への配置、受理、検査結果 |
| `Yuta.Decision` | 正規化による判定と規則の実現 |
| `Yuta.Observation` | 評価結果から観測する部分 |

## 文脈から読む

| 問い | 定義と一般定理 | 特殊化・利用 |
|---|---|---|
| どの変数を指すか | [Families](Families.lean) の `Ctx` と [Terms](Terms.lean) の `Scope` | `Scope.at_` で書かれた名前を文脈中の項に移す |
| 恒等代入は何か | [SubstitutionAction](SubstitutionAction.lean) の `idRun` は変数をそのまま返す代入をゼロ幅のシフトから導く | 空リストによる代入 `runEmpty` はその特殊化 |
| 束縛を増やすときに何が必要か | [ContextMap](ContextMap.lean) の `ContextMap.bind` と `ImageAt.bind` | 改名には `VarAt`、型付き代入には `Types` または `Judges` を使う。変数規則と弱化から、どの場合も束縛の下へ写像を延長できる |
| 宣言と変数を同時に移すには | [TypingSubstitution](TypingSubstitution.lean) の `actsOn` は自由変数の像だけを要求する。宣言を固定すると `transport` になる | `VarAt` で改名と弱化を先に示し、その弱化を使って `Types` による代入を得る。全文脈の `ContextMap` は `On.ofAll` で自由変数に制限できる |
| どこで代入が型を保つか | [TypingSubstitution](TypingSubstitution.lean) の `Yuta.Typing.substitutionOn` は項の自由変数上で代入の整合性を要求する | 全文脈の `Maps` があれば `Yuta.Typing.substitution`。束縛を足す弱化は `Yuta.Typing.weaken` |
| 宣言の移送で型と使用量が共有する条件は何か | `Links.row` は構成子の位置、`Links.join` は変換可能性を保つ。族名の一致 `Moves.fam` は `Moves.over` から従う | [SigAction](SigAction.lean) の `SigMap.casesZip` で両方の分岐を移す |
| 宣言表に対する型付けをどう反転するか | [Judgment](Judgment.lean) の `Judges` は変換に `Join` を使う。[Inversion](Inversion.lean) の `Judges.iff_shape` は、各構文の前提と結果型の変換から導出を復元できることも示す | [Conversion](Conversion.lean) の `exactJoin` は強正規化する二項の変換を判定する |
| 対を開くとき文脈をどう移すか | [SubstitutionAction](SubstitutionAction.lean) の `exposePair_run` は対の分解を代入 `openPair` で表す | [ContextMap](ContextMap.lean) の `ContextMap.expose` が `Judges` と `Types` の両方に使える |
| 分岐の元の引数をどう復元するか | [Spine](Spine.lean) の `BranchPrefix.more` と `BranchPrefix.ihType` は、再帰仮説を挟んでも元の引数を復元できることを示す | 型保存では引数の型付け、正規化では引数の意味を表す判断を渡す |
| 大域宣言を固定したまま使用量をどう移すか | [Conservation](Conservation.lean) の `Policy.next` と `Policy.insertion` は、宣言の列と束縛の取り出し方を引数に取る | [ResourceSteps](ResourceSteps.lean) の `Policy.replace` は先頭変数の代入に必要な上限を使う |
| 使用量はどう移るか | [UsageSubstitution](UsageSubstitution.lean) の `spendSub` と `weakenUse` | [PlacementPreservation](PlacementPreservation.lean) の `Admit.move`、`Admit.retype` |
| 型だけが参照する変数も残るか | [Support](Support.lean) の `footprint` と [ContextStrengthening](ContextStrengthening.lean) の `shrink_ren` は整形式性を仮定せず、要求された位置の改名を保証する。`shrink_formed` と合わせて `strengthen` を得る | [ScopeStrengthening](ScopeStrengthening.lean) の `CheckedTerm.strengthen` は配置後の項と型に適用する。書いた名前と使用量の改名は `TermOK.select` |
| その変数は本当に必要か | [ContextStrengthening](ContextStrengthening.lean) の `Covers` と `Yuta.Minimality.context` | `CheckedTerm.required_iff` は元の位置ごとの必要性、`projectCtx_ok` は縮小した判断の正しさを示す |

例えば新しい順に `x : A`、未使用の `y : Type`、`A : Type` があるとする。`x` だけを出発点にしても、その型をたどると元の位置 0 と 2 が残る。最小性は指定した出発点と型への依存を閉じるという条件の下で成立する。[検査例](../../Tests/Foundations.lean) はこの二つの位置を計算で確かめる。

`dependencies_iff` は必要な位置を特徴づける。そこから [検査済みの項](Dependencies.lean) と [CLI の入力](../Surface/Dependencies.lean) について同じ定理を得る。依存を閉じてから和を取っても、和を取ってから閉じても、必要な位置は `dependencies_union` により一致する。

`dependencies` は元の位置、`shrinkCtx` は縮小した文脈と代入を返す。両方を使う `projection` には `@[csimp]` で `projection_eq` を適用し、一回の走査で返す。位置だけが必要な場合には型の書き換えを行わない。

## 規則と検査器

| 責務 | 入口 |
|---|---|
| 構文と使用量 | [Syntax](Syntax.lean)、[Grades](Grades.lean)、[Mode](Mode.lean)、[Budget](Budget.lean) |
| 簡約と受理の規則 | [Reduction](Reduction.lean)、[Typing](Typing.lean) の `Derivation`、[Induction](Induction.lean)、[Terms](Terms.lean)、[DataRules](DataRules.lean) |
| 計算と正規化 | [Compute](Compute.lean)、[ComputeSoundness](ComputeSoundness.lean)、[DirectEvaluation](DirectEvaluation.lean)、[Conversion](Conversion.lean) |
| 判定と生成 | [Realization](Realization.lean) の `Via`、[Descent](Descent.lean) の共通再帰、[ColumnCheck](ColumnCheck.lean) と [Walk](Walk.lean) |
| 消去後の実行 | [SlotCode](SlotCode.lean)、[Runs](Runs.lean)、[Noninterference](Noninterference.lean)、[配置と評価の反例](../../Tests/OneContext/ErasureBoundary.lean) |
| 宣言の追加と再検査 | [Module](Module.lean)、[Revision](Revision.lean)、[Dependencies](Dependencies.lean) |

[SpecBoundary](../../Tests/SpecBoundary.lean) は受理規則の推移的な import を検査し、検査器や正規化の実装が規則に入り込むのを防ぐ。[Surface の入口](../Surface/Kernel.lean) から検査器を利用する。

## 研究での応用

[DerivationMinimum](../../research/DerivationMinimum.lean) の `Yuta.Minimality.joint` は配置後の文脈と、書かれた名前に対する消去前の使用権を組にして最小性を示す。`erasedGap` は、消去後の生成物だけから復元できない権利があることを示す。

[StaticRelease](../../research/AutoRegion/StaticRelease.lean) の `static_iff` は、対象にした実行の集まりに対して解放対象の位置を固定できる条件を与える。`select_spec` は解放する場合としない場合の到達可能性を正確に判定できると仮定する。これらの研究を核から import する必要はない。
