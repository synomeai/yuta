# 今の核より前のノート

今の核ができる前に、小さな核や模型で試した記録。結論のうち今も使うものは [案内](README.md) の本文に入っている。本文に出てくる番号は、当時の実験の番号。Lean の多くは消してあり、[タグで読める](../docs/index.md#文書の置き場所)。

## 型の中での言及と、使ったことの区別

- [割り当てに失敗しても元の権限を返せるか](EarlyAcquireFailure.md)
- [取得の履歴、残る資源、失敗時の引き渡し](EarlyAcquireHistory.md)
- [取得を一度だけ実行し、結果を共有する](EarlyAcquireOnce.md)
- [何を再利用するのか](EarlyAcquireReuse.md)
- [型から参照したら、権限を使ったことになるか](EarlyAuthorityInTypes.md)
- [型の中で権限に何度言及しても、消費は一度にできるか](EarlyAuthorityMentions.md)
- [同じ権限を二度渡さず、実行中の保証を保つ](EarlyAuthorityOnce.md)

## 消去と評価

- [消去されるクロージャの捕捉をどこで検査するか](EarlyCaptureCheck.md)
- [消去後の評価と検査の費用](EarlyErasureCost.md)
- [消去されるクロージャと β 簡約](EarlyErasureCounterexamples.md)
- [弱頭評価と消去の対応](EarlyErasureEvaluation.md)
- [何を保存するか](EarlyErasurePreserves.md)
- [評価戦略と消去　S-H1〜H9 の再検証](EarlyErasureStrategy.md)
- [三軸を外したら何が失われるか](EarlyThreeAxes.md)

## 対とバッファと借用

- [消去後にも借用を終えられるか](EarlyBorrowErasure.md)
- [対を分けると所有権も分かれるか](EarlyBorrowPairs.md)
- [回収の返り値を使わないとき、何を残すか](EarlyBorrowReturn.md)
- [依存対をいつ取得し、いつ開くか](EarlyBufferBinding.md)
- [長さによる分岐と線形資源](EarlyBufferBranch.md)
- [取得した対を受け手に渡して解放する](EarlyBufferHandoff.md)
- [取得した値を安全に渡すために必要な規則](EarlyBufferRules.md)
- [長さ付きバッファを一つの値として渡す](EarlyBufferValue.md)
- [型付き置換と線形な対の分解](EarlyPairSubstitution.md)
- [依存対の実装後に見つかった境界](EarlyPairsAfter.md)

## 型の計算と比較

- [計算すると一致する型を引数に使う](EarlyConversion.md)
- [束縛の型を変えても同じ本体を使える条件](EarlyConversionBinders.md)
- [型変換付き検査器](EarlyConversionChecker.md)
- [型変換で書けるプログラムと検査費用](EarlyConversionCost.md)
- [型族を具体化した後の型変換](EarlyConversionFamilies.md)
- [依存型の添字を計算するとき、型のどこまで等しさが伝わるか](EarlyConversionIndices.md)
- [型変換を含む依存対と消去](EarlyConversionPairs.md)
- [検査器はどこで同じ作業を繰り返すか](EarlyConversionRepeatedWork.md)
- [型付けに依存しない等しさをどこまで使えるか](EarlyConversionUntyped.md)
- [型を調べる計算と、実行に残す引数](EarlyTypeComputation.md)
- [何を型に含め、何を利用時に要求するか](EarlyTypeContents.md)
- [型の再利用可能性を何から導くか](EarlyTypeReuse.md)
- [型を書き換えるとき、実装を差し替えるとき](EarlyTypeRewriting.md)

## 帰納型

- [添字付き構築子の最小規則と七つの仮説](EarlyInductionConstructors.md)
- [帰納族の実装前に決めること](EarlyInductionDecisions.md)
- [分岐と帰納法をどこに置くか](EarlyInductionPlace.md)
- [帰納型の最小原理](EarlyInductionPrinciple.md)

## 部品の交換

- [局所証明から利用側全体の保証を導く](EarlyClientGuarantee.md)
- [公開契約を通して利用側の証明を再利用する](EarlyClientProofReuse.md)
- [同じ振る舞いを実現する設計の変更可能性](EarlyDesignChange.md)
- [抽象型を含む部品の交換](EarlyExchangeAbstractTypes.md)
- [借用の回収を例に、実装を交換できる条件を調べる](EarlyExchangeBorrow.md)
- [部品の差し替えで何が壊れるか](EarlyExchangeBreaks.md)
- [提供者を決めずに移行処理を検査する](EarlyExchangeMigration.md)
- [検査した操作を実行し、提供者を交換する](EarlyExchangeProviders.md)
- [同じ仕様を複数回使うときの結合](EarlyExchangeRepeatedSpec.md)
- [証明を共有するときの線形資源](EarlyExchangeSharedProofs.md)
- [内部状態の異なるストアを交換する](EarlyExchangeStores.md)
- [書き手を交換しても利用側の保証を保てるか](EarlyExchangeWriters.md)
- [yuta 設計実験 F19a–h　どこまで独立に交換できるか](EarlyIndependentExchange.md)
- [独立して検証した部品に誰が権限を渡すか](EarlyPartsAuthority.md)
- [独立した部品を結合し、交換し、更新する条件](EarlyPartsIndependent.md)
- [独立検証した部品から何を導けるか](EarlyPartsVerified.md)

## 穴を埋める

- [仕様・実装・証明のどこを自動で補えるか](EarlyAutomation.md)
- [証拠付き置換と意味保存の境界](EarlyFillingMeaning.md)
- [構築を置換で表し、保証を精緻化で運ぶ](EarlyFillingOverview.md)
- [未完成の項と残る要求](EarlyFillingRequirements.md)
- [証明付き規則で実装と証拠を組み立てる](EarlyFillingRules.md)
- [穴を埋める置換と実行時の結合](EarlyFillingSubstitution.md)
- [共通の補完器で正しい候補を残しながら重複作業を減らす](EarlyHolesCompleter.md)
- [要求を固定し、実装と根拠を一緒に構築する](EarlyHolesFixedRequest.md)
- [実装と証拠を共通の穴に入れる](EarlyHolesShared.md)

## 宣言と実行環境

- [宣言を共有しながら実装を交換する](EarlyDeclarationsShared.md)
- [宣言環境と置換の保存条件](EarlyDeclarationsSubstitution.md)
- [部品を交換しても上位の証明を使えるか](EarlyDeclarationsUpperProofs.md)
- [型付き置換と実行環境による結合](EarlyEnvironment.md)
- [起動できる入力、クロージャの捕捉、置換との対応](EarlyEnvironmentClosures.md)
- [部品を交換できる小さな Key-Value Store](EarlyKeyValueStore.md)
- [同じプログラムを実行し、性質を検査する](EarlyRunAndCheck.md)
- [操作への割り当てはどこまで変換を決めるか](EarlyRuntimeAssignment.md)
- [リンク・配置・初期化を部分適用として扱う](EarlyRuntimeLinking.md)
- [下位実行器までの証明付き変換](EarlyRuntimeLowering.md)
- [実行環境をいつ、誰が埋めるか](EarlyRuntimeOverview.md)
- [実行環境を要求として残す](EarlyRuntimeRequirement.md)
- [動的応答の束縛と静的な補完](EarlyRuntimeResponses.md)

## 操作と常駐サービス

- [要求・応答・次の状態を共通にする](EarlyInteraction.md)
- [相互作用構造に高階の帰納型は必要か](EarlyInteractionTypes.md)
- [公開操作を、別の添字体系を持つ実装に置き換える](EarlyOperationsIndexed.md)
- [操作を置換すると、継続の線形性は保たれるか](EarlyOperationsLinear.md)
- [拒否された操作を安全に再試行する](EarlyOperationsRetry.md)
- [部品の進行保証から、返却と継続的なサービスを導く](EarlyServiceProgress.md)
- [有限の対話から、更新できる常駐サービスへ](EarlyServiceUpdate.md)
- [戦略を分業できる条件と、環境に要求すべきこと](EarlyStrategySplit.md)

## 核の範囲と置換

- [検査器の前に確認したこと　P1〜P5](EarlyBeforeChecker.md)
- [期待された呼び出し契約と型の簡約](EarlyCallContracts.md)
- [正しさはどこまで普通の型として書けるか](EarlyCorrectnessAsTypes.md)
- [論理核を作る前に確認した境界](EarlyKernelBoundaries.md)
- [K2 の前に何を核に残すか](EarlyKernelContents.md)
- [最初の核で見落としやすい二つの境界](EarlyKernelTwoBoundaries.md)
- [置換を中心にした論理核の試作　Π断片](EarlySubstitutionKernel.md)
- [代入で何が保存されるか](EarlySubstitutionPreserves.md)
- [型付き置換の後、実際の走査はどの資源を数えるか](EarlySubstitutionResources.md)
- [消費ゼロを持つ独立候補](EarlyZeroUse.md)
- [消費ゼロの独立候補　置換と部品交換の境界](EarlyZeroUseBoundaries.md)
- [型に依存しても、権限を消費しないために](EarlyZeroUseTypes.md)

## ソフトウェアを何と見るか

- [仕様からどこまでアーキテクチャを導けるか](EarlyArchitectureFromSpec.md)
- [全体仕様から独立開発の境界を求める](EarlyBoundariesFromSpec.md)
- [yuta 研究ノート　構築の数学と振る舞いの数学を接続する原理](EarlyConstructionBehaviour.md)
- [yuta 基礎研究の索引](EarlyFoundations.md)
- [基礎研究の計画と判断記録](EarlyFoundationsPlan.md)
- [F19〜R1 を K11 でどう使うか](EarlyFoundationsReview.md)
- [許された相互作用と観測から、どこまで構造を復元できるか](EarlyObservationStructure.md)
- [構築・実行・変更をどこまで同じ数学で扱えるか](EarlyOneMathematics.md)
- [yuta の原始概念と導出可能性](EarlyPrimitiveConcepts.md)
- [yuta の原始概念を、保存したい判断から絞る](EarlyPrimitiveNarrowed.md)
- [要求と保証からどこまでソフトウェアを構成できるか](EarlyRequirementsBuild.md)
- [yuta 基礎考察　ソフトウェアを何と同一視してよいか](EarlySoftwareIdentity.md)
- [ソフトウェアの単位を、交換したいものから考える](EarlySoftwareUnits.md)
- [Spec・Impl・Proof を何で統一するか](EarlySpecImplProof.md)
