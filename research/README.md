# research の案内

yuta の規則と保証について調べた、証明、反例、実験の記録。`yuta` はここのファイルを使わない。今の `yuta` で何が証明されているかは[理論の地図](../docs/theory.md)、仮説ごとの判定は[仮説と検証結果の一覧](../docs/hypotheses.md)にある。ここでは、その背景を理論の順に説明する。

## 探し方

ファイルはフォルダーに分けず、名前の先頭の語で分けている。同じ話の説明(`.md`)と証明(`.lean`)は、名前順に並べると隣に来る。

| 先頭の語 | 答える問い |
|---|---|
| [`Principles`](#1-規則は何から出るか) | 規則は、どこまで少ない原理から導けるか |
| [`Resources`](#2-1回だけ使うはどこから来るか) | 「1回だけ使う」などの規則は何から決まるか |
| [`Checker`](#3-検査を通ると何が言えるか) | 検査を通ると何が保証されるか |
| [`Holes`](#4-書きかけのプログラムに何が足りないか) | 書きかけのプログラムに、あと何が必要か |
| [`Exchange`](#5-何が同じなら部品を交換できるか) | 何が同じなら、部品を交換できるか |
| [`Meaning`](#6-書いた通りの意味になるか) | 書いたプログラムと計算の結果は一致するか |
| [`Execution`](#7-機械で動かしても同じか) | 機械で動かしても結果は同じか |
| [`World`](#8-外の世界があっても約束を守れるか) | ファイル、通信、中断があっても約束を守れるか |
| [`Language`](#9-書き方と検査の改良) | 書き方、診断、検査の速さをどう直したか |
| [`Early`](Early.md) | 今の核より前に何を試したか |

`scripts/` には、反例探しと計測の Python、その入力の `.yuta`、計測結果がある。リポジトリの直下から実行する。Lean は `lake build Research` で検査できる。

## 理論の筋道

前提は、項の構文、依存する文脈、型と使用量の判断、置換、簡約である。はじめの2節でこの前提を減らせるかを調べ、3節で検査が保証することを示し、その後で部品、意味、実行、外の世界へ広げる。

### 1. 規則は何から出るか

- **言えること。** 型、資源、計算の判断は、どれも「局所規則で閉じた最小の集合」として作り直せる([説明](PrinciplesClosure.md))。計算を起こす規則は3つで、簡約できる19の位置は構文から決まる([説明](PrinciplesRules.md))。文脈、判断、置換、簡約から、利用、合成、交換の法則を導ける([説明](PrinciplesDerive.md))。
- **言えないこと。** 局所規則そのものは決まらない。対の要素を渡す順番を変えると、型も使用量も同じまま結果だけが違う例がある。どの実装を公開名に割り当てるかや、運用の方針も決まらない。
- **ほかに。** 4つの概念のうち[どれが他から復元できるか](PrinciplesPrimitive.md)、[証明を使い回すために残す区別](PrinciplesSemanticType.md)、[数学的な前提](PrinciplesPremises.md)、[既存研究との重複と未解決点](PrinciplesOpenQuestions.md)。[docs/principles.md](../docs/principles.md) の主張と証明の対応は [PrinciplesIndex.lean](PrinciplesIndex.lean) が検査する。

### 2. 「1回だけ使う」はどこから来るか

- **言えること。** 変数への経路を数え、許す配線を決めれば、使用の判断を組み直せる。許可だけを問うなら5つの区別で足りる([説明](ResourcesPath.md))。1種類の位置で置換と両立する使用回数の許可は、完全に分類できた([説明](ResourcesSubstitution.md))。
- **言えないこと。** 捨ててよいか、複製してよいかは、置換の法則だけからは決まらない。言語が選ぶ。
- **ほかに。** [型と資源のノートの総覧](ResourcesOverview.md)、[所有権の発行](ResourcesOwnership.md)、[箱と領域の解放条件](ResourcesAutoRegion.md)、部品どうしで資源を分け合う一般論と反例(`ResourcesFrame*.lean`)、複製できる型の判断(`ResourcesCopy*.lean`)。

### 3. 検査を通ると何が言えるか

今の検査器の証明は [Yuta/Kernel](../Yuta/Kernel/README.md) と[理論の地図](../docs/theory.md)にある。ここにあるのは、以前の検査器とその証明、今の検査器との比較、反例探しである。`yuta` も今の証明も使わない。

- `CheckerTerm*`、`CheckerRule*`　項と規則。以前の検査と、保存則、強正規化の試験。
- `CheckerTotal*`　上限を置かずに必ず答えを返す検査器。
- `CheckerColumn*`、`CheckerContext*`　宣言を1本の列、1つの文脈にした形の比較と反例探し。

### 4. 書きかけのプログラムに何が足りないか

- **言えること。** 残っている要求は、完成のさせ方についての条件として表せる(`HolesResidual.lean`、`HolesRemaining.lean`)。検査済みの矛盾を含む部品は、どう接続しても完成しない([説明](HolesConflictResult3.md))。別々に埋めた穴は、条件が合えば後で合わせられる(`HolesParallel.lean`、[条件](../docs/kernel/uk-hole-order.md))。
- **言えないこと。** 別々に正しい埋め方が、1回だけの値を取り合ってぶつかることがある。
- **設計だけのもの。** [同じ Spec を何回でも埋める](HolesInstances.md)。`yuta` には入っていない。[反例と証明](HolesInstancesResult.md)。

### 5. 何が同じなら部品を交換できるか

- **言えること。** 動いている状態を移せるのは、始まりの状態が対応し、旧い側のどの状態の振る舞いも新しい側にあるとき、かつそのときに限る([説明](ExchangePublic.md))。有限個の引数を取る模型では、一緒に使う値をまとめて比べれば、交換できる条件を導ける([説明](ExchangeContext.md))。
- **言えないこと。** 始まりからの動きが全部同じでも、移行できない例がある。値や型を1つずつ比べるだけでも足りない。
- **ほかに。** [交換の法則を1つの規則から作る](ExchangeRelation.md)([判定](ExchangeRelationResult3.md)。証明は模型の上のもの)、[部品の境界の決め方](ExchangeDesign.md)、状態機械の交換と合成(`ExchangeRefinement.lean`)。

### 6. 書いた通りの意味になるか

- **言えること。** 閉じた呼び出しごとに、書いたプログラムの値、核の計算、機械の結果の一致を確かめる検査器がある([説明](MeaningAcceptance.md))。計算を何によって同じと見なすかは、[計算の意味](MeaningComputation.md)にまとめた。
- **言えないこと。** 検査に通っただけでは、すべての関数がどの引数でも値を返すとは言えない。反例がある。
- **未証明。** 書いたプログラムから核への変換が、いつも意味を保つこと。残りは[理論の地図](../docs/theory.md#ギャップと埋める順)にある。`MeaningReread*` は、書いた文と検査した項の照合についての証明と費用の記録。

### 7. 機械で動かしても同じか

- **言えること。** 一階の関数のコンパイラは、検査に通ったプログラムと入力で、核の計算と同じ結果を返して止まる(`ExecutionCompilerAgreement.lean`、[説明](../docs/kernel/uk4.md))。このコンパイラを今の `yuta` は使わない。
- **ほかに。** 検査済みの項の再利用(`ExecutionReuse*.lean`)、一階の命令と機械(`ExecutionFirstOrder*.lean`)、[WebAssembly の命令に書く情報の設計](ExecutionInstructions.md)。
- **未証明。** WebAssembly を出すコンパイラの正しさ([設計](../docs/surface/compiler.md))。

### 8. 外の世界があっても約束を守れるか

- **言えること。** 操作の列と見える結果を決めれば、覚えておくべき最小の状態が決まる([説明](WorldHistory.md))。道具の約束を起きたことの記録で言えば、写し、`wc`、`grep` を同じ形で証明できる([結果](WorldRecordResult.md))。
- **言えないこと。** 停止しても残る記録がなければ、どう再送しても「ちょうど1回の確定」は保証できない(`WorldRecoveryRetry.lean`)。更新のたびに仕事をやり直すと、いつまでも進まないことがある(`WorldRecoveryProgress.lean`)。
- **ほかに。** [必要な操作と保証](WorldGuarantee.md)、[Spec、Impl、Proof の必然性](WorldContract.md)、[メモリの割り当て](WorldAllocatorResult.md)、[番号付きの要求と応答](WorldRequestsResult.md)、保守を続けられる条件(`WorldMaintenance.lean`)。

### 9. 書き方と検査の改良

処理系を直すときの反例探しと計測。理論の前提にはならない。

- [残っている制限](LanguageLimitsResult.md)と[断る規則の一覧](LanguageRefusalsResult.md)
- [Spec で実装と証明を選ぶ](LanguageChoice.md)、[等式の `match`](LanguageEquationRequest.md)、[何もしない `rewrite`](LanguageRewrite.md)、[点の後の数](LanguageNumbers.md)
- [仕様の比較の誤り](LanguageCompareResult.md)、[反例の探し方](LanguageEvidence.md)、[1回だけの値の診断](LanguageOnceMessageResult.md)
- [検査の時間](LanguageSpeedResult.md)、[似た項の探索とメモリ](LanguageSimilar.md)
