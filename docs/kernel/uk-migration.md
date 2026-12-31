# 旧核から UK への移行

検査の核を UK に一本化した作業の記録。2026-12-25 に着手し、同じ日に旧核(`YutaCore`、`YutaCheck`、`YutaLink`)を外した。旧核を import するファイルはない。外す直前の状態はタグ `archive/old-kernel` にある。同じ日に、以前の構文とその変換も [外した](#以前の構文の撤去)。下の「進み具合」から「旧核の撤去」までは、旧核を外した時点の記録で、`YutaLang`、`UK2/Bridge`、`UK2/Correspond` はタグ `archive/yuta-old` で読める。

核ごとに示されている定理は [理論の地図](../theory.md) にある。

## 決まった方針

2026-12-25 に次のとおり決めた。

- **検査の核は UK の1本にする。旧核は残さない。** `YutaCore` は最後に外した。
- **照合しながら外す。** 表層の構文から UK の項への変換が正しいことの証明はまだない。変換の結果が元の定義と対応することを、定義ごとに自動で照合してから使う。
- 変換が正しいことの証明は後で加える。証明ができたら照合を外せる。
- 旧核の検査を外すのは、照合の仕組みができ、既存の試験の受理、拒否、実行結果が変わらないと確かめた経路だけにする。
- 旧核だけが拒否していた例が見つかったら、言語の意味に関わるので、直さずに報告する。
- 移行が終わるまで、核に新しい機能を足さない。移行に必要な機能を UK に加えることは、この制限に当たらない。
- 停止性と無矛盾性の証明は、移行とは別の作業として並行して進める。当初は移行の後に回す方針だったが、同じ日に変えた。

## 進み具合

| 段 | 状態 |
|---|---|
| 1 | 済み。使用量の代数は `Yuta/Kernel/Usage/`、VM の命令と値は `research/YutaRun/Code.lean` に分けた |
| 2 | 済み。構文と名前解決は `YutaLang/Source.lean`、UK2 への変換は `UK2/Bridge`、照合は `UK2/Correspond` |
| 3 | 済み。`verify`、`replay`、`exchange`、`induct`、`compare` は旧核を import しない |
| 4 | 済み。`goals`、`draft`、`compose`、`local`、`--impl` と、単独ファイルの `run`、`check` も UK で検査し、UK4 で実行する |
| 5 | 済み。専用の状態とスレッドの構文(`Batch`、`thread`)は済み。1回の操作ごとに UK で検査した呼び出しを行い、返った状態を次に渡す。部品の接続と高階関数は、[一つの言葉](../language.md)の側にある |
| 6 | 済み。旧核と、`yuta6`、`yuta8`、`.yutap`、項を直接書く古い構文を [外した](../history/removed-commands.md)。状態の保存と復旧などの機能は失われた |

`verify` と `run` の実行は、VM の値と核の計算が一致するという [証明](uk4.md) を使い、入力ごとの照合をしない。変換結果の照合と、呼び出しの型と使用量の検査は毎回行う。

旧核は main から消した。`Yuta` が `research` と `Tests` を import しないことは [layers.py](../../Tests/layers.py) で検査する。

### 構文の統一

2026-12-25 に、Spec、Impl、Proof を書く言語を一つにすると決めた。項を直接書く古い構文(`Lower`、`Resolve`、`Open`)は UK に移植せず、統一した構文に置き換えて外す。仮説 [UK-H10](../hypotheses.md) は条件付きで成り立った。[新しい書き方](../language.md)のコマンド `yuta` は旧核を import しない。2026-12-25 に入れ替え、それまでの `yuta` は `yuta-old` という名前で残した([例の行き先](../surface/one-examples.md))。この文書のほかの箇所の `yuta` は `yuta-old` を指す。`yuta-old` も、残っていた4つの機能を `yuta` に移してから外した。新しい構文、UK2 への変換、部品の接続はその作業で扱い、ここでは構文に関係しない旧核の部分を外す。

書いた法則、型、関数と、核が検査したものの照合は [Reread](../../Yuta/Surface/Reread.lean) が毎回行う。今の `yuta` の Correspond に当たる。照合できない形は受理しない([説明](../language.md#書いた通りに訳されたかの照合))。

### 照合の仕組み

Correspond.lean(`research/UK2/Correspond.lean`) は、元の構文の枝を一つずつ等式として読み直し、変換後の項を核の計算規則で計算した結果が右辺と完全に一致することを求める。例えば `f(x) { case x { P => e; } }` なら `f P = e` を確かめる。一致しない定義は受理しない。

- 照合は、変換が途中で使うデータを参照しない。変換と共有しているのは、構文解析器、型の名前の解決、核の計算 `norm` である。この三つの誤りは照合では見つからない。
- 各等式の両辺は変数を含んだまま比べるので、個別の入力ではなく、その枝に入るすべての入力を扱う。

### 切り替えの前後の比較

| 比べたもの | 結果 |
|---|---|
| 既存の例と、それを機械的に書き換えたもの、計3998件の変換 | 受理491件と拒否3507件が、切り替えの前後で一致。受理した491件は UK2 の項も同じ |
| 変換後の項をわざと変えた741件 | すべて照合で不一致になる。うち93件は型と使用量の検査だけなら通る |
| 旧核だけが拒否していた例 | 見つかっていない |

変わったのは次の二つ。

- **エラーの文面。** 線形な欄を1回だけ使っていないとき、`Fault.budget` の代わりに「each linear field must be used once」と、欄の名前と使った回数を出す。
- **深い入力の上限。** `History.yuta` に入れ子の要求を渡すと、以前は252段、今は254段まで実行できる。

## 旧核に頼っていた経路

着手した時点では、すべてのコマンドが `.yuta` を読む段階で旧核の検査を通っていた。最後まで旧核を使っていたのは次の経路で、どれも旧核と一緒に外した。

| 経路 | 流れ |
|---|---|
| `.yutap` のプロジェクトと `build` | `YutaRun.Project`。部品の接続に `YutaLink` を使う |
| 開いた仕様、証明を引数に取るモジュール | `YutaLang.Open`、`Lower`、`Resolve` |
| `yuta6` と `yuta8` | 状態の保存、中断からの復旧、旧形式からの移行。`YutaRun/Package`、`Store`、`Packed`、`Persistent` |

## UK 自身が使っていた旧核の部品

使用量の代数(`Q`、`D`、`Mode`、`Calls`、`Fits`、行列)と VM の命令は、どちらの核にも属さない場所へ移した。`UK0`、`UK2`、`UK25`、`UK3`、`UK35`、`UK4`、`UKModel` は、試験も含めて旧核を import しない。最後まで残っていた三つは次のように分けた。

| 使う側 | 以前使っていたもの | 今 |
|---|---|---|
| `UK4/Increment` | `YutaLink.Link` の結合検査 | 受け取り側の検査の結果を引数に取る。`exact` はどの検査についても成り立つ |
| `UK35/Tests`、`UK35/Review`、`UK4/IncrementTests` | `Tests/Link` の2スロットの例 | [SlotAllocation.lean](../../research/SlotAllocation.lean) の小さい模型。二つのスロットに同じ資源を割り当てると拒否する |
| `UK0/Elimination` | `YutaRun.Direct` の宣言の模型 | 木と畳み込みを InductiveTree.lean(タグ `archive/before-release` の `research/InductiveTree.lean`) に、VM の値の表現を Layout.lean(タグ `archive/before-release` の `YutaRun/Layout.lean`) に分けた |

`UK1`、`KB`、`ST` の大部分は `YutaLink.Component` などの旧核の部品についての定理なので、旧核と一緒に外した。

旧核との比較だった `UK2/Embedding`、`UK3/Typed`、`UK25/Flow` と、`UK0` の試作(`Schema`、`Telescope`、`Tests`、`Audit`)は外した。八構文の置換と簡約が型と使用量を保存することは、UK3 が全構文について旧核を使わずに証明している。外したファイルは `git show archive/old-kernel-proofs:research/UK3/Typed.lean` のように読める。

## UK に足りないもの

| 不足 | 影響する経路 |
|---|---|
| `Surface.Machine` が、検査に通った呼び出しで必ず結果を返すことの証明。UK4 には `complete` がある | `yuta run`([説明](evaluators.md#まだ言えないこと)) |
| 永続データ(`YutaRun.Persistent` に当たるもの) | 状態の保存と復旧 |
| 変換の正しさの証明 | 保証の全体。移行の作業そのものは止めない |

変換と実行の制限の出典は [Yuta.Metatheory.5 の統合](uk35-integration.md) と [UK4](uk4.md)。

## 旧核の撤去

既存の例を統一した構文に書き直し、`yuta` を入れ替えてから、次をまとめて外した。

- `YutaCore`、`YutaCheck`、`YutaLink`
- 項を直接書く古い構文(`YutaLang` の `Lower`、`Open`、`Resolve`、`Rows`、`Certified`)
- `.yutap` の部品の接続
- `yuta6` と `yuta8`

古い例のうち、UK だけで動くものは `yuta-old` とその試験のために残した。旧核だけで動いた例は外した([例の行き先](../surface/one-examples.md))。

状態の保存と復旧、旧形式からの移行、`.yutap` の接続は失われた。作り直すときの要点は [失われた機能](../history/removed-commands.md#旧核と一緒に失われた機能) に書いた。

### 外したファイル

887個の Lean ファイルのうち260個が旧核に依存していた(旧核自身の29個を含む)。244個を外し、15個は旧核の import を消して残した。`K10/Main` は `.yutap` の入口だけを削り、`yuta-old` として残した。

| 置き場所 | ファイル | 主な内容 |
|---|---|---|
| `YutaCore`、`YutaCheck`、`YutaLink` | 29 | 旧核の本体。型付け、簡約、検査、部品の結合 |
| `YutaRun` | 26 | 旧核の項からのコード生成、`.yutap`、保存と復旧 |
| `YutaLang` | 5 | 古い構文 |
| `K10/Main` | 1 | `yuta-old` の入口。残した |
| `Tests` | 31 | 上の試験 |
| `research/CSZ` | 34 | CS17-Z5 の研究のうち、旧核の型と使用量の上に書いた部分 |
| `research/UK1`、`KB`、`ST` | 17 | 部品の境界と、資源の移り変わりの比較 |
| `research/B20`〜`B64Derive` | 66 | B2〜B6 の実験 |
| `research/` 直下と `ExecutionReview` | 51 | 生成、拡張、要求、再帰についての実験 |

- **残した15個。** `B51` の `Check`、`Conversion`、`Examples`、`Run`、`Syntax`、`Typing`、`B57` の `Cursor`、`Provider`、`Service`、`B64/Export`、`CSZ` の `Boundary`、`Protocol`、`ProtocolTables`、`Z5State`、`ST/Trials`。
- **失われた定理。** 外した244個に約1470個の定理があった。多いのは `CSZ` の308、`YutaCore` の170、`YutaRun` の146、`B53` の86。
- **[理論の地図](../theory.md) との関係。** §1〜§10 の定理は旧核に頼っていないので、すべて残った。失われたのは §11 の旧核の定理である。合流、型の保存、型の一意性、代入、検査器の正しさは、UK について別に証明したもの(`Yuta.Metatheory.confluence`、`Yuta.Metatheory.multiType`、`Yuta.Metatheory.typeUnique`、`Yuta.Metatheory.substitution` など)がある。使用量の計画の一意性(`YutaCore.Accepted.unique`)に当たる定理はない。UK は使用量を関数 `measure` で計算するので、値は一つに決まる。

## 以前の構文の撤去

2026-12-25、UK-H22。仕様からの生成、候補の探索、仕様の比較、状態の交換を [`yuta` に作り直し](../one-search.md)、以前の構文(`YutaLang`)、生成器(`YutaGen`)、変換(`UK2/Bridge`)、照合(`UK2/Correspond`)、コマンドの入口(`K10/Main`)と、それだけを調べる試験と例を外した。Lean ファイル63個(ほかに3個を移動)、Python ファイル59個、`.yuta` の例176個、標準ライブラリ `Std/` の7個になる。失われた機能は [外したコマンド](../history/removed-commands.md#以前の構文と一緒に失われた機能) にある。

**[理論の地図](../theory.md) に載っていた定理で変わったもの**

| 定理 | 変化 |
|---|---|
| `Yuta.EvaluationModel.Lower.Receipt.sound` | 消えた。以前の公開モデルの言語から核への変換についての定理。今の `yuta` では、法則の証明も普通の定義として核の検査を通る |
| `Yuta.ProgramEvaluation.Program.invoke_success` | 言い換えた。以前は入出力の文字列について、今は値について述べる。文字列への変換は以前の構文のもの |

`UK4` の一致の定理(`complete`、`agreement`、`converse`、`settles`、`observeAgrees`)、`UK35` の再利用、`Yuta.ProgramEvaluation.Increment` と `Yuta.ProgramEvaluation.Dependencies`、`Yuta.EvaluationModel.Unification`、`Yuta.Decision.Refinement` は残る。以前の構文から作った環境についての定理だったものは、検査済みの環境 [Yuta.ProjectChecking.Project](../../research/ProjectSignature.lean) か、入口の検査を引数 `verify` に取る形に一般化した。`yuta` の受理をその引数に入れて使えることは [OneIncrement](../../research/tests/OneIncrement.lean) で確かめている。

**地図になかった定理で消えたもの**

| 置き場所 | 定理 | 述べていたこと |
|---|---|---|
| `YutaLang.Draft` | `removeAt`、`guardedWithdraw`、`removeMany`、`replayMany` | 選択の撤回と再生 |
| `YutaLang.Equation` | `Lift.ret`、`fail`、`seq`、`ticks`、`traverse`、`readyLib`、`replayInstance` | 以前の等式の証明の再生 |
| `YutaLang.Exchange` | `Replacement.origin`、`Replacement.success` | 以前の `exchange` の結果の由来 |
| `YutaLang.Induction` | `markedInduction`、`observed`、`cached_eq` | `induct` の結果とその保存 |
| `YutaLang.Source`、`Thread` | `lookup_restrict`、`usesAll_perm` | 名前の表と、スレッドの使用量 |
| `B61` | `Auto` の `forget`、`omission`、`legacy`、`changeBinding`、`complete`、`Check` の `accepted`、`transport`、`forwarding`、`reuseForward`、`exportLookup` | 以前の構文で証明を省略する条件 |
| `B64C`、`B64C2` | `normalizeSound`、`projection`、`fillSafe` | 以前の構文から書き出した模型 |
| `Yuta.ProjectChecking.Bridge` | `Layout.injective`、`Layout.constructor` | 以前の構文のデータ型の配置 |
| `UK4` | `Agreement.directAgrees`、`directSound`、`Meaning.correspondence` | 文字列の入口での実行と核の一致。値の入口では `agreement` と `converse` が残る |
| `Yuta.EvaluationModel.Unification` | `publicSolutions` | 以前の公開モデルの解の形 |

**移した定理**

| 以前 | 今 | 内容 |
|---|---|---|
| `YutaLang/Relation` | [JointRows](../../research/JointRows.lean) | 複数の穴の解を独立な表に分けられる条件 |
| `YutaGen/Relation` | Polarity(タグ `archive/before-release` の `research/Polarity.lean`) | 生成と推測のガロア接続 |
| `YutaGen/Backward`、`LocalProof` | Comparators(タグ `archive/before-release` の `research/Comparators.lean`) | 比較器の列の逆算と局所証明 |
| `YutaLang/Replay` | ReplayView(タグ `archive/before-release` の `research/ReplayView.lean`) | 有限の状態での観測の学習と、続きの操作の一致 |
| `B61/Auto` | Observation(タグ `archive/before-release` の `research/B61/Observation.lean`) | 詳細を忘れても要求を保てる条件 |
| `B64C/Replay` | Capacities(タグ `archive/before-release` の `research/B64C/Capacities.lean`) | 容量についての一般化が、小さい容量の確認から出る条件 |

## 移した順番

| 段 | 作業 | 終わったと言える条件 |
|---|---|---|
| 1 | 使用量の代数と、VM の命令・値を独立したモジュールに分ける | 比較用のファイルを除く UK が、旧核の型付けと検査器を import しない |
| 2 | Rows から構文と名前解決を切り出し、旧核を使わずに UK2 の項を作る変換を加える | 既存の例で、今の変換と同じ UK2 の項になる |
| 3 | `verify`、`replay`、`exchange`、`induct`、`compare` を新しい変換に切り替える | 既存の試験の受理、拒否、実行結果が変わらない。旧核だけが拒否していた例を洗い出す |
| 4 | `goals`、`draft`、`compose`、`local`、`--impl` を移す | 同じ試験が通る |
| 5 | 状態とスレッドを UK4 に加え、単独ファイルを移す。部品の接続と高階関数は統一した構文の上に加える | 同じ試験が通る |
| 6 | 例の書き直しと `yuta` の入れ替えの後で、旧核を外す | `YutaCore` と `YutaCheck` を import するファイルがない |

**切り替えで変わったこと。** 以前は二つの核の両方を通った項だけが受理された。今は UK の検査の誤りを旧核が止めることはない。UK の検査器は [型と使用量について正しいことが証明されている](../theory.md#6-検査器の正しさ) が、変換は証明されていない。そのため、変換した項を元の定義と毎回照合する。
