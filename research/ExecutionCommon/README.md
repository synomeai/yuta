# yuta の実行経路で共有できる規則

## 現行の Issued から読む

| 問い | 本体・研究の入口 | 結論 |
|---|---|---|
| 使用量と状態変換を両方保存する必要があるか | [Action.lean](../../Yuta/Kernel/Action.lean) の `Action.restore` と `Sparse.action_iff` | 使用量を保存すれば、任意の初期使用量への作用が決まる。 |
| どの線形スロットを消費するか | [Consumption.lean](../../Yuta/Kernel/Consumption.lean) の `instructions_ok` と `Issued.partition` | 元の規則の直接の対象とモードから消費を選び、作用を消費と残余に分ける。 |
| 型族を追加した後も定義の命令を再利用できるか | [Tables.lean](../../Yuta/Kernel/Tables.lean) の `Emits.grow` と `Stored.larger` | 既存の宣言を保つ拡張では、同じ命令と使用量の証明を移せる。 |
| どの定義を実行環境に読み込むか | [Direct.lean](../../Yuta/Surface/Direct.lean) の `demand_iff` と `execute` | 保存した実行時使用量から環境を選ぶ。需要がなければ空環境を使える。 |
| どの番地の権利を渡せるか | [IssuedOnly.lean](IssuedOnly.lean) の `issuedSplit` と `select_eq` | 番地から線形な所有者への対応を仮定すると、消費対象の比較で排他的な権利を分割できる。共有分は両側から除く。 |
| ペアの左右を並列評価できるか | [IssuedParallel.lean](IssuedParallel.lean) の `pair` と [IssuedFork.lean](IssuedFork.lean) の `parallel_eq` | 一段の並列実行で逐次評価との一致を示す。可変ヒープ上の並列書き込み全体は対象外。 |

[IssuedTests.lean](IssuedTests.lean) の `sameBillDifferentInstruction` は、線形な関数を渡す式と適用する式で使用量が一致しても、直接消費が異なる例を示す。`cannotRecoverLeft` は合計の使用量だけから左右のどちらが使ったかを一般には復元できないことを示す。宣言や部分式の境界で、元の規則と各前提の導出を利用する理由がここにある。

[ActionWalk](ActionWalk.lean) の検査は本体の `Direct.checked` を呼び、型注釈の証拠を命題として添える。引数を省略すると現行本体を検査する（`stock`）。`action` と `uses` は旧版用の比較パッチを使う実験で、現在の本体にはそのまま適用できない。

```sh
bash research/ExecutionCommon/check-action-walk.sh
bash research/ExecutionCommon/check-issued-only.sh
```

## 以前の研究基準での証明

所有権の方式ごとの保証、共通化した証明と未解決の接続は [Foundations.md](Foundations.md) にまとめた。以下の表は研究用カーネル `9b559551` に対する読み順を示す。

| 調べたいこと | 入口 | 証明・実装 |
|---|---|---|
| 型検査から所有権・配置・並列実行を導出 | [ResourceAlgebra.md](ResourceAlgebra.md) | [ResourceAlgebra.lean](ResourceAlgebra.lean) の `joint`、`transfer`、`rounds` |
| 一度の型検査から命令列と構造付き出力を生成 | [DerivationIR.md](DerivationIR.md) | [Emission.lean](Emission.lean) の `Algebra.product`、[Fused.lean](Fused.lean) の `sameCheck` |
| Kernel と Machine の共通計算規則 | [CommonStep.md](CommonStep.md) | [CommonKernel.lean](CommonKernel.lean) の `introduce` と `reduce`、[Arena.lean](Arena.lean) の `dispatch` |
| 型検査から所有権付き実行まで | [Owned.md](Owned.md) | [Fused.lean](Fused.lean)、[Owned.lean](Owned.lean) |
| 文脈の分割と読み取りの終了 | [Lifetime.md](Lifetime.md)、[Partition.md](Partition.md) | [Lifetime.lean](Lifetime.lean)、[Partition.lean](Partition.lean) |
| 評価順の変更と交互実行 | [Schedule.md](Schedule.md)、[Weave.md](Weave.md) | [Schedule.lean](Schedule.lean)、[Weave.lean](Weave.lean) |
| 共有ヒープの実行と型付け | [SharedHeap.md](SharedHeap.md) | [SharedRun.lean](SharedRun.lean) が実行と番地、[SharedHeap.lean](SharedHeap.lean) が型付けと権利分配を扱う |
| 箱の省略と空き番地への配置 | [PlaceTests.lean](PlaceTests.lean) | [ContextPlace.lean](ContextPlace.lean)、[Pop.lean](Pop.lean) の `Owner.allocateAt` |
| 物理番地への代入と再利用 | [PhysicalSub.md](PhysicalSub.md) | [PhysicalSub.lean](PhysicalSub.lean)、[PhysicalSubTests.lean](PhysicalSubTests.lean) |
| 私有権の消費と共有入力の返却条件 | [Absent.md](Absent.md) | [Absent.lean](Absent.lean)、[AbsentTests.lean](AbsentTests.lean) |
| 局所解放と束縛の出口の解放、名前の縮小 | [UnifiedRelease.md](UnifiedRelease.md) | [UnifiedRelease.lean](UnifiedRelease.lean)、[ScopeProjection.lean](ScopeProjection.lean) |
| 単一の実行列での解放番地の選択 | [ReleaseOrder.md](ReleaseOrder.md) | [ReleaseOrder.lean](ReleaseOrder.lean)、[ReleaseOrderTests.lean](ReleaseOrderTests.lean) |

## 研究コードの検証

現行のツリーでは、このディレクトリで `sh check.sh` を実行する。評価結果の対応、命令の生成、物理ヒープの読み取り、不要な行の返却とその反例を、現在のカーネルと `research.Memory` を使って検査する。生成物は一時ディレクトリに置く。

旧版の独立した評価器と生成 C の比較を再現するには、研究コードも当時の版に揃える。研究コード `7d8d58ca` の `research/ExecutionCommon` で、カーネル `9b559551` のチェックアウトを指定する。

```sh
sh check.sh /path/to/9b559551
```

直接コンパイルまでに絞る場合は `check-direct.sh`、構造付き出力の検証までは `check-common-step.sh`、物理番地への代入と解放列の検証までは `check-physical-sub.sh` に同じ引数を渡す。後の二つはカーネルの `Yuta.Surface.Runs` と `Yuta.Surface.Memory` がビルド済みであることを前提とする。モジュールの順序と検査項目は [check.sh](check.sh) で管理する。

## 初期調査の位置づけ

続編の [Projection.md](Projection.md) で簡約と消去の順序を検証し、[Generate.md](Generate.md) で型検査から実行可能な木を生成した。以下はその前段階の調査記録。

対象は [synomeai/yuta caa80432](https://github.com/synomeai/yuta/tree/caa80432a8fa89f5a205e4ca1d327e372b26e2f2)。下のパスはこの版を指す。[ExecutionCommon.lean](ExecutionCommon.lean) は独立した研究用証明。製品の評価器は変更していない。

## 判断

まず既存の `Memory.Tree` を「どの値が実行時に残るか」を表す共通の構文にする。手始めに、同じ消去を二度記述している `Memory.Erase` と `TreeAt` のうち、前者の利用箇所を後者の射影に移す。全プログラムを先に展開する設計を共通化すると、定義の共有とモジュール別コンパイルの余地が狭まる。木を作る単位と、実行中の箱の持ち方は別に選べるようにする。

## 実際の入口

- **run**　`Yuta/Surface/Link.lean` は入力を受理した後、全項目に本体があれば `Kernel.load` と `Machine.view` を使う。穴があれば展開した項を compute に渡して `UK25.payload` を取る。どちらも最後は `readView`。この版の通常経路は二重に実行していない。
- **抽象ヒープの証明**　`Yuta/Surface/Memory.lean` と `Kernel/Memory/Frontend.lean` は穴のないモジュールで、展開済みの項に対して `erasePaid` を使う。`acceptedEval` は消去木の存在を証明する。`TreeAt` は Prop の関係であり、これだけでは CLI が呼べる消去関数は得られない。
- **build**　`Surface/Compile.lean` の `eval` は式と記号値を扱い、特殊化やレイアウト決定を進める。`IR.Check.program`、`Rows.finishTyped`、`Pool.specialize`、`Deep.Check.checked` を含む経路がある。抽象ヒープ機械の Program をそのまま入力にしてはいない。

## どこが重複し、何を残すか

以下のファイルは Yuta/ 以下。推奨は今回の判断であり、実装済みの変更ではない。

| 境界 | 現在の違いと既存の接点 | 推奨 |
|---|---|---|
| モジュールの名前と値 | Surface/Machine.entries は必要な定義を環境に保持。Memory は scope.at_ で本体を展開。Compile.prepareWorld は名前と依存を準備 | 同じ名前が指す値の対応を証明する。展開したときの確保回数を共有版に移さない |
| 型注釈の消去 | Kernel/Erase の Many.erase は実装の比較用。対の型や動機を隠すが実行しないフィールドを選別しない | 実行用消去と区別する。対の型を先に消すとモードの決定に必要な情報を失う |
| 実行用消去 | Kernel/Memory/Compile の Erase と Tree の TreeAt は app、split、依存する対、コンストラクタ、再帰の腕を並行に定義 | factor と treeProgram により TreeAt に集約可能。Erase.rec を使う既存証明は先に移植する |
| 使用量と捕捉 | Paid.tracks が型の使用量を Tree.reads に結び、Tree.use が Frag.uses を結ぶ。Surface の free は型中の名前も拾う | 実行時捕捉は Tree.reads を基準にする。型解決の依存は保存する。ω から正確な使用回数を復元しない |
| 消去した引数の位置 | Machine.genAt は absent を残す。Memory.ArgsOf は skip で詰める。Compile は型から unit と分かる場合も省ける | モード列と残す位置の対応を共有。物理的にゼロ語の値は別の最適化とする |
| 閉包 | Machine.evalAt は関数値に環境全体を保持。Memory.Frag.fn は captures と compact を使う。Compile.trim は free で環境を絞る | 捕捉位置と詰めたスロットの対応を証明する。環境の長さを同一視しない |
| 再帰と場合分け | Machine.dispatchAt は引数と routes を対応付けて再帰。Memory.Frag.dispatch は腕にブロックを割り当てる | 残るフィールド順と再帰対象の対応を先に共有。生成したコード列の同一性は不要 |
| 観測結果 | Kernel/Payload の View と Kernel/Memory/Readback の Data は対とタグ付きノードの木 | data_view と view_data で双方向変換。共通の下位モジュールに型を置ける。関数値の同一性は含まない |
| 実行の正しさ | Surface/Runs と Memory/Main はそれぞれ核の正規形に結び付く | displayed で表示からヒープ読出しまで接続。Compute は依存型の計算と開いた項のため残す |
| 中間表現 | Memory.Program は消去後のスタック操作。Surface/Wasm の Fn、Body、Rows の型付き情報は語、局所変数、分岐を扱う | 意味を定める層と機械向けの層を区別。LLVM には後者の移植可能な部分を検討する |
| 生存性 | Surface/Wasm.prune は不要な命令を除く。Deep.needed は呼出しを越えて保存する変数を求める。Pool は回収対象を追う | オペランドの列挙と定義の除去を共有候補にする。保存集合をそのまま解放許可にしない |
| 所有権 | Memory.owned は複製不可能な型の箱に関する不変条件。Pool.localPlan は具体的な回収サイトを検査。WasmMemory は幅、世代、空き一覧を扱う | 単独所有から再利用までの間に、生存箱と番地、幅、呼出し時の共有の対応が要る |
| モデルと出力 | Wasm.run は語の評価。WasmMemory は番地付きで trap も扱う。生成バイト列はさらに別 | 演算の意味と失敗条件を定めて変換を証明する。LLVM の整数幅、桁あふれ、配置も別途必要 |

Demand.prepareCode_eq は既に genAt との一致を証明している。Surface.Compile も Machine.demand と free を利用している。これらは重複した未検証の実装として数えない。詳細は対象版の [抽象ヒープ](https://github.com/synomeai/yuta/blob/caa80432/docs/design/memory-safety.md) と [Wasm](https://github.com/synomeai/yuta/blob/caa80432/docs/design/wasm-memory.md) を参照。

## 今回検証した境界

1. `Common.factor` は任意の文脈で直接消去できることと、同じ Frag に落ちる TreeAt の木の存在が同値だと示す。既存の TreeAt.lower の逆向きを、引数列と再帰の腕を含めて証明した。`treeProgram` は生成される Program の集合が変わらないことを示す。Surface.genAt や Compile.eval がすでに同じ木を経由するという主張は含まない。
2. `Common.budget` は空の外部スロット、整合したシグネチャ、Spends と Erase のもとで Mask を導く。既存の erasePaid、Erase.unique、Paid.tracks、Tree.use を使用。`differentDemand` は型注釈にだけ外側の変数を含むラムダで free と実行時捕捉が異なる構文上の反例。受理済みの閉じたプログラムの反例とはしていない。
3. `Common.displayed` は、検査を通った穴のないモジュールで load と view が成功したとき、すべての対象生成結果について、同じデータが最終ヒープから読めることを示す。正規形の一致に加え、対・タグ・順序・消去位置を再帰的に照合した。表示の文字列化、関数の比較、逆向きの固定燃料での成功、実行時コストの一致は含まない。
4. `Threaded.exactRun` は任意の Program と任意のステップ数で、未実行の命令列をブロックごとに分け、戻り先を保持する実行と元の状態が復号後に等しいことを示す。失敗や解放待ちも含む。命令本体は既存の execute を再利用。Lean のリストの末尾を使う模型で、数値の命令番地や LLVM IR への変換は未検証。

## 次の実験

1. 型検査成功時の証拠から Tree を返す実行可能な関数を作り、成功時の TreeAt と受理範囲での生成可能性を別々に示す。最初は閉じた項で行う。
2. Tree から元の位置を保つ Surface.Code と、詰めた Memory.Frag へ変換する。消去した先頭フィールド、捕捉するラムダ、再帰の腕を最小テストにする。表示結果に加え、消去した式が実行されないことを検証する。
3. 名前を残したモジュール境界へ拡張する。型検査だけに必要な依存と、実行時の捕捉を別々に保持する。その後、Wasm の型付き IR のうちターゲットに依存しない部分と LLVM の接続を検討する。

## 初期調査の再検証

指定コミットのチェックアウトのルートで、下記の proof をこのファイルと同じディレクトリにある Lean ファイルの絶対パスに設定する。

```sh
lake build Yuta.Surface.Memory Yuta.Surface.Runs
lake env lean "$proof"
```

検証時は依存する Yuta 以下の Lean ファイル149本の Git blob SHA を指定コミットと照合した。手元の旧版 443b2eeb には Memory モジュールがない。

## 個別の研究記録

[型付け導出と実行命令・所有権の対応](Instructions.md) に、直接解放と参照カウンタの省略条件をまとめた。

[参照数を持たない領域版 Machine](Arena.md) は、共有を許したまま既存の型付けと所有権の証明をつなぐ。

[使わない箱を命令生成の前に消す](Residual.md) に、簡約後の型付けと領域版 Machine の接続をまとめた。

[型付け導出から解放権を追う](Flow.md) に、複製できない箱の権利保存則と型宣言を使った返却をまとめた。

[所有権保存則からヒープの整合性を定める](Live.md) では、最新の箱に限らず非共有データを分解直後に返す。

[消費した権利から解放操作を得る](Transfer.md) では、app・split・elim・drop の個別返却と既存の論理的消費の対応を全実行にわたって証明した。

[共有の有無を判定せずに返却する](Bare.md) では、SlotsOK と Grant が成立する範囲を絞り、実行時の共有の印を消した。

[確保順によらない一意性と消費](Unique.md) は、SlotsOK と Grant の最小の共有範囲、消費後の別名を通じた読み取り禁止、世代付きの一括返却を扱う。

[型付けから得られる共有可能性と解放](Ports.md) は、引数・戻り値・捕捉値・各欄の複製可否と、命令列を走査しない解放規則を扱う。

[使用量の証明と所有権保存](Conserve.md) では、使用量による権利移動と reuse の借用を証明し、直接のコード生成と既存の領域管理をつなぐ。

[代入と戻り値の寿命](Lifetime.md) では、古い箱の由来を引数と捕捉値に限定し、結果と呼び出し元からの読み取りだけで領域の返却条件を表す。

[関数を越える領域の返却](Boundary.md) では、代入と使用量が与える上界を、呼び出し後の文脈に基づく実行可能な返却規則につなぐ。

[文脈の分割と物理的な所有権](Partition.md) では、確保順を返却判断に使わず、共有を許したまま各ステップの非共有行と読み取り可能性の一致を示す。

[統合された型検査から所有権付き実行へ](Owned.md) では、Fused の同じ出力に対して、正規化・実行結果と命令ごとの物理的な所有権分割を結ぶ。

[評価の依存先と共有領域の寿命](DependencyRun.md) では、共有印なしで古い領域を返せる必要十分条件と、区間の間に残る箱の扱いを検証する。
