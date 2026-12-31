# 型付け導出を共通IRとして使う

[DerivationIR.lean](DerivationIR.lean) は、閉じた入口の型検査に成功したあとで
評価順と配置を選び直せるかを検証する研究実装。
[DerivationIRTests.lean](DerivationIRTests.lean) とともに
`sh check-common-step.sh /path/to/prepared-kernel` で検査する。
研究用カーネルは従来の ExecutionCommon と同じものを使う。

## どこまで共通にできるか

閉じた入口では、展開済みの `Expr` と型検査の証明を基準にできる。
証明が実行時に消えるため、命令を作るタイミングによって残すデータが変わる。

| 実装 | 型検査後に使うもの | 残す理由 |
|---|---|---|
| [RulesOnly.lean](RulesOnly.lean) | 展開済みの式 | 式から逐次・並列の命令を作り直せることを示す |
| [WalkEmit.lean](WalkEmit.lean) | 式、推論型、使用量、命令を作る関数 | 型検査中に得た情報を命令生成に使い、分割の深さを後から選べる |
| [Fused.lean](Fused.lean) | 式、推論型、使用量、選んだ出力 | 同じ検査から複数の出力を選べる。`LocalRelease` は消去前の情報も使う |

`TreeAt` と `Paid` は命令生成と所有権の証明を結ぶ。
木そのものは構造を指定した出力で使う。通常の機械用出力には不要。
[OriginDrop.md](OriginDrop.md) で扱う共有元の外箱の解放には、
その箱を確保した場所と解放権を結ぶ証明も要る。

## 消去前の解釈を選ぶ

[Walk.lean](../../Yuta/Kernel/Walk.lean) の `WalkWith.project` は、同じ規則から二つの結果を選ぶ。
検査専用の `OneContext.walk` は `project false` を使う。成功時の値は `Good` で、
フィールド列にも生成用の式のリストや関数を持たない。
生成も必要な `WalkWith.walkBoth` は `project true` を使う。
成功すると、展開済みの式、推論型、対応する証明、一つの継続 `Visit.resume` を返す。
子の検査、束縛の導入、直接のラムダ適用の代入はこの再帰にある。
`Demand` は子を持たない要求で、応答の型を指定する。

| 同じ検査結果 `v` への要求 | 応答 |
|---|---|
| `v.resume (.use live)` | 従来の `Good.use live` の使用量計算と証明 |
| `v.resume (.emit src env)` | 出力方式と環境に応じた `C D.sig S.ctx (S.at_ t)` |

生成側からも `Visit.good` で同じ検査結果を復元できる。
`Visit.reconstruct` はこの結果と生成への応答から元の継続全体が復元できることを示す。
個別の `Build` フィールドは廃止した。`Target` は生成時に各規則の出力を組み立てるために残る。
[Fused.lean](Fused.lean) の `check` では入力の予算検査が通ってから生成を要求する。
宣言済みの本体は `prepare` で先に処理する。継続への再要求はメモ化を意味しない。

### 検査の共有

型付け規則の分岐は `WalkWith.rule`、より小さい式への再帰は `WalkWith.descend` にある。
`project` は状態に `Unit` を渡す。`DAG.cached` は同じ再帰に `UK2.Shared.memo` を組み合わせる。
`sharedWalk` が式の大きさから選ぶのはこの二通りで、共有側にも燃料や別の規則表は要らない。

同じ文脈の子は表を引き継ぐ。束縛や直接適用の代入で `Known` が変わると空の表から始める。
アドレスは検索位置の決定にだけ使い、命中時には式の等しさを確認する。
各項目は `Result (walk ok n t)` なので、再利用できるのは同じ結果に限られる。
`rule_pure` と `sharedWalk_eq` が表の有無による結果の一致を示す。
同じ部分式の検査を共有しても、フィールドごとの使用量は加算する。

Lean の等式証明が扱うのは結果である。生成用の継続が実装にも残らないことは、
`lake build yuta` 後に `python3 Tests/walk_projection.py` で生成 C の関数参照を調べる。
使用量を遅延計算する関数やキャッシュの費用は残る。

### 導入・消去で確定する情報

カーネルから Machine への import はない。

| 規則 | 検査・使用量から生成側に渡すもの | 出力形式に依存する操作 |
|---|---|---|
| 変数、束縛 | `Bindings.put` での代入、`Bindings.bind` での文脈拡張 | 変数と弱化の表現 |
| 型、族 | `erased` の証明 | 即値などの表現 |
| ラムダ、適用 | 束縛モード、`emitApp` の Π 型の導出 | 閉包、呼出し |
| ペア、分解 | `emitPair` の Σ 型への合流、`opens` の Σ 型の導出 | 構築、分解、分割深度 |
| データ、分岐 | `declNeeds` で存在を保証した宣言と、構築時の行 | フィールドと分岐の配置 |

`emitApp` と `emitPair` は正常な導出で形が一致しない場合を排除する。
`Fused.runtime` と `LocalRelease.target` に既定のモードや空の宣言を渡す経路はない。
宣言の検索は生成要求の処理中にカーネル側で行う。型検査と使用量計算を含めた
検索回数が一回という保証はない。生成された Fused の C では再検索を検査する。

`WalkEmit.pairLanes` は任意の改名と両フィールドの全モードについて、
深度 0 では逐次、深度 n+1 では深度 n の子の仕事を元の位置に並べることを示す。
消去された位置には空の仕事が入る。`appLane` は一般の呼出しを一つの仕事に保つ。
`pairSplit` は二つの線形フィールドについて親の `Spends` から子の使用量を取り出し、
同じ生成器の読み取りマスクと `Stock`、重複のない権利を使って左右両順の分割を示す。
入力の重複読み取りは `reuse` に限られる。並列実行の結果については
閉じた入力と許容されたスケジュールを扱う `parallelResult` を参照。

### Target と Machine の構築規則

カーネルの `Target` は九つの操作の型を定める。実行用の実装は
[Fused.lean](Fused.lean) の `Algebra.generators` が既存の `Algebra` から作る。
各生成器は変数番号の付け替えを受け取る関数で、新しい構文木を保持しない。

- `runtime` は生成器に `Code.correct` の証明を付ける。固定個数の引数を取る
  七操作の生成関数は定義上同じになる。
- 可変長の `node` と `dispatch` は、各子の `Code.gen` を `inputs` と
  `methods` の中で取り出す。`node_gen` と `dispatch_gen` は、先に
  `Each.map` で生成器の列を作る仕様と、任意の改名で一致することを示す。
- [LocalRelease.lean](LocalRelease.lean) は Π 型と Σ 型をそれぞれ適用とペア分解で受け取り、
  `decideAfter` の結果をその命令に直接記録する。族の分岐には宣言表を使う。
  解放候補専用のターゲット、`Target.product` による二重生成、後からの照合を省いた。
  従来の `WalkEmit.Code` は証明内にだけ存在する。
- [Issued.lean](Issued.lean) は解放指示付きの逐次命令と深さ別の仕事を生成する。
  `interleave` は独立したストア上の実行順序の自由度を扱う。
  [LocalRelease.md](LocalRelease.md) に証明の前提と限界を記載した。

### 使用量の証明と生成物

`OneContext.Paid` は `Via Sparse.den` の特殊化で、使用量の規則を実行する。
`Fused.realize` は同じ `Via` を使って、成功時に使用量と生成物の組を返す。
`realize_some` によれば、その組が `(u,x)` となる必要十分条件は、
元の使用量計算が `u` を返し、文脈の予算を満たし、かつ `x = v.resume (.emit src env)` となること。
`realize_usage` は生成物を捨てると、どの出力方式と環境でも予算検査後の使用量が
失敗も含めて一致することを示す。`check_realized` は使用量と生成物を同じ `v` に結び付ける。

現在の [関数適用と対の構築](../../docs/kernel/one-context.md) では、型検査で得た情報を
`Accounting.appR`・`Accounting.packR` と命令生成の両方に渡す。
この共有だけでは型検査全体の正規化回数は決まらない。
[WalkEmitTests.lean](WalkEmitTests.lean) にある閉じた `Bit` の二つの構築子は型と使用量が同じでも命令が異なるため、
最終的な `Sparse` から命令を復元することはできない。

[WalkEmit.lean](WalkEmit.lean) の `realized` は、得られた生成物について
逐次実行の所有権保存と任意の分割深度での安全性を結び付ける。
ヒープ上の権利の分配には引き続き `Stock` と読み取り対象の対応が必要になる。

`SourceResult` は展開した式、推論型、使用量を保持し、既存の `TermOK` と型の変換可能性、
強正規化性を証明する。Lean の命題として書いた証明は実行時に消える。

```lean
open Fused

-- Kernel のみ
compileKernel d x a

-- 実行側のみ
compileRuntime Algebra.machine d x a

-- 展開した式と実行用の命令列
compileFor Algebra.machine d x a
```

上の入口は [KernelAlgebra.lean](KernelAlgebra.lean) を import して使う。
論理計算には型検査時の `Good.out` と強正規化の証明を使う。
`kernel` は各規則の追加出力を `Unit` にする。実際の `compileKernel` は
`walk` の結果を `checkWith` に渡し、宣言の生成環境も作らない。
`compileKernel_eq` は従来の `compileSource kernel` との結果全体の一致を示す。
`runtime alg` は適用や対の型、構築子のフィールドのモードを使い、
実行に必要な子を選んで命令を組み立てる。
`Fused.compile` は三つ目の入口に対応する。

`WalkWith.Target.product` は消去前に解釈を組み合わせる。
[Emission.lean](Emission.lean) の `Algebra.product` は実行用の解釈を組み合わせる。
後者だけでは Kernel を表せない。`noErasedKernel` は既存の
`Projection.Limits.noRecovery` を任意の消去後の解釈に拡張する。
同じ型、同じ使用量、同じ消去木から、異なる二つの正規形を区別できないためである。

### 何が同じか

- 現行の `forgetWalk` は `project_eq` で検査専用と生成付きの結果を結ぶ。独立した照合には [WalkReference.lean](WalkReference.lean) を使う。参照版の再帰に対する帰納法で、失敗を含む検査結果全体の一致を証明する。
- `check_original` は任意の開いた文脈でも、生成結果の式、推論型、使用量が同じ検査の `Good.out`、`Good.ty`、`(Good.use true).run` から得られることを示す。
- `sameCheck` はキャッシュと出力方式を変えても、受理の成否と成功時の三つの値が一致することを示す。使用量の等式は `Sparse` 自体について成立する。
- [WalkEmit.lean](WalkEmit.lean) は [ResourceAlgebra.lean](ResourceAlgebra.lean) の `backend` を使う。`Spec.correct` と `Code.atId` から逐次断片と全分割深さでの一致を導く。`WalkReturn` も同じ断片を使う。

この統合はソースの型検査を対象とする。正規化や使用量計算まで一走査で済むという保証はない。

`source_ok` はどの解釈でも受理範囲が同じことを示す。
`kernelBeside` は `sameCheck` を使い、展開した式、推論型、使用量が Kernel 単体と一致することを示す。
`runtime_projection` は任意の実行用解釈で出力の一致を示す。
`separate` は両側の単独コンパイルと
同時生成で、推論型の変換可能性、同じ使用量、任意の燃料での論理計算、
正規形、要求順、実行側出力の一致を示す。
[KernelAlgebraTests.lean](KernelAlgebraTests.lean) に、同じ命令列へ消去される
添字の違いを Kernel が正規形に残す例がある。

## 実行側の出力を選ぶ

| 入口 | 実行側の出力 |
|---|---|
| `Fused.compile d x a` | 従来と同じ機械用の命令列。中間の木の構築を省く |
| `DerivationIR.compile d x a` | スケジュールを後から選べる木 |
| `Fused.compileFor (structured.product machine) d x a` | 同じ本体検査で木と機械用の命令列を生成 |

ここで `structured` と `machine` は `Fused.Algebra` の定義。
`IR d x a` は構造を残す解釈の出力と、コンパイル成功の証明を持つ。
実行時に保持するのは推論型、使用量、木、計算・正規化・評価順の関数。
`IR.compute` と `IR.normalize` はこの出力の関数を直接使う。
`IR.output` は従来のコンパイラとの比較用に証明内だけで使う。

## 何を証明したか

`IR.paid` は得られた木に対応する `Spends` と `Paid` を与える。
`interpret` は任意の解釈について、出力がこの木を同じ操作で畳み込んだ結果と
等しく、元の名前に対する使用量、任意の燃料での計算、正規形、論理的な評価要求順が
一致することを示す。`product` は二つの出力を同時に作ったときにも、
片方の木がもう片方の出力を正しく説明することを示す。
新しいバックエンドについては、各操作が対象機械で意図した意味を持つことを別途示す必要がある。

従来の `Generate.generate` による型検査後の再走査を外した。
木全体の畳み込み `Algebra.eval` は仕様の記述用で、`walkBoth` は子の生成結果を直接使う。
型注釈の検査、正規化、名前の展開、ラムダの由来を保存する代入、
分割や命令生成の処理は残る。すべての処理が一走査になるという主張は含まない。
生成 C に対する検査と実行例は速度やメモリ使用量の測定を含まない。

## 同じ導出から選べる実行

| 操作 | 保証 |
|---|---|
| `compile` | `projects` が Fused と受理範囲の一致を保証 |
| `IR.compute`、`IR.normalize` | `projections` が任意の燃料での計算と正規形の一致を保証 |
| `IR.run` | `serial` が命令列の一致、`projections` が所有権付き逐次実行との一致を保証 |
| `IR.plan depth` | `sound` が分割結果を元の項の計算に接続 |
| `launch` | `execute` が全ての許容順序で同じ終了状態と各途中状態の配置を保証 |
| `address`、`read` | `disjoint` と `ledger` が番地の非衝突と全体の世代付き権利の整合性を保証 |

`depth = 0` は一つの計算。`depth = 1` では外側のペアや引数のある
構築子を分割する。深さを増すと、その内側の同じ形の構築も分割できる。
引数のない構築子は一つの計算として残す。消去したフィールドは論理的な順序を保つ
ための空のプログラムになり、命令数はゼロ。各レーンの番号はフィールドの出現位置で
決まり、同じ項の繰り返しも区別する。分割時に束縛子を越えない。

`parallel` では任意の合法な交錯に対して同じ結果の族を一度選べる。
合法性は各レーンへの射影がその命令の順序通りで、欠落・重複がないこと。
これは命令数を実行前に計算せよという要件ではない。`launch` はレーン番号列を
受け取って Weave.drive を実行する。完了後の追加ステップはそのレーンを
none にし、途中の列は途中状態を返す。スケジューラ自体は提供しない。

## 配置と限界

幅 n のときレーン i のローカル番地 k を i + n × k に写す。読み取りは剰余で
レーンを、商でローカル番地を得る。行内部のポインタはローカルのままなので、
子にも親と同じレーン番号を適用する。`Placed` は読み取り可能な行とその子の
安全性を保証し、`ledger` は各レーンの台帳を一つの有効な台帳にまとめる。
台帳の存在は各時点の保証であり、物理アロケータの更新履歴や効率の保証を含まない。

並列実行の結果はレーンごとのスタックとストア。論理的な再構成が元の項と同じ
正規形へ進めることを証明した。分割した親の箱を一つの実ヒープ上に再構築する
処理、レーン間のポインタ受け渡し、共有入力の自動分割、OS スレッドでの同時実行は
対象外。束縛内の reuse は従来の意味で使える。逐次経路は RegionRun の共有印を
引き継ぎ、レーン内では既存の Live.retire を使う。両経路の残存ヒープの同一性や
最小性は要求しない。

## モジュール境界と編集後の再検査

既存の `OneContext.linkAll` による部品の結合と、一つの環境内での途中再開を区別する。
[Incremental.lean](../../Yuta/Surface/Incremental.lean) の `Env.resume_eq` は、
検査済みの宣言列の直後から任意の続きだけを `checkChunk` に渡せることを示す。
入力は展開後の `Made` の列で、出力の環境と履歴は先頭からの検査に一致する。

`Env.retype_eq` は、定数の型を変更したときの `Env.revise` を全再検査に結び付ける。
開始時の履歴が空で、履歴が `Env.push` の成功によって作られた場合が対象。
`Env.know` による記録だけではこの前提は得られない。
一般の変更では、比較が真なら宣言が等しいという仮定を `revise_eq` に渡す。
`Alias` の比較は表を省くため、任意の別名置換にこの仮定を使うことはできない。
現在は最初の変更より後をすべて再検査する。式の表は別の環境へ持ち越さない。
