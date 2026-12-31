# 評価と正規化の実装はいくつ要るか

2026-12-25、UK-H23。`Surface.Machine` は 2026-12-26 から [1つの文脈](one-context.md) の項を計算し、`runs` もその形で証明し直した。

[現在の実行経路](#現在の実行経路)と[統合の方針](#何を一つにするか)を下に示す。次の表には過去の実装と研究用の実装も含む。

| 実装 | 役割 | 判断 |
|---|---|---|
| `Yuta.Term.compute` | 環境と、変数で止まった値による正規化。型の比較、原文の検査、照合、探索で使う | 本体のない宣言が残る場合の実行にも使う |
| `Yuta.Metatheory.Closed` | 閉じた項だけの環境評価 | `compute` の特別な場合。UK-H17 で削除 |
| `Yuta.Decision.Total.nf` | 停止の証明を受け取り、固定上限なしで正規形を返す | [Direct](m1-direct-normalization.md) で内部燃料・再試行も撤廃。M1 の共通実装 |
| `Surface.Machine` | 実行時に消えるものを省いたコードと、その実行機械 | 閉じた検査済み呼び出しは十分な深さで成功し、観測結果が `computeAt` と一致する |
| `UK4` | 一階の関数のコンパイラと機械。以前の処理系の実行に使っていた | 今は消せない。下の「UK4 について」 |

## 現在の実行経路

[コマンド](../../Yuta/Surface/Main.lean)から見た通常の検査と実行の成功経路を示す。呼び出しごとに評価するのは一方だけである。型の比較や引数の型の正規化には、どちらの経路でも `compute` が使われる。

実装の選択や別の候補の検査で未解決の項目が残った場合、CLI は不足分を報告し、実行用のセッションを作らない。`run` と `exchange` は入力を一度パースし、全行の名前の確認に使った構文木を `CheckedWorld.runParsed` に渡す。文字列を受け取る `World.run` と共通の [World.runWith](../../Yuta/Surface/Link.lean) で、依存する引数の型を順に確定する。

```mermaid
flowchart TD
  src[".yuta の構文解析と実装の選択"] --> check["名前解決・Expr の構成・型と使用量の検査"]
  check --> world["モジュールの接続と原文の照合を経た CheckedWorld"]
  world --> report["検査結果の表示"]
  world --> input["run の入力を読み、呼び出し式と期待型を構成"]
  input --> view{"全宣言に本体があるか"}
  view -->|はい| closed["compileCall から検査済みの Issued"]
  view -->|未定義の宣言あり| opened["checkedScope から代入済みの項"]
  closed --> link["loadModule で必要な宣言を評価"]
  link --> machine["生成した関数を実行"]
  opened --> kernel["compute で正規化"]
  machine -->|heapView| data["共通の観測木 View"]
  kernel -->|payload| data
  data --> print["戻り型に沿って readView で復元して表示"]
```

- [モジュール検証](../../Yuta/Surface/Derivation.lean)の `verify_checked` により、CLI は空の履歴で `certify` と `release` を使い、編集用のセッションを組み立てずに同じ `CheckedWorld` を得る。原文との照合は、検査した宣言が入力の意味と一致することを確認する。通常の CLI は別プロセスの検査履歴を引き継がない。
- [型検査](../../Yuta/Kernel/Walk.lean)の `WalkWith.project` は、検査だけのときに命令を作らない。モジュールに本体を登録するときは使用量と遅延した実行関数・所有権情報を `EntryCode` に保存する。コマンドが検査だけでも、モジュールを構成する段階ではこの保存が起こる。
- [閉じた呼び出し](../../Yuta/Ownership/JointInitial.lean)では、`loadModule` が `Direct.foldEntries` で使用する宣言を選ぶ。必要な宣言を順に評価し、得られた環境で呼び出し式を実行する。宣言本体の再検査も `Code` の構築と再解釈も要らない。
- [開いた呼び出し](../../Yuta/Surface/Link.lean)では、呼び出しと無関係な宣言が一つ未定義でも、自由変数を区別する `compute` を使う。例えば未定義の値が消去される添字にだけ現れれば、残りの値を表示できる。表示する欄で未定義の値に突き当たれば、その旨を報告する。

## 何を一つにするか

計算の意味は、文脈の下で検査した `Expr` の簡約で決める。消去済みの `Code` にもう一つ独立な意味を与える必要はない。実行側で決めるのは、検査で選んだ欄をどう保持し、計算をどこまで進め、結果をどう取り出すかである。

### 実行可能な定義と一般定理の対応

| 責務 | 計算するもの | そこから導く性質 |
|---|---|---|
| 文脈の縮小 | [dependencies](../../Yuta/Kernel/ContextStrengthening.lean) は元の位置を持って文脈を一度降りる | `dependencies_cons` は先頭の束縛を残す場合と落とす場合の式。`Yuta.Minimality.context` により、要求した位置とその型の依存を閉じた最小集合になる。定義を簡約して得られるあらゆる同値な文脈の中での最小性は主張しない。 |
| 型と使用量の確定 | [Checked.resolve](../../Yuta/Kernel/Walk.lean) が指定したモードの使用量と予算条件を検査し、成功時の処理に導出を渡す | `Checked.resolve_map` により、同じ条件の決定手続きを変え、成功時の処理を合成しても失敗を含めて結果が一致する。[空文脈](../../Yuta/Ownership/CheckedEmission.lean)では `nilCap` で予算を静的に証明する。使用量自体の失敗は残る。 |
| 使用量と状態変換 | [Via](../../Yuta/Kernel/Realization.lean) の検査結果から必要なときだけ作用を得る | [Via.action_iff](../../Yuta/Kernel/Action.lean) は任意の使用量規則について、結果の作用が指定したものと一致する条件を示す。`Action.split_iff` で作用の合成を使用量の和に帰着する。 |
| 宣言の読み込み | [Direct.environment](../../Yuta/Surface/Direct.lean) が空環境の選択、必要な宣言の評価、未使用位置の保持を決める | [environment_map](../../Tests/NativeRun.lean) は、空の値と各断片の評価を保つ写像が、失敗を含めてモジュール全体の環境を保つことを示す。 |
| 照合の停止尺度 | [nodes](../../Yuta/Surface/Reader.lean) と `nodesAll` が項と引数列を数える | `nodesAll_eq` により、各引数のサイズを合計した値と同じになる。実行時にサイズのリストを作らない。 |

次の組は入力や必要な情報が違うため、片方を消すには追加の根拠が要る。

- `Yuta.Typing.Types` や `Admit` は任意の導出を対象とする。`WalkWith.project` は検査の順序と失敗も扱う。`Walk.joint_iff` が型と使用量の両方を、`Walk.bill_iff` が型の存在と使用量を結ぶ。導出に対する帰納法は弱化や代入に使う。
- 通常の関数適用では `Yuta.Typing.applyWith` が得た Π 型の引数モードを、対の構築では `Yuta.Typing.packAt` が得た Σ 型の各成分のモードを使用量規則に渡す。使用量を求めるために同じ型を再び正規化する必要がない。
- `footprint` は型注釈も含む名前を扱う。`Direct.demand` は実行時の使用量を読む。型だけに出現する変数があるので、後者を文脈縮小に流用できない。
- `Eval.fields` は二つのリストを同時に辿り、`Val.feed` は組のリストへの帰納法を提供する。`strictFields_eq` により実行時に組のリストを作らずに済む。同様に代入や弱化の共有版は、[Sharing](../../Yuta/Kernel/Sharing.lean) の等式により実行時に選ばれる。
- 直接消費できる名前を決める `Scope.consume` と、物理番地の権利を示す `Layout` は前提が違う。使用量の等式だけでは、別名からその番地を読めないことまでは決まらない。

### 消去の判断をどこに残すか

[同じ組を二通りに検査する試験](../../Tests/OneMachine.lean)では、`pack A (succ zero) zero` の項は同じで、`A` の定義だけが違う。第一成分を実行時にも使う組は `[1, 0]`、消す組は `[0]` として観測される。どちらも核の正規形から読んだ結果と一致する。書かれた項だけではどちらの組を作るか決まらない。

[型付け規則](../../Yuta/Kernel/SlotCode.lean)が型と使用量を決めるとき、実行に残す操作を一度だけ `Output.build` で選ぶ。`Output.emit` が返す `Fragment` の実行時のフィールドは `atSlots` 一つ。`Output.code` と `Fragment.code` はこの同じ関数に `Emission.instructions` を渡す。明示的に命令を求めるたびに構文を作り、命令のキャッシュは持たない。`model_instructions` はこの解釈が命令を保存することを示す。

診断用の [Kernel.observe](../../Yuta/Surface/Observation.lean) は `loadAt` で参照用の命令を実行し、観測に成功すると `answer` で正規形を求める。[diagnostic_eq](../../Tests/ShortCircuit.lean) は任意の実行深さと観測深さで、失敗も含めて旧評価器と同じ観測結果になることを示す。通常の CLI はこの診断を呼ばない。

開いた項では `checkedOutput_iff` と `checkedScope_iff` により、検査中の `Good.out` を再利用して文脈の代入を繰り返さずに済む。正規化自体には自由変数や型の情報が要る。[反例](../../Tests/OneMachine.lean)の `computeOutsideTyping` は型付け導出がない項にも定義される計算を、`noReadbackOfValue` は検査済みでも消去後に宇宙のレベルを復元できないことを示す。

[Emission.Fragment.correct](../../Yuta/Surface/Emission.lean) は任意の閉包生成規則 `o` に対して `f.build o = Emission.model o f.code` を示す。所有権付き実行は [Closure.ops](../../Yuta/Ownership/JointClosure.lean) を、比較テストは `Native.values` を渡す。どちらも実行時に `model` を計算しない。

[比較用の評価器](../../Tests/Native.lean) は捕捉環境と呼び出せる本体を保持する。物理実行と共有する `Emission.Closure.Fn` と `Emission.Closure.Layer` は本体に残る。比較用の評価器では変数の位置から値を読み、物理実行では番地を渡して層を得る。短絡の条件は `Native.ignores` が本体の先頭だけから判定する。

[文脈の変更](../../Yuta/Kernel/CodeTransport.lean)では `Fragment.rename` が既存の `Ren.then` で変数番号の写像を合成する。ラムダの下では一つ、組の分解では二つの束縛を `Ren.up` で保護する。`Issued.Transports.fragment` は移動後に検査した出力との一致を示す。保存済みの命令をたどる処理は不要になった。

[証明用の model](../../Yuta/Surface/Emission.lean) は命令と実行処理の対応を定める。`Output.correct` は任意の配置でこの対応を保証する。[simulation](../../Tests/NativeSound.lean) と `Native.execute_eq` から、任意の実行深さで参照評価の値を `pack` で閉包に移した結果と直接実行の結果が一致する。`Kernel.direct_holds` は返された関数にも適用できる。`Kernel.direct_view` は任意の実行深さと観測深さで、失敗も含めて観測結果が一致することを示す。これらの比較定理はテスト側にあり、通常の `runView_safe` は [observeOwned_safe](../../Yuta/Ownership/Observation.lean) を使う。

### 共有する計算規則

| 対象 | 共通の定義 | 表現に依存する処理 |
|---|---|---|
| 関数と組 | [Yuta.Term.Eval](../../Yuta/Kernel/Compute.lean) の `beta`、`binary`、`split` が引数を入れる環境、左右の評価順、成分を文脈に入れる順序を決める | 核は型情報を保持し、未決の適用や分解を読み戻す。Machine は消去された位置を `absent` として扱う。 |
| データの消去と再帰 | `select` はタグに対応する枝と再帰欄を選ぶ。`applyArm` は枝を評価してから `fields` に渡す。`field` は欄の値の直後に再帰結果を渡す | 核は族と欄数も確かめる。短絡版は再帰結果を読み取らず捕捉もしない場合にその計算を省く。 |
| 検査済みの実行 | 型付け規則が選んだ操作に実行先の `Ops` を渡す | 値用と物理実行用の閉包を直接生成できる。 |
| 明示的な命令の参照実行 | [Code.layer](../../Yuta/Surface/Machine.lean) が8種類の命令を一度だけ場合分けする | 値をそのまま扱う Machine と[番地を使う実験](../../Yuta/Ownership/JointRuns.lean)は、値の構築や取り出し方を渡す。 |

`Expr` と `Code` はそれぞれの構文を読む。核には型の比較に必要な束縛子の内側の正規化があり、Machine には実行用の環境と深さの制限がある。異なる実装を比較するとき、各ステップを一対一に対応させる必要はない。

[Eval.fields](../../Yuta/Kernel/Compute.lean) は引数と再帰指定を並行して読む。再帰欄で値 x を渡した直後の関数を u とすると、次に計算するのは u に帰納法の仮定を渡した結果である。核と通常の Machine では毎回 x を再帰処理する。`Val.strictFields_eq` が、従来の zip と feed を使った仕様からこのループを導く。コンパイル時に置き換えるため、既存の停止性や型保存の証明は引き続きリスト上で行える。

短絡版でも同じループを使う。`Sim.fields` の前提は、帰納法の仮定を u に渡した**結果**を保存すること。`ignores_sound` でこれが示せる場合にだけ仮定を absent に置き換える。再帰の結果を捕捉するラムダは省略できない。[回帰例](../../Tests/ShortCircuit.lean)で捕捉と短絡を検査する。

### どこまで一致するか

- [Runs.projections](../../Yuta/Kernel/Runs.lean) は `Holds` を満たす任意の実行について、強正規化可能な同じ項の正規形と観測が一致することを示す。両者の必要な深さは別々に選べる。
- [Direct.projections](../../Yuta/Surface/Direct.lean) は全宣言に本体があるモジュールと一つの `Issued` から両評価の収束を導く。推論型が元の注釈の代入像である必要はない。`Built.safeAt` により、正規形の推論型に対する型付け、共有の根拠、予算内の使用量を得る。簡約前後の使用回数の等しさまでは求めない。
- [Closure.projections](../../Yuta/Ownership/JointClosure.lean) は空文脈で検査に成功した同じ導出に、閉包の物理実行、所有権保存、ヒープの表現関係を加える。この定理は証明のために三者を関連付ける。CLI が三回実行することを要求しない。
- [noReadbackOfValue](../../Tests/OneMachine.lean) は、型付けと使用量を満たす項でも、実行時の値だけから常に正規形を復元する関数は存在しないことを示す。`univ 0` と `univ 1` は異なる正規形だが、どちらも `absent` で表現できる。

[実行の証明](../../Yuta/Kernel/Runs.lean)で `Holds.normal` は、値が表す強正規化可能な項の正規形と、その値から読み出せるデータを結ぶ。`Holds.sameView` は、二つの値が表す項に共通の簡約先があり、一方が強正規化可能なら、同じ観測深さで読み出せる木が一致することを示す。

[検査済みの呼び出し](../../Yuta/Surface/Witness.lean)には以下を適用できる。

- `Kernel.sameView` は同じ閉じたモジュールで成功した二つの呼び出しを比較する。文脈を代入した元の項の合流を示せばよい。命令列や実行深さが異なってもよい。
- `Kernel.commonResult` は十分な深さ以降で `executeAt` と文脈を代入した項の `computeAt` がともに成功し、任意の同じ観測深さで同じ木を返せることを示す。
- `Kernel.runView_safe` は文脈が開いていても使える。`runView` が返した木は受理した項の正規形の可視部分であり、その正規形には宣言された型と予算内の使用量がある。
- `World.runWith_safe` は成功した出力を `World.RunResult` に結ぶ。文字列を読む `World.run_safe` と、CLI が構文木を渡す `CheckedWorld.runParsed_safe` はこの定理の特殊化である。

### 入力から表示までの保証範囲

[成功の必要十分条件](../../Yuta/Surface/Completeness.lean) は検査済みの環境から始まる。`World.run_iff` と `CheckedWorld.runParsed_iff` は返す文字列まで指定できる。`World.runWith_succeeds_iff` は文字列を指定せず、次の三条件がそろうとき、かつそのときに限り実行が成功することを示す。

1. `World.Inputs` が成り立つ。検査済み関数の名前と引数の個数が合い、各入力を解析して期待型で検査でき、未解決の入力が残らない。引数を受理するたびにその値を残りの型へ代入する。
2. `Kernel.Displayable` が成り立つ。呼び出しが核の配置条件と型・使用量の判断を満たし、正規形の可視部分を観測上限内で取り出せる。開いた文脈では、さらに実際の正規化上限内でその形に到達する必要がある。閉じた文脈では `Kernel.runView_closed_iff` により `NormalView` だけで十分である。
3. `World.readView` がそのデータを検査後の結果型で復元できる。例えば関数を値として返す項は型検査を通っても表示できない。これは `Kernel.noFunctionView` と [実行例](../../Tests/OneMachine.lean) で確認する。

この条件は `prepareRun`、`compileCall`、所有権付き実行の成功を仮定しない。個別の入力の解析・型検査と表示用の復元には実装の関数を使う。任意のソースファイルの受理や表示文字列の再解析までを保証するものではない。

| 境界 | 確認できること | この証明の対象外 |
|---|---|---|
| [Main.runs](../../Yuta/Surface/Main.lean) → [CheckedWorld.runParsed](../../Yuta/Surface/Approval.lean) | CLI は関数名を決め、入力を解析し、全行の名前を確認してから呼ぶ | ファイル読み込み、名前の選択、標準入出力の正しさ |
| [World.prepareRun](../../Yuta/Surface/Link.lean) → 核 | 指定された名前と引数で実際に検査した後の環境、表示範囲、呼び出し式、結果型が証拠に残る | ソースの独立した意味論との一致。一般の [Translation.Right](../../Tests/SourceProof/Translation.lean) は別の主張 |
| `Kernel.runView` → `NormalView` | 閉じた場合の直接実行と、開いた場合の正規化の両方で受理・簡約・正規形の型と予算・観測を保証 | 型付けだけからの無条件の成功、失敗理由の完全性、生成コードの物理メモリ操作 |
| `World.readView` → [World.print](../../Yuta/Surface/World.lean) | その観測木を同じ結果型で読み、元の宣言の範囲で表示した文字列が戻り値と一致 | 表示用の式への型付け、表示器内部の正しさ、再解析による復元。消去した位置には `_` が入る |

`prepareRun` は実行経路の前半そのものであり、証明のために入力を再検査しない。引数の検査中に環境が変わるため、核と表示には検査後の環境を使う。

関数など、どちらでも木として表示できない結果もある。木の一致からクロージャや番地の等しさ、確保回数、固定上限での成功、診断文の一致は導けない。

比較用の `Machine.entries` と `Machine.answerAt` は削除した。[Kernel.normalize](../../Yuta/Surface/Kernel.lean) は検査済みの `Scope.at_` で別々の未定義名を区別し、`compute` で正規化する。実行時には `Shared.normal_eq` に基づき共有を保つ実装を使う。`Body.atIs` により、宣言時と同じ深さでは本体の閉性を調べずに元の項をそのまま使える。閉性の検査が必要になったときは、その結果を保存する。

### 共有した定義のコスト

前の定義を二度参照する `aᵢ = fst aᵢ₋₁ aᵢ₋₁` を、閉じた自然数から順に登録した。2026-12-30 のローカル測定では、20段の登録は閉性を毎回調べると約600〜660ms、同じ深さで省くと約1.1〜1.2ms だった。

一方、登録後の16段目を `Kernel.answer` だけで正規化した3回の中央値は、削除した専用経路が約0.10ms、現在の実装が約1.6ms だった。この例では `Shared.choose` で共有が見落とされると約90ms かかる。いずれも Lean の `#eval` による個別の計測であり、閉じた呼び出しを実行する CLI 全体の速度は測っていない。

### 検査済みの宣言をリンクする

[型付け導出の移送](../../Yuta/Kernel/CodeTransport.lean)で `Extends.commutes` は、先に名前を移して検査した結果と、検査後にスロットを移した結果を比較する。型は代入後に変換可能で、使用量は消去分も含めて一致する。命令、任意個の引数を渡した後の戻り値の由来、分岐ごとの由来も対応する。分岐の位置は先頭のラムダの内側で数える。[Direct.checked_transport_iff](../../Yuta/Surface/Direct.lean) は、検査済みの項を移した先でも検査が成功する条件を示す。追加された各名前が未使用を許すことである。

[通常のリンク](../../Yuta/Kernel/Tables.lean)では、穴を埋める変数も元の穴の位置を一つ占める。したがって後続の定義はどのスロットも移さずに済む。`linkAll_reuses` は、本体のある宣言とその `EntryCode` が同じ位置に残ることを示す。穴の型と使用条件の比較は残る。任意の文脈から再開する `Linked.resume` では `Saved.rename` が使用量を付け替え、要求時に命令と由来を移す。どちらも検査時に保存した `Prepared` を使う。

[試験](../../Tests/OneContext/CodeTransport.lean)では外側の変数を返す枝と新しい値を作る枝を持つ関数を使う。外側に名前を一つ加えると捕捉位置は 1 から 2 に移り、引数の位置は 0 に残る。通常のリンクでは捕捉位置も 1 のまま使える。

### 整理の順序

[閉じたモジュールの初期化](../../Yuta/Ownership/JointInitial.lean)では、宣言の読み込みから値と番地の対応、権利の分割、`Layout` を構成できた。[局所定義列](../../research/AutoRegion/JointInitialSequence.lean)にも同じ初期化を使える。

1. [分岐別の移動](../../research/AutoRegion/JointBranch.lean)に使う `EntryCode` の由来を物理的な解放権と対応させ、短絡実行が省く計算の割り当てについても保存を示す。
2. [物理実行の射影](../../Yuta/Ownership/JointClosure.lean)を、分岐別の権限移動と短絡評価にも広げる。現状は同じ型付け規則から `Ops` を選んで番地を扱う関数を生成し、[既存の所有権保存との対応](../../Yuta/Ownership/ClosureEntry.lean)を厳密評価について証明している。

### 実装と証明の対応

| 処理 | 残す理由と境界 |
|---|---|
| `Machine.evalWith` と `dispatchWith` | `simulateWith` は実行深さを増やす場合と短絡版への移行を同じ帰納法で扱う。基準は再帰結果を必ず計算し、`ShortCircuit.fields` はその結果を読み取らず捕捉もしないと証明できる場合に省略する。[simulate](../../Yuta/Surface/ShortCircuitSound.lean) は両者が成功したときの値の一致と、十分な深さでの成功を示す。 |
| `Direct.Output.derives` | 各規則が生成する関数と元の項を `Generates` で結ぶ。ラムダでは一つ、組の分解では二つの局所変数を保護する。 |
| `Direct.Output.generated` | 実行先の操作を渡した関数について同じ関係を得る。`Generates.unique` は組の型の変換証明が違っても消去する側と結果が一意に決まることを示す。 |
| `Direct.Output.emits` | `Generates` と `GeneratesFields` を `Emission.instructions` に特殊化したものが `Emits` と `EmitFields`。参照実装との一致 `Output.correct` は一意性の系。 |
| `Machine.evalRuns` | [実行の証明](../../Yuta/Kernel/Runs.lean)。型付け、使用量、環境の対応と `Generates R.ops` を使い、生成物を実行した値と元の項の関係を示す。コードを再生成して比較する段階はない。 |
| `Kernel.execute`、`Kernel.view_of_holds` | [呼び出し](../../Yuta/Surface/Direct.lean)が十分な深さで成功し、どの深さでも成功時の値が同じことを示す。[shortView_safe](../../Yuta/Surface/Witness.lean) はその値の観測木と核の正規形の投影を結ぶ。固定上限での成功は保証しない。 |
| `Machine.loadAt`、`Kernel.observe` | [比較用](../../Yuta/Surface/Observation.lean)。期待型を指定しない場合も、全宣言に本体があることを確認し、同じ検査で型を推論して使用量を検査する。`observe` は機械と核の観測木を比較する。 |
| `Fast` | [ホスト試験](../../Tests/Host/Fast.lean)で数値や配列の表現を比較する。実験用の評価器であり、基準との一般的な一致は未証明。 |
| `Machine.Optimize` | [命令の書き換えとその保存証明](../../Yuta/Surface/Optimize.lean)。融合実験が利用する。通常の実行では書き換えを行わない。 |

`Copied` の複製可能性や `Transparency` の代入に関する定理は単独で検証する。コマンドから呼ばれないことだけでは、証明が不要とは判断できない。所有権付きの物理メモリ操作と LLVM への変換はこの実行経路にはまだ入っていない。

## 呼び出しから取り出せる所有権の情報

[Direct.issue](../../Yuta/Surface/Direct.lean) は期待型のある呼び出しと期待型のない診断で共通である。
[WalkWith.rule](../../Yuta/Kernel/Walk.lean) の再帰を `walkBoth` で実行し、
`Checked.resolve` が生きた使用量を一度求め、文脈の予算を満たすときに `Issued` を返す。
生成処理は遅延したまま保持する。
期待型があれば `termFrom` が推論済みの型と比較する。`Kernel.execute` は呼び出しが持つ証明を使う。

[Direct.issue_iff_term](../../Yuta/Surface/Direct.lean) は、署名と文脈の準備が済んでいれば、
既存の `TermOK` だけで一つの検査結果が得られ、全生成先・全スロット配置での出力が定まることと、その逆を示す。
宣言された型と推論型は `Join` で比較し、使用量と出力は等号で比較する。

- [Admit.output と Admit.generation](../../Yuta/Kernel/SlotCode.lean) は使用量導出への帰納法で、
  生成処理の存在とその出力の一意性を示す。分岐では二つの長さの等式により、枝の列を元の順序で復元できる。
  これは `Prop` の証明であり、実行時には `WalkWith.rule` が既に作った生成処理を使う。
- `Checked.projects` は任意の使用モード・決定可能な使用量条件に一般化した定理。
  `Checked.realizes` は生成先と出力を指定した特殊化。`Generates` は出力の独立した仕様として残る。
- [空文脈の反例](../../Tests/OneContext/Consumption.lean) では、線形引数を捨てるラムダ式は型だけが通り、
  定義域にラムダ式を置いた Π 型は使用量だけが通る。範囲外の変数にも生成規則は適用できる。
  このため `Types` と `Admit` の片方だけでは受理を判定できない。

関数適用の失敗は `applyW` が一度処理する。消去では `elimW` が族を一度検索して `Yuta.Typing.elimAt` に渡し、
使用量の計算では同じ族を使う。分岐数の一致は型付けの証明から得る。

[物理実行の断片](../../Yuta/Ownership/ClosureEntry.lean)では使用量条件を常に真として、
使用量の導出を保持したまま断片単位の予算検査を省く。

[UseSplit](../../Yuta/Kernel/UseSplit.lean) は現在の規則が直接消費する変数を調べる。
[Consumption](../../Yuta/Kernel/Consumption.lean) の `Issued.consume_iff` は、この選択が
生成命令の直接の対象と文脈の linear 指定の両方を満たすことと同値だと示す。実行時の選択に命令列の走査は要らない。

| 規則 | 消費する候補 | 残る使用量 |
|---|---|---|
| 関数適用 | 関数のスロット | 引数のモードで重み付けした使用量 |
| 組の分解 | 組のスロット | 本体から二つの束縛を外した使用量 |
| データの消去 | 対象のスロット | 再帰を含む分岐の合算規則 `spent` の結果 |
| 対象が変数でない場合、reuse、上記以外 | なし | 元の使用量全部 |

`Issued.bill` は任意の検査結果 `Walk` について、消費分と残りの和が元の使用量と一致することを示す。
`residual_iff` は選んだ位置で両方の使用量成分が正確に 1 になることを使い、残りの一意性を示す。
[試験](../../Tests/OneContext/Consumption.lean) では同じ使用量 1 でも、値をそのまま返す場合、分解する場合、
reuse の値を分解する場合で結果が変わることを確認する。

この残りは現在の規則の支払いを分けたもので、返り値から到達できる箱の集合とは異なる。
入れ子の全消費位置の列挙や物理番地の解放は行わない。旧参照カーネルの [UseSplit.fromPaid](../../research/ExecutionCommon/UseSplit.md)
は木全体に対する結果依存も扱う。[afterIssue](../../research/AutoRegion/Authority.lean) は対象の隔離と配置などを仮定して、
残る根から同じ番地を読めないことを示す。

## 証明したこと

| 内容 | Lean の名前 |
|---|---|
| 強正規化する項では、上限を十分大きくすれば `compute` が必ず結果を返す | `Yuta.Metatheory.Compute.ends` |
| 検査に通った項は、開いた項でも、そうなる | `Yuta.Metatheory.checkedComputes` |
| 燃料なしの正規形 `nf` は、`Yuta.Term.computeAt` が結果を返せばそれと一致する | `Yuta.Decision.Total.agrees` |
| 穴の残っていない部品で検査に通った項では、上限を十分大きくすれば `Surface.Machine` が必ず値を返し、その表示は核の計算の結果の表示と一致する。接続した部品でも同じ | `Surface.Machine.runs`、`Surface.Kernel.runs` |
| 上限の取り方によらず、`Surface.Machine` と `compute` がどちらも結果を示せば、同じ結果である | `Surface.Machine.agrees` |

どれも `sorry` はない。公理は `propext`、`Classical.choice`、`Quot.sound` だけ。

`ends` は、`compute` の再帰の呼び出しが、呼び出し元の項の簡約先か部分項だけを扱うことから出る。その順序は、強正規化する項では整礎である(`Yuta.Metatheory.SN.below`)。

`Surface.Machine.evalRuns` は、機械の値 `v` と、本体を入れた項 `t` の間の論理関係 `HoldsFor R D on v t` を使う。`R` は生成操作と計算等式を指定する。`Holds` は参照命令への特殊化。閉包への特殊化と物理実行の証明は [IssuedRun.physical](../../research/AutoRegion/CertifiedExecution.md) にまとめた。`on = false` は、実行時に無くてよい部分を表す。強正規化する項の簡約先と部分項についての整礎帰納法で、次を同時に示す。機械が値を返すこと、その値が項の簡約先と関係すること、実行時の使用量が0でない変数にだけ値があれば足りること。

## まだ言えないこと

- **固定の上限 `Yuta.Term.limit = 2^40` で足りること。** `ends` が保証するのは、項ごとに十分な上限があることだけである。尽きれば拒否になり、誤った受理にはならない。`Surface.Machine` の上限についても同じである。

## Surface.Machine の規則

以前の機械は、検査に通った項でも止まることがあった。反例は5種類見つかった([試験](../../Tests/OneMachine.lean))。

| 項 | 以前の結果 |
|---|---|
| 組の、実行時に残る部分が型である | 値がないと言って止まる |
| 型を引数に渡し、関数の中で読む | 同じ |
| 組の型の注釈が、計算すると Σ になる項である | 組の型が見つからない |
| `elim` の枝が、計算すると関数になる項である | 枝の形が違う |
| `ghost` の値を計算して、`ghost` の引数に渡す | 値がないと言って止まる |

最後のものは普通の `.yuta` で書ける。`fn outer(ghost p: Nat, n: Nat): Nat { keep(pred(p), n) }`(`keep` の1つ目の引数は `ghost`)は検査に通るが、`yuta run` が失敗した。

規則を次の2つにした。

- 実行時に無い値と型は、どちらも `absent` である。`absent` を分解したり呼んだりした結果も `absent` になる。計算の失敗は上限に届いたときだけで、表示のときに初めて「実行時に無い」と「関数である」を拒否する。
- `elim` の枝は、欄を受け取る関数としてそのままコードにし、欄と再帰の結果を1つずつ渡す(`feed`)。核の計算規則(`Yuta.Term.computeAt`)と同じ形である。枝の λ をはがす処理、枝の枠を作る処理、欄ごとの使い方の計算、欄の数が合わない場合の失敗はなくなった。

## UK4 について

`UK4` は `Surface.Machine` の一階の部分に当たる。`Yuta.ProgramEvaluation.Agreement.complete` に当たる定理は `Surface.Machine.runs` になったので、まだ消せない理由は次の1つである。

増分コンパイルの再利用(`Yuta.ProgramEvaluation.Increment`、`Yuta.ProgramEvaluation.Dependencies`)は、`Yuta.ProgramEvaluation.gen` が読む宣言についての定理で、`Surface.Machine` に対応するものがない。`Yuta.Decision.Dependence` と `Yuta.Decision.Refinement` が使っている。

以前の処理系 `yuta-old` は 2026-12-25 に外した(UK-H22)。`UK4` の定理は、どの構文から作った環境にも使えるように、検査済みの環境([Yuta.ProjectChecking.Project](../../research/ProjectSignature.lean))だけを前提にする形へ言い換えた。`yuta` のコマンドは `UK4` を使わない。

## 正規形の証明書

2026-12-26。旧 `Yuta.Term.norm` とその燃料の単調性を扱ったモジュールを削除した。
[Normalization.lean](../../Yuta/Kernel/NormalForm.lean) の `Yuta.Metatheory.NormalForm t` は次の三つだけを持つ。

| フィールド | 意味 |
|---|---|
| `term` | 結果の項 u |
| `reached` | `Star t u`。有限回の簡約で t から u に到達する |
| `stable` | `normal u = true`。どの位置にも簡約が残らず、大域名も残らない |

`NormalForm.unique` は二つの証明書の結果が一致することを合流性から示す。
`Replay` は展開後の項に対するこの証明書に、入力と結果の検査証拠を加える。
[NormalizationContract.lean](../../research/NormalizationContract.lean) の `normalCertificate` は検査済みの要求から
内部燃料と再試行なしで同じ型の証明書を作る。`certificateAgrees` はどの成功した
`Result` とも結果が一致することを示す。大域名を残す一般の `nf` には
`Star` と既約性からなる `Yuta.Decision.Total.Normalizes` を使う。

### 計算方法と停止条件

[Compute.lean](../../Yuta/Kernel/Compute.lean) の `evalLayer`、`dispatchLayer`、`readLayer` が
評価、除去、読み戻しの規則を一度だけ定義する。未検査の項を扱う `computeAt` は深さを制限し、
[Direct.lean](../../Yuta/Kernel/DirectEvaluation.lean) は停止性から得た整礎再帰で同じ規則を実行する。
Surface の従来の型検査と予算指定の `replay` は前者を使う。
評価順序が変わったため、旧実装と同じ数値で成功する保証はない。

[ProgramTermination.lean](../../research/ProgramTermination.lean) の `Total` は正規形へ到達する経路の存在を表す。
未検査の項では捨てられる引数の計算が発散しうる。検査済みの項には
`checkedStrong` と `Compute.ends` を適用して、十分な深さでの計算成功を別に証明する。

[MachineObservation.lean](../../research/MachineObservation.lean) の `earlyEq` は強正規化する項で、
十分な深さから先の全ての早期観測が、任意の投影予算で正規形の投影と等しいことを示す。
早期観測と全正規化の必要な深さは別々に扱う。[研究用の Yuta.Metatheory.Machine](../../research/AbstractMachine.lean) の `lower` は早期観測と対応し、
`compile` は全正規化後のデータを命令に変換する。現在の CLI ではどちらも使わない。
[UK35 の実行](../../research/ProjectExecution.lean) では、データ経路が証明書の結果を直接使うため
再正規化は不要になった。動的経路の正しさも証明書の到達性と正規性から導く。

### 回帰検査

[NormalizerBoundary.lean](../../Tests/NormalizerBoundary.lean) は Surface の依存関係と未検査の自己適用を、
[AdmissionLayerTests.lean](../../research/AdmissionLayerTests.lean) は証明書から判定器への依存を検査する。
[m1_audit_paths.py](../../research/tests/m1_audit_paths.py) はビルドした現存モジュールの生成 C に
旧関数の直接参照がないことと、M1 の入口が Direct を使うことを要求する。間接呼び出しの網羅的な証明ではない。

この検査では現在、研究用の `normalizeIn` が失敗する。[Decide.lean](../../Yuta/Kernel/Decide.lean) の
`@[csimp] same_eq` により、比較は `Yuta.Term.Shared.same` に置き換わる。`Shared.nf` は大きい項で
`normal limit` を試し、失敗すれば `Yuta.Decision.Total.nf` に戻る。比較結果の一致と、生成 C が
深さ制限付きの評価器を経由しないことは別の性質である。

```sh
lake build yuta Tests Research Yuta
lake build Research
python3 Tests/one.py
python3 Tests/ecosystem.py
```
