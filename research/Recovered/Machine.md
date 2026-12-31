# 機械・正規化・中断の実験から残すもの

照合基準は `beee8a86`。各見出しの名前には `exp/` が付く。旧版の試験件数、誤答と消費量は当時の観測であり、現在の実行結果には数えていない。以下の「保持」は未移植の証明があるため原資料を残す判断。作業用の枝を残す基準は[一覧](README.md)を参照。「整理」は研究の原版と再現環境を Git bundle に残せば、作業用の枝を外せる判断。

## 実行をまたぐ観測

- **resume**（12455947、整理）。[MachineResume.lean](MachineResume.lean) に旧 `research/Resume/Claims.lean` の結果を回収した。現行 `RequirementRefinement` の Run と Safe、`PolicyRefinement` の Sim.compose と Sim.included が使える。保存前の版を p、復元後を q、仕様を r とすると、必要な模倣は q → r → p。旧 write と新 read の往復を仮定した star で、新版の各履歴を旧版でも説明できる。逆向きだけなら旧版と仕様が 0 だけ、新版が 0 と 1 を許す自己ループが反例。各版内だけの往復では、旧版が恒等、新版が読み書きとも真偽反転なら保存した 0 を 1 として読む。chain の状態から仕様値への一意性を外すと、空区間だけで false を true に取り違えられる（ambiguous）。survives は保存の付け替えを一歩とした有限列に対する証明。実ファイルの原子性は仮定外。旧 silent と foldRun を経由する補助系列をイベント列の直接帰納法に置き換えた。旧184行から169行。ホストと旧書式の例は原版に保存する。

## 正規化と検査

- **no-limit**（816e5d11、保持）。旧 `NoLimit/Parameters.lean` の answersOfCovered は Whole、受理、Covered を要求する。旧 Machine.answer と現行 Kernel.answer は異なる。[MachineNormal.lean](MachineNormal.lean) では受理だけから acceptedTerm、rawSN、Compute.ends、Built.safe により、十分大きな全ての計算上限で同じ正規形が得られ、型と予算を保つ。上限を固定した answer が成功すればその結果と一致する。現在の上限で必ず成功するとは言えない。旧パラメータ解釈の独立した証明、構文上の二つの条件を同時に外す outsideGuards は未移植。
- **limits-check**（c841d3da、整理）。Limits2 の Count、Inspect、Probe、Reach、Size は旧 API を使う調査器。旧変更を採用しない理由は受理と検査順の反例。例えば唯一の構築子が K(k) : W(k,k,k) のとき、W(S(x), S(p(Z)), S(p(S(Z)))) の照合から K(x) : W(p(Z),p(Z),p(Z)) を作る。後ろ二添字の順を入れ替えた側だけが旧試作で通る。必要な等式を集める前に x の代表を決めると情報を失う。旧版で受理した once の子と refl の拒否、モジュール追加での比較漏れも別の回帰なので、入力と診断は原版の `research/Limits2` に残す。
- **limits-4-check-wip**（2435c5de、整理）。現行 [Limits4](../Limits4/RESULT3.md) に記録・探索器が残る。26行中17行に別の記述法があり、手書き分岐25箇所を省けた。省略には枝ごとの仮定再検査が要る。到達可能な End まで Impossible として消すことはできない。旧 GroundProbe、Indexed3 の版差と表層構文の試作は研究用原版に残す。

## 翻訳、観測、資源

[MachineBounds.lean](MachineBounds.lean) で現行の語演算、分岐、検査、ヒープに関する境界を再検証した。これらは各変換全体の正当性を意味しない。

- **array-proof**（21627d44、保持）。Seek.has([0],256) は先頭バイトと下位バイトの比較で 1、語全体の比較で 0。旧版の有限表からの無条件な置換を否定する。現行 Rows.until? は停止引数の byte 型を確認する。scanDomain は 256×256 の表との一致だけから全入力列で置換を保証できる条件が停止値 < 256 と同値だと示す。旧 Inventory8 の対になった先頭と終端、Openings からの局所所有保存、Like8 のレイアウト付きの比較は独立に保持。
- **compiler-induction-wip**（c759c678、保持）。Unified.fundamental は翻訳の深さと requires から各操作の Emission を同時に与える。型付けから requires を生成する Supply は未完。現行の項の正規化から発行区間の性質までは導けない。
- **compiler-tidy**（6a736b15、保持）。選択経路の TraceOK を共有・末尾化・削除に沿って保存し、Raw.tidy に接続する。未使用の桁あふれと自己呼出しを削ると厳密評価の停止性が変わりうる。前項の発行定理の仮定とは別に必要。[MachineCompiler.lean](MachineCompiler.lean) は現行の pruneCases で、必要な変数の包含から旧 pruneArm の環境一致を回収し、keepWidth と合わせて、範囲外のタグも含む実行時の分岐選択と結果幅の保存を示す。対象は分岐を残す場合。選択枝そのものの意味保存や旧 helper 表から現行への移植は未確認。
- **deep-calls**（ef8b6351、保持）。旧間接呼出しが 64 ビットで分岐すると予算 0 で 8、変換前と予算 1 で 7。現行 Deep.indirect は下位32ビットを使い拒否枝を末尾に置く。dispatch でその選択条件を証明した。別の反例は番地 1024 と継続1語を先に置いた 1032 を閾値 1032 で区別するもの。addressObservable は比較結果を検証する。旧枠の保存・復帰、予約番号が衝突する CleanAll の反例は元の体系に残る。
- **memory-size**（18150938、保持）。生の数値だけでは整数と番地、空セルと次セルの先頭を区別できない。旧 uniqueTags は生成履歴と非空セルを使う。Tool.bounded は Small、容量・初期領域条件、呼出しの Bridge を要し、現行の一回の読み出し範囲から毎周の上界は得られない。
- **type-reuse**（047f4f3a、保持）。Typed から entryTags と typedCell を得る旧証明。間接呼出し元が後で同じセルを読む場合、同名レイアウトを取り違える場合など3例で旧一覧版 [1,0]、修正版 [1,1]。現行の callTypes による依存追跡と、入口から全区間にわたる型保持は別の主張。後者は未確認。
- **typed-code-counter**（b4b36b7c、保持）。旧 IR.Epochs の再利用後の読み出し拒否を現行の Frame.free、Good.listed、load_inv から noRevival として導いた。任意個の遷移に Frame.trans を使える。特別なチケットによる read は対象外。独立した二つの記憶域の読み値一致は旧版に残る。旧 Contracts.countOne は現行 Rows.count の型と発行列が変わった。動的ガードの仮定は scanDomain の十分方向で使用可能。旧試験3,400本で誤答と新規拒否は0、確保増は170件、計27,960バイト。二度の呼出しで同じ木を再構築すると、葉16バイト、分岐24バイトを出現ごとに再度払った。値の一致からコストの非増加は従わない。
- **typed-code-main**（80408c97、整理）。Kinds、列の両端の対応と排他的な移動は現行 IRCheck の has、accepts、transfer に対応。旧 two_more、three_more は Tests/SourceGaps に同名の検査があり、branch_lt は j < n の下で min j (n−1) = j。旧実行ファイルの梱包方法には版差がある。
- **wasm-command**（df2ef06f、整理）。コマンド試作。旧通常8本628回・穴を埋めた8本944回で差異0。旧言語試験855呼出しを完走した。対象は当時の macOS と Node 24.14.0。実行形式の生成から意味保存を導く証明は含まれない。現行 CLI への旧オプション追加は行わない。
