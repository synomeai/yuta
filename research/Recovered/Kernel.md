# 除去・翻訳・観測の境界

[Kernel.lean](Kernel.lean) の検証は `lake build research.Recovered.Kernel`。比較元は main の beee8a86。以下の数値は明記した旧実験の記録で、現行版で再測定した数値とは区別する。枝名の先頭の `exp/` は省いた。

## 現行版で再現した結果

- **remaining-1**（87799986）。呼び出しごとに「どれか一成分が小さくなる」を課しても (1,0) と (0,1) の往復を許す。`noIndependentDescent` で整礎性を否定し、同じ再帰が構文解析を通り検査で拒否されることも確認した。旧探索1万件ではこの条件で受理674・循環230、順序を共通にすると受理444・探索内の循環0。正の側は現行の Tests/SourceProof/Structural.lean と Halts.lean の辞書式順序、Tests/one_limits.py の merge と辞書式帰納法にある。旧実装の復活は不要。
- **one-match**（ad2cbd59）。深い再帰で捨てる呼び出しを独立した場所に移すと、閉入力の値が一致しても開いた式の refl が失敗する。旧 Matching/RESULT5.md では基準の69法則中52件を失った。番号で子をたどる方式の69件成功は非依存・添字なし・再利用可能な子が各行で高々一つなどの条件付き。`Source.course` は未使用の再帰結果に S を一つ足しただけの対で、現行の法則受理を検査する。旧5世代の有限試験を同値性証明とは扱わない。
- **slow-check**（30aa8592）。F の型を Π (_ : #1), U とする不正な大域宣言で、変数を新しい同型の変数に差し替えると #1 と #2 の不一致が起きる。`OpenSignature.copyFails` は差し替え前の型付け、差し替え後の任意の型の不在、大域宣言の Tidy 違反を示す。現行の TypingSubstitution の substitution は Tidy と Maps を要求する。旧比較の1,490,841組に不一致はなかったが、この前提は消せない。添字付きの動機全体の型付けと、証拠の使用回数は別の検査であり、旧高速経路は移植していない。

以上3本は旧実験の履歴を復元できる状態ならブランチを整理できる。以下7本では未移植の主張または実装上の差があり、元の研究を保つ。

## 部分回収と未解決点

- **erased-argument**（2cb492a6）。旧 erasedArgument は関数単体の型付け・消去モード・両適用の受理・閉じた表・両表示の成功を要求する。`sameView` は現行 SameRuntime とコード生成を仮定し、同じフレームで実行と表示の深さが各々異なっても一致することを agreeUpto から導く。通常の呼び出しと Stable.beta で扱える直接適用を example で検証。直接適用の Stable を旧仮定だけからは導いていない。`Layout` は両適用の受理だけでは不十分な例。対の左だけ、右だけを残す型を渡すと表示は B のタグ0と1に分かれる。
- **elim-wip**（e1dd4e91）。記録付き同時除去で型保存・強正規化を扱う。旧 ElimSearch/STOPPED.md の報告では核127本中118本が通り、機械と検査器を含む一貫した版には至らなかった。旧 ShortArm の生の項を現行の構文で試すと、1欄の枝に実欄0個を渡す場合は長さ検査で ι が停止する。`ShortArm.boundary` は定数結果と合流しないことも証明する。旧版と簡約規則が異なる。
- **simultaneous**（fa8154d3）。OneSeparated の register は入れ子の依存を追加検査する。成功と整形式文脈と項の検査成功から強正規化、空の行を持つ族の閉項の不在を導く。旧546入力の受理は493件から490件へ減少。OneCounter の noConstruction は正値性の検査だけで構成できるという案を、閉じた対角化のループで退ける。現行 FamilyNormalization の strong と noConstructor は Declared と現在の構文に対するもので、記録付き同時除去への移送は未証明。
- **right-1**（34457ee8）。空のモジュールに未登録の X を表すインスタンスだけを置いた手製の Built は Meets を満たさない。旧 Tidy の checked_iff は push 列全体の成功の下で、入力検査と全接頭辞の Tidy を同値とする。現行 Surface/Entry の entryPush は新鮮な名前と Says の下で項の変化を制限する。旧同値定理の代用にはならない。
- **right-2**（547049fa）。旧 Never.refute は穴のない宣言と Compared だけで関数本体まで保存されるという WithFunctions を否定する。空型 E を返すはずの force に N を返す局所関数を渡し、読み飛ばされた比較から矛盾が生じる。`Source.force` は現行構文で解析成功後に拒否される。旧 WithResults の Routed 仮定を除去した証明はない。現行 LambdaVisit と Tests/SourceProof/Approval は別の検査経路。
- **end-to-end**（6865ae39）。旧 run_preserves は Certified・Checked・Invocation を仮定し、成功と機械・正規形からの観測および印字を結ぶ。現行 Closed.preserves は書き直した原文の名前に対する意味保存、World.run_iff は入力・表示可能性・復号・印字を扱う。両者だけで同じ呼び出し引数の対応は出ない。入力全体の意味保存と一定の実行上限内での成功を主張しない。
- **index-arguments**（c2f936fd）。旧 Index/RESULT.md の rowTest で消去引数を部分適用の捕捉時に強制すると、長さ1の入力 [1] と追加値7で [1,7] が [254,7] になった。原因は末尾領域の更新。旧修正では引数モードを保存し未評価のまま省く。純粋な命令解釈だけでは実メモリ更新を検出できない。現行 Wasm に対する再現と、旧 Reuse 系列の全域的な同値性は未確認。

## 型付き代入の検査を一つに絞る

[KernelTelescope.lean](KernelTelescope.lean) は `lake build research.Recovered.KernelTelescope` で検証できる。

**simultaneous と elim-wip の OneCounter.missingImage** を現行の `Maps` と `Shown` に移した。型変数 X に複製可能の印を付け、X の値を再利用できる引数に取る Π 型を作る。X に一度しか呼べない関数型を入れると、代入は型付きで各像は Shown でも、結果の Π 型は再利用の根拠を失う。

この反例の Π 型は一般の判定にも使える。**oneTest** は Ready な表と整形式文脈で宇宙の要素 x を与えたとき、この一つの Π 型への代入が Shown を保つことと、印を付けた型変数の下のすべての型付きの項への代入が Shown を保つことの同値を示す。順方向は Π 型から x 自身の Shown と複製の根拠を取り出して Shown.plug を適用する。逆方向は probe に特殊化する。これは単一の印付き型変数に対する証拠の保存であり、使用量の予算を判定する定理ではない。

**elim-wip の noOpenDrop** も現行の Conv.Free に移した。現行の ι は経路と構築子の欄数を照合するので、今回は両方を0欄にそろえ、枝本体だけが1引数を取る生の項を使う。任意代入で閉じた等式で枝の引数を捨てると、空の構築子を代入して恒等関数と定数関数を同一視できる。適用の合同性から二つの宇宙まで等しくなり Conv.ofUniv に反する。型の付いた除去の矛盾は導いていない。

追加は Lean 2ファイル272行。旧10本の大規模な依存先は取り込んでいない。旧版のビルドや公理集合の全比較は実施していない。新しい8定理は #print axioms で確認し、propext・Classical.choice・Quot.sound の範囲に収まる。
