# Wasm の確保と空き一覧

対象は [Wasm.lean](../../Yuta/Surface/Wasm.lean) の固定断片を写した[機械](../../Yuta/Surface/WasmMemory/Machine.lean)。段階 1 は既に物理配置が正しい状態からの局所的な保存を示す。段階 2 では Pool のログと実行を対応させ、型と所有の前提の下で違反を排除する。検査合格だけから違反の不在は導けない。

## 何が保たれるか

番地はバイト単位で、整列した先頭番地ごとに 64 ビットの語を置く。実効番地は基底を 32 ビットに切り詰めた後でオフセットを加える。ページ数に 65536 を掛けたものが容量。表は start から始まり、末尾を 8 に切り上げた base までを予約する。未使用の語は観測しない。拡張時のゼロ初期化や任意の非整列アクセスは扱わない。

[Good](../../Yuta/Surface/WasmMemory/Invariant.lean) は各箱の幅、空き一覧、外の所有、世代を証明用に記録する。Links は head から実際の先頭語を読み、有限回で 0 に至る。各一覧は重複なし。番地の幅が一意で、異なる先頭の区間は交わらない。使い終えたまま一覧に戻らない箱も Live に含める。

- [Allocation](../../Yuta/Surface/WasmMemory/Allocation.lean) の alloc_fresh と spend_fresh は、成功した箱が以前の全 Live と残る全空き区間から離れ、結果も Good になることを示す。
- [Progress](../../Yuta/Surface/WasmMemory/Progress.lean) の make_safe は正の幅が 2^32 語未満なら違反がなく、成功時はその箱だけを書き、trap 時は top だけが進み得ることを示す。trap による無書き込みは当該確保に限る。先行命令は巻き戻さない。[Reset](../../Yuta/Surface/WasmMemory/Reset.lean) は初期領域が収まる場合の復帰を扱う。
- [Access](../../Yuta/Surface/WasmMemory/Access.lean) の stores_at、made_preserves、made_table は各語の値、既存の箱と表の保存を示す。外の箱には outside_live を使う。park_local と park_payload は先頭以外の保存を示す。

## 本体の安全性

[body_safe](../../Yuta/Surface/WasmMemory/Body.lean) は、受理された本体が正常終了すると `Good`、`Frame`、`CheckedRun` が成り立つことを示す。表と外の箱の語は変わらない。返却には、その道が持つ現世代の根を使い、その所有を消費する。再利用時には世代が進む。

通常の load は返却済みの箱で `freedRead` になる。[本体の読み出し](../../Yuta/Surface/WasmMemory/Permission.lean)は、tag と arm が許可した同じ番地・世代の第 2 語以降の欄に限り、返却直前の値を読める。確保と呼出しで権限は消える。入口前の箱は返却せず通常どおり読む。

共有の道でも別の道の計画で箱を返却した不具合は修正済み。[Pool](../../Yuta/Surface/Pool.lean) は共有読み出しを `lookAt` に記録し、回収サイトと同じ tag があれば拒否する。[回帰試験](../../Tests/WasmMemorySites.lean)では JoinShared の生成 IR と CrossSite がともに拒否される。

- [uniform_sites](../../Yuta/Surface/WasmMemory/Uniform.lean) は `localPlan` の受理と `Populated` から `UniformSites` を導く。正常終了時は [Replay](../../Yuta/Surface/WasmMemory/Replay.lean) の終端ログで足りる。途中の道では空の switch があるとログが残らない例があり、[枝の検査](../../Yuta/Surface/WasmMemory/Branches.lean)を使える。
- [recorded_typing](../../Yuta/Surface/WasmMemory/Recorded.lean) は到達した命令の記録を終端ログに延ばす。所有する tag は宣言行の幅、共有の tag は空の幅、callPtr は先頭の宛先と根をキーに捕捉数に 1 を足した幅になる。静的規則に計画を渡す必要はない。
- [no_violation](../../Yuta/Surface/WasmMemory/NoFault.lean) は型と台帳の対応が保たれるとき、任意の fault について `¬ Fails c f s (.violation fault)` を示す。確保や呼出しの trap は許す。終了性は主張しない。

## 本体から次の入口へ

[Multi.safe_activation](../../Yuta/Surface/WasmMemory/Exits.lean) は 1 回の実行で違反を排除し、正常終了なら Good、Frame、幅一覧の保存、台帳と出口の型・所有を示す。give は結果、again は自分の引数、末尾 call は同じ結果行を持つ宛先の引数を渡す。所有印のある欄を木としてたどり、入口前の箱に限り重複を許す。印のない値には語幅だけを保証する。

必要な前提は localPlan の受理、計画・宣言・自分の番号の一致、Populated、幅の登録、Good、空の権限、局所の語幅、即値の上限、引数の木と共有グラフの台帳、[静的規則](../../Yuta/Surface/WasmMemory/MultiRules.lean)、[Calls](../../Yuta/Surface/WasmMemory/Contracts.lean)。静的規則は根の一意性、代入先、欄、分岐、呼出し先を照合する。数・定数・共有の tag でも分岐できる。共有の tag だけでは欄は開かず、対応する登録のない load は late になる。所有する箱に格納した共有値は、元の局所との一致を使って再び読める。callPtr は合流後も台帳の先頭語と捕捉数を照合する。

[生成例](../../Tests/WasmMemoryExamples.lean)では specialize 後の所有版 45 本すべてで規則の証明を構成した。うち 1 本は生成時に別の直接再利用を優先する。IRCheck からの一般的な導出は未証明。

[Workers.safe_closed](../../Yuta/Surface/WasmMemory/Workers.lean) は共有局所の型を要さず、呼出しが末尾だけの所有版の表で、相互再帰・again の任意の有限列に適用できる。途中の呼出しがある場合の safe_chain は Calls を仮定する。普通版からの入口 FromBorrow には共有引数の配置・世代も必要になる。

## 未証明と対象外

Calls は trap または成功、外の保存、戻る木の型・由来、unpack の捕捉値を要求する。現仕様では関数表から一般に導けない。[反例](../../Tests/WasmMemoryResult.lean)では同じ引数・結果でも空き一覧によって子の番地が異なり、結果の台帳を一意に決められない。実行ごとの台帳、呼出しをまたぐ所有の保存、共有値の受け渡し、普通版、Deep の保存枠と resume の合成は未証明。[unpack_run](../../Yuta/Surface/WasmMemory/Captures.lean) は単体を扱う。

WebAssembly 固有の依存は 32 ビット番地と 2^32 の上限、64 ビット語、ページと top の伸長・grow 失敗時の trap、表と空き一覧の配置、入口を保存する global、ホストの reset。これらは機械と Good の両方に入っており、共通部分の定理への分離は未実施。列操作、生成バイト列との対応も対象外。固定断片の対応には park の load/store と global 操作、spend の分岐、allocCode の size/grow と trap を扱う命令意味論が必要になる。
