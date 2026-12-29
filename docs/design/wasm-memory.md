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

## 所有版の呼出し

[Workers.direct](../../Yuta/Surface/WasmMemory/Composition.lean) は、閉じた所有版の表で、途中の call、末尾 call、again、相互再帰を含む[有限の実行](../../Yuta/Surface/WasmMemory/Derivation.lean)が違反を返さないことを示す。呼出し先の失敗は呼出し元へ伝わる。trap と燃料切れを許し、終了性は要求しない。機械が扱わない命令に当たる unsupported や、当てはまる規則がなくて止まる状態がないことは、別に示す必要があり**未証明**。

成功時の [Reply](../../Yuta/Surface/WasmMemory/Flow.lean) は Good、Frame、登録幅、返す木の型・所有を保証する。返る箱は渡した箱、新しい領域の箱、世代の進んだ箱に限る。渡さなかった台帳の箱と入口前の箱は、世代と全語を保つ。台帳は成功ごとに取る。[同じ戻り番地でも子の番地が異なる例](../../Tests/WasmMemoryResult.lean)も扱える。

- 表の各本体に localPlan の受理、計画との一致、Populated、入口の根の対応、[静的規則](../../Yuta/Surface/WasmMemory/MultiRules.lean)が必要。入口には Good、登録幅、即値の上限、実メモリに対応する台帳と型付き引数を要求する。所有の木の重複は入口前の箱に限る。
- 所有印のない値は語として渡せる。共有箱の tag を読む場合、direct_shared は各回の入口で指定した引数が初期の共有グラフと世代に合うことを SharedArgs として要求する。[世代を誤る例](../../Tests/WasmMemorySharedCall.lean)では違反が伝わる。共有の tag だけでは欄は開かない。
- [間接呼出し](../../Yuta/Surface/WasmMemory/Indirect.lean)は捕捉を順に返す unpack に限る。先頭語の番号が 32 ビットに収まり、選ばれる表の本体が checkUnpack と局所検査を通る場合、ヒープを変えず現世代の捕捉値を返す。

[生成例](../../Tests/WasmMemoryExamples.lean)で、所有版 45 本のうち 43 本は共有引数の型を仮定せず表が閉じた。Once の 2 本も SharedArgs を使う規則で静的検査を通る。これは specialize 後の集計で、1 本は生成時に別の直接再利用が優先される。

## 未証明と対象外

普通版からの呼出しは FromBorrow を境界条件とする。普通版自身の安全性、呼出し先を選ぶ検査からこの条件を導くこと、IRCheck から静的規則や SharedArgs を導くことは未証明。Deep の保存枠と resume、直接再利用、バイト列の操作、生成バイナリとの対応も対象外。

WebAssembly 固有の前提は 32 ビット番地、64 ビット語、ページと top の伸長、grow 失敗時の trap、表と空き一覧の配置、入口を保存する global、ホストの reset。固定断片と生成コードの対応には load/store、global、分岐、size/grow と trap の命令意味論が必要になる。
