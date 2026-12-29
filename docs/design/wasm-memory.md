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

## 検査だけでは得られない条件

[Multi.safe_body](../../Yuta/Surface/WasmMemory/MultiSound.lean) は次の条件で違反を排除する。[Multi.Program](../../Yuta/Surface/WasmMemory/MultiRules.lean) から `Typing` を証明するので、命令ごとの木の保存を仮定する必要はない。

1. `localPlan` の受理、計画と宣言の一致、`Populated`、幅の登録。入口は Good で権限は空。局所値は語幅内、空の構築子の番号は start 未満。引数の所有の木と共有グラフは実メモリに対応する。入口前の箱に限り所有の重複を許す。
2. 静的規則が要求する根の一意性、代入先の新しさ、欄・分岐・呼出宣言の一致。[複数行の台帳](../../Yuta/Surface/WasmMemory/Many.lean)は未読の子を根と分離し、共有局所・世代・権限を追う。[試験](../../Tests/WasmMemoryMulti.lean)には返却をまたぐ読み出し、共有値の合流と演算、複数欄の unpack がある。
3. [Calls](../../Yuta/Surface/WasmMemory/Contracts.lean) は呼出しの進行または trap、成功時の Good と外の保存、結果の型と台帳を要求する。返る所有は渡した箱、呼出し前の top 以降の箱、または世代が進んだ箱に限る。間接呼出しはヒープを変えず、捕捉欄を順に現世代で返す。[偽の戻り値](../../Tests/WasmMemoryCallBoundary.lean)は弱い CallEffects を満たすが Calls を満たさない。

## 未証明と対象外

[静的検査](../../Tests/WasmMemoryCoverage.lean)は対応する構文で規則の証明を作る。全 IR を網羅しない。Multi.Program の switch は所有する箱の tag で分けるものに限り、数や共有の tag で分ける switch、give 以外の終わり方（末尾の call と again）は規則に入っていない。再帰関数の多くはこのため対象外になる。生成した 20 本で所有の候補は 5 本、規則を満たすと示せたのは 3 本。Multi で所有印のない欄・直接呼出し結果は語として扱い、そこから共有ポインタの型を復元しない。共有欄を開く例は[単一欄の規則](../../Yuta/Surface/WasmMemory/Derived.lean)で扱う。Multi の間接呼出しは構築したクロージャの宛先が分かる場合に限る。IRCheck から一般の規則を導く証明、specialize 後の関数表から Calls を導く証明、普通版と所有版の相互呼出し、末尾呼出し・again の反復、Deep の保存枠と resume の合成は未証明。[unpack_run](../../Yuta/Surface/WasmMemory/Captures.lean) は検査済み単体の実行を扱う。

WebAssembly 固有の依存は 32 ビット番地と 2^32 の上限、64 ビット語、ページと top の伸長・grow 失敗時の trap、表と空き一覧の配置、入口を保存する global、ホストの reset。これらは機械と Good の両方に入っており、共通部分の定理への分離は未実施。列操作、生成バイト列との対応も対象外。固定断片の対応には park の load/store と global 操作、spend の分岐、allocCode の size/grow と trap を扱う命令意味論が必要になる。
