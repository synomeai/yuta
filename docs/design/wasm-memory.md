# Wasm の確保と空き一覧

[機械](../../Yuta/Surface/WasmMemory/Machine.lean)は [Wasm.lean](../../Yuta/Surface/Wasm.lean) の固定断片を写す。番地はバイト単位で、8 バイト境界に 64 ビット語を置く。基底を 32 ビットに切り詰めてからオフセットを足す。表は start から base まで、箱は base から top までに収まる。

## 何が保たれるか

[Good](../../Yuta/Surface/WasmMemory/Invariant.lean) は各箱の幅、世代、外の所有、空き一覧を記録する。箱は互いに重ならず、各一覧は先頭語のリンクをたどると重複なく 0 に至る。

- [確保と再利用](../../Yuta/Surface/WasmMemory/Allocation.lean)は以前の全 Live と残る空き区間を避ける。[make_safe](../../Yuta/Surface/WasmMemory/Progress.lean) は正の幅が 2^32 語未満なら、成功時はその箱だけを書き、trap 時は top だけが進み得ることを示す。先行命令は巻き戻さない。
- [返却](../../Yuta/Surface/WasmMemory/Access.lean)が変えるのは先頭語だけ。通常の load は返却済みなら freedRead。[一時の権限](../../Yuta/Surface/WasmMemory/Permission.lean)があれば、同じ番地・世代で tag の枝が許した第 2 語以降の欄から返却直前の値を読める。確保と呼出しで権限は消える。入口前の箱は返却しない。

## 所有版

[Pool](../../Yuta/Surface/Pool.lean) は共有の tag 読み出しを記録し、同じ tag の回収サイトとの混在を拒否する。別の道の計画で共有箱を返却した不具合は修正済み。[uniform_sites](../../Yuta/Surface/WasmMemory/Uniform.lean) は localPlan の受理と、空の switch を除く Populated からサイトの対応を導く。

[Workers.direct](../../Yuta/Surface/WasmMemory/Composition.lean) は閉じた表の有限実行で違反と unsupported を排除する。成功時の [Reply](../../Yuta/Surface/WasmMemory/Flow.lean) は Good、外の箱と表、返す木の型と所有を保証する。渡さなかった台帳の箱と入口前の箱は、世代と全語を保つ。返る木は渡した箱、新しい領域の箱、世代の進んだ箱からなる。

[進行](../../Yuta/Surface/WasmMemory/WorkerProgress.lean)は、型の合う各地点で進める規則があり、任意の予算で成功、trap、予算を使い切る実行のいずれかが存在することを示す。合流と終端も 1 歩で、途中の呼出し先と予算を共有する。停止性は要求しない。

表には計画の一致、[静的規則](../../Yuta/Surface/WasmMemory/MultiRules.lean)、[unpack の表と添字](../../Yuta/Surface/WasmMemory/Indirect.lean)の検査が必要。入口には Good、登録幅、即値の上限、実在する台帳と型付き引数を要求する。所有木の重複は入口前に限る。[Forward](../../Yuta/Surface/WasmMemory/Forward.lean) は読み出す共有引数が上書きされず次の呼出しにも渡ることを検査し、最初の入口から各回の SharedArgs を導く。引数の位置は変えてよい。

## 普通版と境界

[borrow_safe](../../Yuta/Surface/WasmMemory/BorrowBody.lean) は回収計画が空で、[Code](../../Yuta/Surface/WasmMemory/BorrowRules.lean) と入口の型が合い、呼出し先が Contract を満たす場合を扱う。共有の別名を許し、[台帳](../../Yuta/Surface/WasmMemory/BorrowGraph.lean)は宣言欄とクロージャの捕捉値もたどる。成功した各区間で台帳は増えるだけで、区間の初めに載っていた各箱の世代と全語は変わらない。途中で作った箱にも以後この性質が適用される。[ordinary_safe](../../Yuta/Surface/WasmMemory/BorrowProgress.lean) は普通版だけで閉じた表から、任意の呼出し深さで Contract を導く。通常のクロージャ、末尾呼出し、again を含む。

[Pool.target の検査](../../Yuta/Surface/WasmMemory/BorrowEdge.lean)から、行き先が変わるときの所有引数は即値か公開入口の末尾に渡す引数に限られる。[途中の呼出し](../../Yuta/Surface/WasmMemory/BorrowShared.lean)では普通版の台帳を共有用に使える。[公開入口](../../Yuta/Surface/WasmMemory/BorrowEntry.lean)で entry と top が等しく、別に読む共有引数がない場合は同じ木を二度渡せる。型表の対応、元と複製先の宣言、実際の入口条件は target 単独では分からない。

[復帰](../../Yuta/Surface/WasmMemory/BorrowReturn.lean)では返った木を共有台帳に加える。数と所有欄で閉じた型ならそのまま読める。所有印を消した位置に共有番地があれば、Missing として共有グラフの型と、結果の参照なら世代の証拠も要る。

[生成例](../../Tests/WasmMemoryExamples.lean)で所有版 45 本すべてが受け渡しの検査を通り、43 本の結果は追加の共有情報が不要だった。普通版は 100 本中 99 本で Code を構成した。残る 1 本はバイト列を扱う。これは specialize 時点の集計で、所有版のうち 1 本では後に直接再利用が優先される。

## 未証明と対象外

普通版と所有版を混ぜた表全体の合成、所有版内で新しく作る共有グラフの受け渡し、公開入口で所有木と別に読む共有グラフの分離、IRCheck 単独からの全前提の導出は未証明。Deep の保存枠、直接再利用、バイト列操作、生成バイナリとの対応は対象外。WebAssembly 側では load/store、global、分岐、ページ拡張と trap、ホストの reset の意味に依存する。
