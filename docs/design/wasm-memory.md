# Wasm の確保と空き一覧

[機械](../../Yuta/Surface/WasmMemory/Machine.lean)は [Wasm.lean](../../Yuta/Surface/Wasm.lean) の固定断片を写す。番地はバイト単位で、8 バイト境界に 64 ビット語を置く。基底を 32 ビットに切り詰めてからオフセットを足す。表は start から base まで、箱は base から top までに収まる。

## 何が保たれるか

[Good](../../Yuta/Surface/WasmMemory/Invariant.lean) は各箱の幅、世代、外の所有、空き一覧を記録する。箱は互いに重ならず、各一覧は先頭語のリンクをたどると重複なく 0 に至る。

- [確保と再利用](../../Yuta/Surface/WasmMemory/Allocation.lean)は以前の全 Live と残る空き区間を避ける。[make_safe](../../Yuta/Surface/WasmMemory/Progress.lean) は正の幅が 2^32 語未満なら、成功時はその箱だけを書き、trap 時は top だけが進み得ることを示す。先行命令は巻き戻さない。
- [返却](../../Yuta/Surface/WasmMemory/Access.lean)が変えるのは先頭語だけ。通常の load は返却済みなら freedRead。[一時の権限](../../Yuta/Surface/WasmMemory/Permission.lean)があれば、同じ番地・世代で tag の枝が許した第 2 語以降の欄から返却直前の値を読める。確保と呼出しで権限は消える。入口前の箱は返却しない。

## 公開入口からの保証

[Mixed.from_host と program](../../Yuta/Surface/WasmMemory/Mixed.lean) は特殊化後の普通版と所有版を一緒に扱う。[静的検査](../../Yuta/Surface/WasmMemory/MixedCheck.lean)と入口条件が成り立てば、任意の予算で[実行](../../Yuta/Surface/WasmMemory/MixedEval.lean)が存在し、どの実行も成功、trap、予算切れのいずれかになる。成功なら Good が保たれ、入口前の全 Live 箱の幅・世代・各語と表は変わらず、返り値は宣言の型を満たす。普通版は導出の深さを数え、所有版の部分木では残りを命令予算に使う。停止性は要求しない。

ホストの条件 HostArgs は Good、全 Live 箱の正確な台帳、世代を含む型付き引数、回収幅の登録、即値の上限を要求する。公開入口で entry を top にそろえる。reset 後は以前の参照を捨て、空の台帳で型が付く引数を使う。

[Pool](../../Yuta/Surface/Pool.lean) は共有の tag 読み出しと同じ tag の回収が混ざる本体を拒否する。[境界](../../Yuta/Surface/WasmMemory/MixedGate.lean)では所有引数を即値に限り、公開入口の先頭の末尾呼出しだけは入口引数も許す。この例外では別に読む共有引数がないことも検査する。入口前の所有木どうしは重複できる。所有版の直接呼出しは所有版で閉じ、間接呼出しは検査済みの [unpack](../../Yuta/Surface/WasmMemory/Indirect.lean) に限る。普通版では一般のクロージャも扱う。

## 検査の範囲

表の静的検査は yuta build には入っておらず、試験で流している。したがって保証が及ぶのは検査に通した表だけで、受理される全プログラムではない。

[生成例](../../Tests/WasmMemoryExamples.lean)では複製キューと宣言、番号、本体の対応が 11 組で一致した。混合表全体は 10 組（105/145 本）で通り、27 入口で空ヒープと引数 0 の証拠を構成した。Reuse は普通版 1 本のバイト列操作が対象外。普通版は 99/100 本、所有版は 45/45 本が個別の規則を満たした。

[結果の復元](../../Yuta/Surface/WasmMemory/MixedReturn.lean)は型の閉包に加え、共有引数をそのまま返す形と、再帰結果に定数の共有欄を付けて返す形を扱う。任意の共有グラフの生成・転送、IRCheck だけからの全条件の導出、特殊化の意味保存は未証明。Deep、直接再利用、バイト列、生成バイナリとの対応は対象外。WebAssembly の load/store、global、分岐、ページ拡張、trap とホストの reset の意味に依存する。
