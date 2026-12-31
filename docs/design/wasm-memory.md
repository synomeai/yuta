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

所有版は、所有の印を消すと型が分からなくなる共有欄を[別の型環境](../../Yuta/Surface/PoolSyntax.lean)で追う。返却後も許された欄から読んだ値は、[元の台帳](../../Yuta/Surface/WasmMemory/Paint.lean)で型と世代が一致する。[呼出しと反復](../../Yuta/Surface/WasmMemory/PaintStep.lean)を通じてこの情報を保ち、[返り値の型](../../Yuta/Surface/WasmMemory/MixedReturn.lean)を復元する。所有版で作った data の箱自体は Pool が根にするため、共有引数や共有欄には渡せない。

## build の判定と統計

[PoolCheck.select](../../Yuta/Surface/PoolCheck.lean) は特殊化のたびに複製番号、宣言、本体と回収計画を照合する。判定に落ちた所有版をまとめて外し、呼出し先と番号を付け直す。普通版の失敗は出力を妨げない。

判定の再帰に使う予算は、入れ子を含む命令・合流・終端の数から決める。普通版は合流先に外側の事実と出力の型を渡す。所有版は同じ台帳をまとめ、異なる台帳を最大 8 通りまで一緒に追う。後続は一度だけ調べる。共有欄の検査では、実行中に作った木から所有する子を取り出す場合など、由来を追えないと候補を外す。これを超える合流や、Pool 自身の経路数・作業量の制限を超える場合は普通版に戻す。

[PoolCheck.checked](../../Yuta/Surface/WasmMemory/PoolGate.lean) は全表の判定から Mixed.Checked を導く。表の一部が対象外でも、呼出し先を含む範囲を再検査する。間接呼出しは全クロージャを候補にする。**included_from_host** は範囲内の入口と HostArgs から、上記の実行と保存を導く。対象は Deep と直接再利用を適用する前の IR である。

統計 JSON の `reuse.ir` で、`removed` は外した所有版の元の番号、`excluded` は範囲外の関数の特殊化後の番号、`entries` は範囲外の公開入口を示す。各項目に名前と理由があり、入口の `at` は原因の関数番号。直接再利用、Rows・表操作、検査できない本体と、それらに到達し得る呼出し元を除く。

[旧 CLI での生成例](https://github.com/synomeai/yuta/blob/b2bb59235b6ece22cc063a92d8736aae5a9486fe/Tests/WasmMemoryExamples.lean)では普通版 102/103 本、所有版 46/46 本が個別の規則を満たし、後段の除外を含めて 35/43 入口が範囲内だった。

Examples と Tests/Host のうち出力できる 98 ファイルでは、668 入口のうち 517 が範囲内で、所有版は 1 本も外れなかった（ファイルの間の重複を含む）。範囲外の 151 の理由は、Rows・表の操作が 87、行や関数などの型を持つ場所の定数が 35、型や即値の規則に合わないものが 22、直接再利用が 6、所有版との境界が 1。範囲外でも答えが誤りという意味ではなく、この証明が及ばないことを示す。

特殊化の意味保存、統計の文字列化、Deep の保存枠、バイト列への変換、生成バイナリとの対応は未証明。WebAssembly の load/store、global、分岐、ページ拡張、trap とホストの reset の意味に依存する。
