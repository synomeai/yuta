# Wasm の確保と空き一覧

対象は [Wasm.lean](../../Yuta/Surface/Wasm.lean) の固定断片を写した[機械](../../Yuta/Surface/WasmMemory/Machine.lean)。段階 1 は既に物理配置が正しい状態からの局所的な保存を示す。Pool の合格からこの状態を導く部分は残っている。

## 何が保たれるか

番地はバイト単位で、整列した先頭番地ごとに 64 ビットの語を置く。実効番地は基底を 32 ビットに切り詰めた後でオフセットを加える。ページ数に 65536 を掛けたものが容量。表は start から始まり、末尾を 8 に切り上げた base までを予約する。未使用の語は観測しない。拡張時のゼロ初期化や任意の非整列アクセスは扱わない。

[Good](../../Yuta/Surface/WasmMemory/Invariant.lean) は各箱の幅、空き一覧、外の所有、世代を証明用に記録する。Links は head から実際の先頭語を読み、有限回で 0 に至る。各一覧は重複なし。番地の幅が一意で、異なる先頭の区間は交わらない。使い終えたまま一覧に戻らない箱も Live に含める。

- [Allocation](../../Yuta/Surface/WasmMemory/Allocation.lean) の alloc_fresh と spend_fresh は、成功した箱が以前の全 Live と残る全空き区間から離れ、結果も Good になることを示す。
- [Progress](../../Yuta/Surface/WasmMemory/Progress.lean) の make_safe は正の幅が 2^32 語未満なら違反がなく、成功時はその箱だけを書き、trap 時は top だけが進み得ることを示す。trap による無書き込みは当該確保に限る。先行命令は巻き戻さない。[Reset](../../Yuta/Surface/WasmMemory/Reset.lean) は初期領域が収まる場合の復帰を扱う。
- [Access](../../Yuta/Surface/WasmMemory/Access.lean) の stores_at、made_preserves、made_table は各語の値、既存の箱と表の保存を示す。外の箱には outside_live を使う。park_local と park_payload は先頭以外の保存を示す。
- [Safety](../../Yuta/Surface/WasmMemory/Safety.lean) の park_good は登録済みの専有箱を返却できること、tag_old と call_old は入口より前なら状態が変わらないことを示す。[Layout](../../Yuta/Surface/WasmMemory/Layout.lean) は headOf の範囲と単射性、幅の登録、即値と箱の分岐を扱う。末尾 callPtr には返却がない。

## 検査から導いていない前提

|名前|必要な事実|
|---|---|
|ImageFits と initial_good の fits|表の配置、初期ページ数、実際のデータの有効性。ホストは globals やリンクを書き換えず、reset 時には古い根を捨てる。|
|make_safe の pos、size|語数は正で 2^32 未満。有効な関数本体の各語の store がこの上限の根拠。room_bound の piece、request は列の長さから別に制限する。|
|Live、Owned、outside|物理番地と幅、世代が対応し、返却する根には他の所有者がいない。Owned は内部の生存箱という記録であり、別名を数えない。外の全子孫も借用として記録する。|
|tag_box の layout、reg、own|実タグと幅、選択したサイトと一覧が対応し、入口以降に回収する箱は内部所有。即値、表、箱の区別が正しい。|
|resume と callPtr の呼出規約|正規の継続と返却先で、呼出後も対象が同じ所有世代に属する。resume は古い番地でも専有する枠を受け取る。保存欄を読み終えるまで再利用しない。|

Pool の openCell は根を消費する。tag はその場で先頭語をリンクにするが、Pool.arm と scan は枝の宣言済みの欄を次の barrier まで読める。通常の load では freedRead になる。段階 2 では、消費した根の再使用と、未読の欄に限定した読み取りを区別し、読み取り中に再利用されないことを別に示す必要がある。検査が受理する IR があり、無条件の「返却後に一切読まない」は成立しない。

## 対応の範囲

サイト探索と呼出そのものは外側で行う。入力の語は評価済み。direct の反復上書き、列の操作、プログラム全体の合成、生成バイト列との一致は対象外。違反は監視用の結果であり、生成コードが検出するとは限らない。

固定断片の対応は小さなスタック意味論で分けて証明できる見込みがある。park は local.get、wrap、global.get、store、global.set の直線列。spend は head のゼロ判定と load、alloc 呼出の仕様を加える。allocCode は size、grow の結果と失敗値、符号なし比較、シフト、unreachable、trap 時の global 更新が要る。次に実際の made の出力との対応には LEB と命令境界の復号も必要。現状の行番号は照合用で、これらの対応を証明していない。
