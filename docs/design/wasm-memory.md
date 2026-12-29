# Wasm の確保と空き一覧

対象は [Wasm.lean](../../Yuta/Surface/Wasm.lean) の固定断片を写した[機械](../../Yuta/Surface/WasmMemory/Machine.lean)。段階 1 は既に物理配置が正しい状態からの局所的な保存を示す。段階 2 では Pool のログと実行を対応させ、型と所有の前提の下で違反を排除する。検査合格だけから違反の不在は導けない。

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

Pool の openCell は根を消費する。tag はその場で先頭語をリンクにするが、Pool.arm と scan は枝の宣言済みの欄を次の barrier まで読める。通常の load では freedRead になる。段階 2 の read は、同じ世代で有効な arm の権限がある場合にだけ、この失敗から後続欄を読む。検査が受理する IR があり、無条件の「返却後に一切読まない」は成立しない。

## 段階 2 で証明した範囲

[Execute](../../Yuta/Surface/WasmMemory/Execute.lean) は Ins、Last と合流のための継続を順に実行する。分岐には実際の局所値と Wasm.branch を使い、合流の値を一括で評価する。末尾呼出と again は道の終端として引数を渡す。[Failure](../../Yuta/Surface/WasmMemory/Failure.lean) は失敗した命令とそこまでの実行を Fails で表す。

[Body.body_safe](../../Yuta/Surface/WasmMemory/Body.lean) の対象は localPlan が受理し、下記の条件を満たして**正常終了した道**。結果は Good、Frame、CheckedRun の三つ。

- [Replay.local_replay](../../Yuta/Surface/WasmMemory/Replay.lean) は実行時の分岐に沿う scan、arm、rename、move、finish と最終ログの所属を与える。Budget の燃料や 512 件の制限を緩めていない。[Sites.validate_site](../../Yuta/Surface/WasmMemory/Sites.lean) はログ内の全 openCell が生成側の検索で同じ幅を返すことを示す。
- 各 tag と非末尾 callPtr で実際に返却したとき、対応する局所名は直前の Facts.roots にあり、その後は retired に残り根として再束縛されない。その番地は現世代の内部生存箱で、返却後は一覧に入る。[Returns.no_second](../../Yuta/Surface/WasmMemory/Returns.lean) により途中の Frame を挟む同一番地の 2 回の返却は、必ず異なる世代になる。Owned は別名の本数を表さない。
- [Permission](../../Yuta/Surface/WasmMemory/Permission.lean) は実際の返却時に局所番号、番地、世代、タグ値、返却前の語を記録する。arm は対応する宣言から読める宛先と欄番号を選ぶ。確保と呼出で全権限を消す。read_permitted は返却後に成功した読みの権限と元の値を保証する。[Field.tag_field](../../Yuta/Surface/WasmMemory/Field.lean) は整合した箱と宣言の下で、tag 直後の該当 arm の読みが成功することも示す。入口前の箱は通常の load を使う。
- [Run.run_effect](../../Yuta/Surface/WasmMemory/Run.lean) は成功した各ステップで Good と権限の整合性を保ち、表と外部所有の全語を保存する。until_stop は停止直前までの保存。割当 trap の直後は top が進み得る。

### 必要な条件と反例

1. Context の plan と info が検査時の値に一致し、入口は Good で一時権限が空。
2. [UniformSites](../../Yuta/Surface/WasmMemory/Ownership.lean) は、任意の静的な道で scalar の tag を使う場合、その (tag,root) の検索が空になること。全分岐について Facts と名前だけで述べる。**現在の検査では保証されない。**
3. CallSpec は成功した呼出の Good と Frame、渡した所有の範囲、戻り値の重複なしと所有移譲、渡さない生存箱の保存を要求する。Unpack は間接呼出の成功時にヒープが不変であること。body_safe が直接利用するのは CallSpec.effect と Unpack。入出力の所有木との対応とこれらの条件を実際の呼出から導く証明は残る。

最初に手書きの IR で見つけた。片方の枝は共有型の make を局所 2 に入れて tag 3 で消費し、他方は共有引数を合流で局所 2 に入れて tag 3 で読む。後者には openCell がなく、前者のサイトだけが両方に適用される。IR.Check.program と Deep.Check.locals が受理し、Pool.specialize が所有版を作る。Rows と Deep を通した Wasm の観測値は一覧なしで [0,1,1]、ありで [0,1,0]。共有箱の先頭語が壊れる。

同じ誤りは yuta のソースからも起きる。番号の重複は要らない。match の片方の枝が新しい箱、他方が共有の引数で、合流した値を次の match がタグだけで分けると、合流先の局所は一方の道でだけ根になる。Pool.rename は根でない値を黙って通すので、受理された本体が共有の箱を返却する。

~~~
Library Join {
  data Nat { 0; S(Nat) = 1; }
  data D { A; P(Nat, Nat); }
  type Box { Nil; Full(Nat); }
  fn work(n: Nat, m: Nat, d: D): Box {
    match n {
      0 => Nil;
      S(k) => let x: D = match m { 0 => P(k, k); S(j) => d; }; match x {
        A => work(k, m, d);
        P(_, _) => Full(k);
      };
    }
  }
  fn both(n: Nat, m: Nat, d: D): (Box, D) { (work(n, m, d), d) }
  fn main(n: Nat, m: Nat): (Box, D) { both(n, m, P(m, n)) }
}
~~~

`Join.main 1 1` は核では (Full(0), P(1, 1))、生成した実行ファイルでは (Full(0), A)。2 番目の枝が欄を読む形なら scan が late で断る。UniformSites はこの本体で成り立たない。実装はまだ直していない。

### 違反を排除する条件

[no_violation](../../Yuta/Surface/WasmMemory/NoFault.lean) は、次の条件で各 fault について `¬ Fails c f s (.violation fault)` を示す。正常終了は仮定しない。停止性や trap の不在は主張しない。確保、呼出先、算術自体が trap になり得る。

- 上の plan、info、Good、空の権限、UniformSites に加え、登録された幅をヒープが備える。[Schedule](../../Yuta/Surface/WasmMemory/Schedule.lean) は localPlan の成功から各分岐の後続の検査を復元する。[Prefix](../../Yuta/Surface/WasmMemory/Prefix.lean) は失敗する命令のサイトも終端ログに現れることを示す。静的に到達する switch はすべて枝を持つと仮定する（Populated）。空の switch では直前までの記録に終端ログがないことがある。
- [Forest](../../Yuta/Surface/WasmMemory/Forest.lean) で、入口の根から宣言の some 欄を再帰的にたどる。即値は空行に対応し start 未満。箱は実タグが指す非空の行と同じ欄数を持つ。Backed は台帳内の全番地の重複なし、生存、世代、各語とメモリの一致を要求する。所有する箱は入口以降なら outside でない。入口前も木は分離していると仮定し、返却はせず通常の load を使う。[shared_apart](../../Yuta/Surface/WasmMemory/Separation.lean) は全子孫と台帳に載せた共有箱の区間が交わらないことを示す。none は任意の語を許す。外から見える共有の子孫まで台帳に載せたことは個別に確かめる必要がある。
- [Typing](../../Yuta/Surface/WasmMemory/Typing.lean) は命令位置ごとの論理的な型と配置の証明を受け取る。入口でラベルが成立し、ラベルから根の木、fields の権限または入口前の参照、scalar の tag に使う即値または共有箱、make の語数、呼出の定義域を導けることが必要。さらに各成功ステップで、指定の台帳更新後にも次のラベルが成立することを仮定する。これは強い仮定で、所有の木が scan、rename、arm に沿って保たれることの証明はここに残っている。no_violation が示すのは、その論理的な保存から実際のヒープでの違反の不在が出ることまで。[Transfer](../../Yuta/Surface/WasmMemory/Transfer.lean) はこの条件と呼出仕様を使い、物理的な生存、世代、内容と権限の整合性を保存する。[Operands](../../Yuta/Surface/WasmMemory/Operands.lean) はその対応から読み出しの成功を導く。[実例](../../Tests/WasmMemoryNoFault.lean) では箱を一つ受け取り tag で返却する本体で全前提を証明した。
- Calls は CallSpec と Unpack に加え、成功時のサイズ一覧の保存、許された引数での成功または trap、直接呼出後の台帳とヒープの一致を要求する。元の CallSpec は常に違反を返す関数でも満たせる。

[Declarations](../../Yuta/Surface/WasmMemory/Declarations.lean) では IR.Check.assignment の tag の型検査と matchesData、make の行、非空性、語数と cells の対応を示した。IR.Check.load では tables の項目でなければ、fields から arm、根と欄型の比較、オフセットを取り出せる。immediate_lt は対応する行数が start 以下という上限を別に使う。最適化後までの型の保存、共有値の追跡、再利用された局所名と世代、合流時の対応から一般の Typing を構成することは**未証明**。

[Uniform](../../Yuta/Surface/WasmMemory/Uniform.lean) の uniform_of_noMixed と check_uniform は、提案された混在の拒否から UniformSites を導く。実際の Join.work では共有引数 1 を合流先 7 に渡す枝で tag 8 は scalar となり、生成側の検索結果は [0,3] になる。照合するのは全静的接頭部の scalar の tag と、全サイトの (tag,root) であり、callPtr 由来の openCell も含む。終端ログには scalar の観測が残らないため、ログ同士の比較だけでは足りない。checkBody は証明用の独立した検査で、燃料切れを拒否する。生成側には組み込んでいない。

## 段階 3 の範囲

[Unpack](../../Yuta/Surface/WasmMemory/Unpack.lean) の table_unpack は、関数表の unpack 印に checkUnpack の裏付けがあり、成功した間接呼出が該当本体の実行に対応すれば Unpack を導く。さらに Deep.Check.locals が通り、局所 0 が宣言どおりの幅の生存箱を現世代で指せば、unpack_safe は違反を排除し、[unpack_run](../../Yuta/Surface/WasmMemory/Captures.lean) は先頭語を除く全欄を順番に返しヒープが変わらない実行の存在を示す。

**未証明**なのは specialize が作る表と呼出先の対応、普通版と所有版をまたぐ CallSpec と Calls、末尾呼出と again の反復。特に target は公開入口の末尾で同じ入口引数を二つの所有引数に渡し得る。手書き IR でこの振り分けを確認した。入口前の箱は回収されないが、現在の木の分離条件には入らない。借用した部分木を重複して参照できる規則か、呼出側の分離証明が必要になる。Deep.save の復帰には arm がないため、継続固有の権限付与も別途必要になる。

## 対応の範囲

段階 2 のサイト探索は生成側と同じキーを使い、呼出本体の結果を外から受け取る。direct の反復上書き、列の操作、プログラム全体の合成、生成バイト列との一致は対象外。違反は監視用の結果であり、生成コードが検出するとは限らない。

固定断片の対応は小さなスタック意味論で分けて証明できる見込みがある。park は local.get、wrap、global.get、store、global.set の直線列。spend は head のゼロ判定と load、alloc 呼出の仕様を加える。allocCode は size、grow の結果と失敗値、符号なし比較、シフト、unreachable、trap 時の global 更新が要る。次に実際の made の出力との対応には LEB と命令境界の復号も必要。現状の行番号は照合用で、これらの対応を証明していない。
