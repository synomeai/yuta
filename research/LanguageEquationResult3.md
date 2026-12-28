| 項目 | 判定 |
|---|---|
| 残った断り | 指摘の3例と `Orders` の種777〜796は、枝あり・なし計21,440通りで断り0。核の計算まで含めた完全性はない。下に β 簡約との境界例を示す |
| 等式の形 | **基底の合同閉包**。部分項の同値類から遷移表を作り、未知の項も子から親へ1回で読む。成功した表について `joins` と `idempotent` を証明 |
| `Program.right` の差し替え | 残り **390〜640行**（前回310〜510行）。元の等式と表の両方の保存、束縛子内の遷移の名前の範囲が増分 |

## 断りの再現と原因

`17715a0` の `LanguageEquationOrders.lean 10 777 branch` では4仮定で2/312、`778 branch` では3仮定で4/78と4仮定で24/312を再現した。後者の合計28件は3仮定分を含む。いずれも核は計算でき、照合では `match` の対象が未知のまま残った。

`Tests/one_limits.py` に次の3件を閉じた呼び出し付きで固定した。番号は表の左から0始まり。`f = flip, a = b = Z, c = S(Z)` で、最後の枝は `match x { Z => c; S(t) => t; }`。

| 仮定 | 開く順 | x | 核の答え |
|---|---|---|---|
| `a=f(c), c=f(a), S(f(c))=S(f(f(Z)))` | 1,0,2 | c | Z |
| `a=a, c=f(f(f(b))), f(f(Z))=a, S(b)=S(a)` | 0,1,2,3 | b | S(Z) |
| `a=f(c), c=f(a), f(f(f(Z)))=c, a=f(f(Z))` | 1,0,2,3 | c | Z |

たとえば2件目の Z 枝では `b=Z`、欄の等式から `a=Z`、したがって `f(f(Z))=Z`。`c=f(f(f(b)))=f(Z)` も同時に必要になる。基底の規則 `f(f(Z))→Z` 単独で `f(f(f(Z)))` に一致する位置は内側の1か所。問題は、別の事実で親を先に置いた経路と、子を先に置いてから親を読む経路を、置換列が同じ所まで追えないことにある。

## 等式だけで保証すること

`Case.equations` は `learn` に渡した対を保持する。`Case.facts` はそこから作った表で、別の仮定を足すときは元の対から再構成する。毎回、次の意味の表を1個だけ使う。

1. 局所名は定数。`Ground.pool` は両辺の部分項を、中間の適用、型注釈、束縛子の本体も含めて集める。クラスの名前にはその中の項を使う。外形を使うため構成子や組、λ、型を優先し、次に定数を選ぶ。`a=S(k)` なら `S(k)` が見える。同順位の名前は入力順に依存し得る。
2. `join` が二つの代表を統合し、旧代表を指す行を一斉に付け替える。`edges` が各部分項から「親の記号と子の代表の列 → 親の代表」を作る。同じ入力に二つの出力があれば統合する。同じクラスに入った構成子からは対応する欄の等式も得る。構成子番号が食い違うクラスは `.impossible`。
3. 残りの部分項数で `close` を構造再帰する。異なる現在の代表だけを統合し、どの代表も元の部分項なので、異なる部分項が P 個なら統合は高々 P−1 回。新しい項を閉包の仕事に追加しない。恒等遷移を省き、同じ出力の重複は許す。左辺が構成子でなく入力自体が既に表の条件を満たすときは `direct` で構築を省略する。
4. `canon` は子を読んでから表を1回引く。該当行がなければ子の代表から組み立てる。表の出力をその場でもう一度展開しない。輪、同じ左辺、後から一致する引数、自己参照を同じ操作で扱える。`f(Z)=S(f(f(Z)))` も捨てない。基底の完備化でも等式部分は扱えるが、構成子を見せるための項順序と重なりの生成を別に設計する必要があり、今回は有限な部分項の統合を選んだ。

`solve` は元の全対と表の全行で左右の `canon` が等しいことを検査する。不成立は比較全体の拒否で、起こらない場合として捨てない。今回この拒否は観測していない。

### Lean で証明した範囲

- `LanguageEquationStep.lean` の `Consequence` は元の対、反射・対称・推移と全ての構文の直下での合同。`layer` の各欄を異なる変数で指定できる。束縛子内の de Bruijn 番号は文字どおりの記号で、文脈中の未知値は閉じた独自の定数。自由変数に任意の項を代入する規則は含めない。
- `canonical` はこの関係で結ばれた項が同じ代表になること、`joins` は同じ始点から導いた二つの終点の代表が一致すること、`idempotent` は代表を読み直しても不変なことを示す。表に出てこない文脈にも適用できる。同じ表での合流であり、別の列挙順で代表の文字列まで一致するという主張ではない。
- `solveIff` は任意の閉じた解釈 θ と `solve fs = .ok table` の下で `Holds θ table ↔ Holds θ fs`。構成子の欄の分解は通常の合同の逆向きなので、別に `Even.ofIntro` による意味の保存を証明した。真の入力から `compile` が矛盾を返さないことは `compileHolds`。全入力で表の検査に必ず成功することまでの形式証明はない。
- `reflReal`、`chooseRefl`、`oneStep`、`comparedAt`、`hintLeaf` を再検査。上記の `joins`、`idempotent`、`solveIff` を含む8定理の公理の依存は `propext`、`Classical.choice`、`Quot.sound` のみ。実在する行の解釈や子の帰納仮定を受け取る局所定理で、手がかりの正しさは仮定しない。

## 核の計算との境界

`settleIn` は従来どおり定義を展開し、核の計算、`unmoved`、再計算を行う。その後の `reduceWith` の1段は `t → canon t → compute (canon t) = v`。変化がなければそこで終える。節数が減るときは続行する。増えるか同じときは、**段の入口 t にどの表のキーが部分項として現れるか**を記録する。未記録なら続行し、既出なら `canon v` を返す。記録は1回の照合対象ごとに空から始める。表を削ったり、別の順に試し直したりはしない。

停止の尺度は（未記録のビット列の数、t の節数）の辞書式順序。`freshMask` が前者の減少を証明する。表が M 行なら候補数は最大 2^M。全列の列挙は停止証明だけに現れ、実行時に保存するのは実際に訪れた列だけ。節数だけでは相互再帰の展開で項が増えて止まり、キーを個別に消費すると次の `match` でも同じキーを使う例を取りこぼした。既存の核の計算や場合分け自体の上限は変えていない。

**混合系の非合流の小例**（`LanguageEquationFuel.lean` の `boundary`）。直接 `g = (λ x. x), g(Z) = b` を表にする。`g(Z)` と `(λ x. x)(Z)` の代表は共に b。一方、後者を核で先に β 簡約すると Z で、照合は b と Z を同一視しない。計算した結果を全クラスの新しい等式として追加していないためである。これは生の等式と項による境界試験で、原文の正常な翻訳が断られた件数には含めない。各段の意味の保存は `canonSame` と `computeSame` から `reduceWithSame`、`settleSame` で示した。計算を含む合流や全ての正しい翻訳の受理は主張しない。

## 核との比較と回帰試験

`LanguageEquationOrders.lean` は、以前の2〜4仮定の乱数列を保ち、各種の末尾に5仮定の組を加えた。後から引数が一致する例、`a=f(c), c=f(a)`、同じ呼び出しへの制約も残した。5仮定では `c=S(a), a=f(c), S(g(a,f(c)))=c` に無作為の2式を合わせる。`g` は証人の2値上で xor として動き、両引数を使う。構成子の欄から自分へ戻る例も含む。全ての仮定を同時に満たす呼び出しを用意し、穴なしの構築と `world.run` を先に行う。照合の結果による試料の選別はない。

| 仮定数 | 1種・片側の組数 × 順列数 | 枝あり | 枝なし | 不一致 |
|---:|---:|---:|---:|---:|
| 2 | 13 × 2 | 520 | 520 | 0 |
| 3 | 13 × 6 | 1,560 | 1,560 | 0 |
| 4 | 13 × 24 | 6,240 | 6,240 | 0 |
| 5 | 1 × 120 | 2,400 | 2,400 | 0 |
| 合計 | 536通り × 20種 | 10,720 | 10,720 | 0 |

比較の単位は実行した順列。種をまたいで重複する固定例を含む。核が拒否した試料も0件であり、無効な入力一般での一致を測る試験ではない。

| 試験 | 結果 |
|---|---|
| `yuta`、`one-link`、`source-meaning`、`Agreement`、`Live`、`Values` | ビルド成功 |
| `Fuel` | 原例・逆順・二分木版とも核の答えは Z、照合も受理。128段の自己参照、同じキーの衝突、束縛子の下の合同も確認 |
| `Swap` | 核で区別した21組は全て拒否。手がかりを変えた8通りで取り違えの受理なし。同じ値の対照のうち `rewrite` の向きだけを変えた核への差し替えは前回同様に拒否 |
| `one.py`、`one_limits.py`、`SourceGaps` | 成功 |
| `OneReread` | 21組。検出1,727、影響なし42、見逃し0 |
| `source-meaning 1500` | 既存例1,680呼び出し、法則609例、スキップ18。生成1,500件の114,110呼び出しと451式、lex 1,500件の30,016呼び出しで差0 |
| `source-meaning holes 800` | 800件の130,964呼び出しで差0 |
| `directions.py` | 直接、順向き、逆向きの全6順で `--compare` は equivalent、`--exchange` は exchangeable |

## 費用

部分項 P 個の収集は既に見た部分木で打ち切る。統合の各段で表を再作成し、恒等遷移どうしの組を省く。非恒等行が D 個なら候補は1段で高々 D×P 組、段数は高々 P。代表の検索、欄の走査、項の構造比較は別にかかる。表を使う側は1回の `canon` で入力の各節を1回訪ね、各節で最大 M 行のリストを引く。いずれも定数時間のハッシュを仮定していない。

`LanguageEquationFuel.lean` の `cascade` は `a=b, fⁿ(a)=u, fⁿ(b)=v` の3式だけから、各段で親を統合し `u=v` を確認する。`lake env lean --run` での `Ground.solve` 1回の実測。起動、試料作成、検査用の再集計を除く。

| n | 異なる部分項 | 表の行 | 時間（µs） |
|---:|---:|---:|---:|
| 4 | 13 | 4 | 389 |
| 8 | 21 | 4 | 1,747 |
| 16 | 37 | 4 | 12,853 |
| 32 | 69 | 4 | 124,651 |

最終表が小さくても、長い鎖の閉包にかかる時間は無視できない。自己参照の二分木では `f(a)`、`f(Z)`、右辺の代表は同じ深さ4・7節で安定した。別の非循環の倍化列では、14式で元の対56節・表27行。根の代表だけなら全木を作らない。各欄を末端まで観測すれば32,767節になり、以前の main の手順を同じ入力で実行した値と一致した。ここでの節数は `Fuel.tree` による木の出現数で、適用の関数部分を別に数えない。

### Examples の時間と最大値

`HintBench.py` の95ファイル・56組を、変更前の実行ファイルと最終版で1組ずつ交互に測った。終了値、標準出力、標準エラーの差は両順とも0件。`Format/Draft` は両版で未完成として終了した。

| 実行順 | 変更前の合計（秒） | 最終版の合計（秒） |
|---|---:|---:|
| 変更前 → 最終版 | 26.576 | 26.212 |
| 最終版 → 変更前 | 20.348 | 20.189 |

合計時間の増加は両順とも観測しなかった。個々の組では増減があり、測定間の振れも大きい。速度向上の主張はしない。最適化前には26.05秒から27.41秒に増えたので、既出部分木の収集、恒等遷移どうしの比較、入力自体が表になる場合の重複検査を省いた。

時間の測定とは別に、同じ56組で `bench3.py measure` を実行した。節は `Reread.nodes` で数え、適用の関数部分、型注釈、重複する出現も含める。表のキーと出力の合計は共有メモリのバイト数を意味しない。各最大値は独立に集計した。

| 対象 | 最大 | 例の組 |
|---|---:|---|
| 1場合の元の対 | 10組 | Tool/Grep |
| 表 | 10行 | Tool/Grep |
| 元の対の片辺、表の片辺 | 各14,384節 | Parser/Yuta と Parser/Proof |
| 元の対の両辺の総和 | 27,050節 | 同上 |
| 表の両辺の総和 | 27,057節 | 同上 |
| 閉包に使った異なる部分項 | 550個 | 同上 |
| `settleAt` の入力、混合の各段の入口 | 各337,301節 | Tool/Wc |
| 1回の混合計算で記録したキー集合 | 2個 | Deep |

`learn` 4,417回のうち、部分項を収集して閉包を作ったのは390回。残り4,027回は入力がそのまま表の条件を満たした。`settleAt` の呼び出しは176,279回、表が空でないときの再帰を含めた `reduceWith` の実行は143,975段。節数が下がらずキー集合を調べた156段で、既出の集合による打ち切りは0回だった。

## 再現

リポジトリ直下で順番に実行する。`OLD` には変更前（`17715a0`）に保存した yuta 実行ファイルのパスを指定する。`limit.py` は第1引数が秒、第2引数が MiB で、子を含むプロセスグループの RSS を約50ミリ秒間隔で監視する。この間隔より短いピークは捕捉できない。`bench3.py survey` は時間を短縮するため同じ `LanguageEquationOrders.lean` を一時ディレクトリでネイティブ実行ファイルにし、40回の結果を集計する。`measure` は一時コピーに計測を入れ、通常の実行ファイルと分けてリンクする。

```sh
export LEAN_NUM_THREADS=2
run_limited() { python3 research/scripts/language-equation/limit.py "$@"; }
run_limited 130 4500 lake build Yuta.Surface.Agreement Yuta.Surface.Live Yuta.Surface.Values
run_limited 180 5400 lake build yuta one-link source-meaning
run_limited 130 3900 lake env lean research/LanguageEquationStep.lean
run_limited 20 2600 .lake/build/bin/yuta research/scripts/language-equation/Fuel.yuta --run run
run_limited 120 3900 lake env lean --run research/LanguageEquationFuel.lean
run_limited 120 3900 lake env lean --run research/LanguageEquationSwap.lean
run_limited 240 4000 lake env lean --run research/LanguageEquationOrders.lean 10 777 branch
run_limited 240 4000 lake env lean --run research/LanguageEquationOrders.lean 10 778 branch
run_limited 480 4600 python3 research/scripts/language-equation/bench3.py survey
run_limited 60 2800 python3 research/scripts/language-equation/directions.py
run_limited 180 3800 python3 Tests/one_limits.py
run_limited 300 4500 python3 Tests/one.py
run_limited 300 4500 lake env lean --run Tests/OneReread.lean
run_limited 180 4200 lake env lean --run Tests/SourceGaps.lean
run_limited 360 4500 .lake/build/bin/source-meaning 1500
run_limited 260 4500 .lake/build/bin/source-meaning holes 800
run_limited 400 4500 python3 research/scripts/meaning-reread/HintBench.py "$OLD" .lake/build/bin/yuta
run_limited 400 4500 python3 research/scripts/meaning-reread/HintBench.py .lake/build/bin/yuta "$OLD"
run_limited 320 4800 python3 research/scripts/language-equation/bench3.py measure
```

## `Program.right` の差し替え見積り

既存の帰納法の移行は今回の範囲外。`Agreement` と `Live` の局所補題、`LanguageEquationStep.lean` に既に書いた部分は重ねて数えていない。

| 対象 | 残る作業 | 行数 |
|---|---|---:|
| 名前・呼び出し | 廃止した2語の特別扱いを削る | 15〜30 |
| 事実の保存と名前の範囲 | `runLearn`、`Good.learn`、`Made.learn`、`Beside` と `Steady` に元の対と表を通す。統合、欄の分解、表の構築で範囲を保存する | 180〜285 |
| 被覆 | `agreeGood`、添字列の帰納、`shapesCover`、`shapesSatisfy` に `agrees` と `rowSafe` を接続する | 90〜145 |
| パターンと意味 | `refl` の空束縛、`chooseRefl`、印の排他性 | 45〜80 |
| 読みの帰納 | `bindPat`、空の腕、型・λ 内の被覆 | 60〜100 |
| 合計 | 前回から80〜130行増 | **390〜640** |

古い置換列を順に適用する補題は不要になった。`solveIff` は表と原式の意味の往復に使える。一方、元の対が閉じていても、λ の本体から採った遷移のキーに束縛変数が現れ得る。現状の `Made.facts` と `Live.targetIn` が要求する全行の両辺についての `In L 0` は強すぎる。元の対には閉性を残し、表の行には各深さ n で `In L n lhs → In L n rhs` を渡す形が必要になる。この範囲の証明が主な増分。矛盾も検出するため、旧 `agreeSays` のような無条件の `.impossible` 排除は使わず、真の入力の下で実在する行が落ちないことを使う。
