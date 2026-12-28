| 例 | 結果 | 変更後に確認したこと |
|---|---|---|
| tree 40段 | **解消** | main は上限に達した。変更後は3回とも最後まで検査し `checked`。 |
| tree 16段 | **短縮** | 両版とも受理。CPU 時間は約127分の1。 |
| head 19段・40段、Copy/Limits | もともと完了 | 両版とも受理し、表示も同じ。 |
| show 1回（a1、u1） | もともと完了 | 両版とも受理し、表示も同じ。 |
| show 2回（a2、u2、two_names、rewrite_var） | **未解消** | 両版とも上限到達。束縛の内側での計算と検査が残る。 |
| growth 18段 | **未解消** | 両版とも上限到達。共有しても異なる節点が指数的に増える。 |

| 入力 | main 秒 | main MiB | 変更後 秒 | 変更後 MiB | 時間比 |
|---|---:|---:|---:|---:|---:|
| Examples 53組の合計／最大 | 82.6813 | 1460.2 | 81.3838 | 1451.8 | 0.984 |
| Codegen/Spec Direct Proof | 22.3736 | 1460.2 | 23.1372 | 1451.8 | 1.034 |
| Lexer/Spec Direct Proof | 1.5343 | 110.8 | 1.5972 | 110.0 | 1.041 |
| Parser/Grammar Action Sets Lookahead Spec Brackets Descent DescentProof | 13.1888 | 755.7 | 11.9602 | 706.5 | 0.907 |
| Parser/Grammar Action Sets Lookahead Spec Yuta YutaSets Syntax YutaAction Machine MachineProof | 37.2496 | 862.4 | 36.4908 | 808.2 | 0.980 |
| Copy/Limits | 0.2166 | 12.1 | 0.1922 | 12.2 | 0.887 |
| head | 0.0108 | 7.2 | 0.0096 | 7.3 | 0.892 |
| inputs/a1 | 4.2020 | 219.7 | 3.9266 | 219.7 | 0.934 |
| inputs/a2 | rss | 1531.5 | rss | 1538.1 | — |
| inputs/rewrite_var | rss | 1538.9 | rss | 1526.9 | — |
| inputs/two_names | rss | 1543.8 | rss | 1530.3 | — |
| inputs/u1 | 7.9573 | 289.8 | 8.0209 | 289.8 | 1.008 |
| inputs/u2 | rss/time | 1528.6 | rss | 1531.3 | — |
| tree | 1.4166 | 105.3 | 0.0112 | 7.2 | 0.008 |
| tree40 | rss | 1537.1 | 0.0120 | 7.3 | — |
| head40 | 0.0126 | 7.3 | 0.0113 | 7.4 | 0.897 |
| growth | rss | 1530.7 | time | 857.3 | — |

## 判定

`Examples/` の99ファイルを含む53組すべてで、終了コード・標準出力・標準エラーが一致した。52組が成功し、Format/Draft の1組は両版とも拒否した。各版2,015回の実行を集計した。通常例の CPU 時間の中央値の合計は **82.681秒から81.384秒（0.984倍）**。合計では1.05倍以内だが、**個別には7組が1.05倍を超えた**。7組とも main の中央値は25 ms未満で、0.1秒以上の組はすべて1.05倍以内だった。各入力で必ず1.05倍以内という目標は未達。以下は超過した全件で、括弧内は時間比と差のミリ秒。

`Count`（1.084倍、+1.69 ms）、`Guarded`（1.067倍、+0.77 ms）、`Traversal`（1.053倍、+0.75 ms）、`Box/Spec Twice Client`（1.115倍、+2.07 ms）、`Policy/Spec High`（1.057倍、+1.28 ms）、`Policy/Spec Recent`（1.051倍、+1.23 ms）、`Queue/Spec Tagged Client`（1.057倍、+1.07 ms）。

遅い例28組のうち両版で全回完了した22組も、合否と両出力の差は0件。`linear`、`once`、`unused`、`naming`、`namingC` の拒否も一致した。40段は16段の構成を延長した回帰試験で受理を確認した。計算の一致証明は入力の段数に依存しない。未完了分には直接比較できる main の出力がない。

## 何を共有したか

基準は `../MN` の main 3636a847、比較対象の検査器は 9c1f6435。以後の変更は測定・報告だけ。
`../SLO/research/Known/Sharing.lean` の `sharing` と `sharing_same` が示す、同じ正規形に同じ節点を割り当てて比較する方法を使った。存在証明から実行コードを取り出したわけではない。実装と元の計算の一致はこのリポジトリで別に証明した。

- `Yuta/Kernel/UK2/Sharing.lean` は既存の `Val.evalLayer` と `Val.readLayer` を使う。同じ値への複数の辺で読み戻しを繰り返さず、別の経路からできた同形の部分項も `ShareCommon.shareCommon'` でまとめる。比較時は両根を一緒にまとめる。番号はその共有範囲での節点のアドレスで、永続的な番号、名前専用の番号表、比較結果の別表は作らない。
- 同じ表の仕組みを評価、読み戻し、変数のずらしと置換、署名の変換、核への書き出し、検査と再読に使う。用途ごとに表の寿命を区切る。アドレスだけで結果を決めず、キーの項や値、必要な環境・深さ・残り回数も検査する。衝突時は再計算する。表は `Quot` で包み、各行に元の関数と同じ結果である証明を付ける。節点が別なら構造比較が残る。
- `UK2.Shared.normal_eq` は任意の計算上限で、失敗も含めて元の `computeAt` と一致する。`choose_eq`、`equal_eq`、`run_eq`、`same_eq` などにより、計算の差し替えを正当化した。核の規則と受理の定理の文は変更していない。`OneContext.push_iff`、`Surface.accepted` などのビルド出力で確認した公理は `propext`、`Classical.choice`、`Quot.sound` の範囲内。
- `OneContext.Walk` では同じ文脈の構築子などの検査結果を再利用する。使用量は live の真偽ごとに遅延して計算し、`handsR` が各欄から取り出して毎回加算する。左と右が同じ節点でも2回分になる。ソース側で待っている呼び出しを探す順は、元と同じく最後の出現で決まる。目標に名前を残す変更、文脈の等式を新しく計算に使う変更はない。
- 40段は比較だけを速くしても、証明書で自由変数と大域名の範囲を調べる `inB` と、リンク時に束縛を置き換える `placeFrom` が再展開していた。この2か所も `ScopeTest.check_eq` と `Placing.shared_eq` で共有に接続した。

## 適用範囲と限界

木の大きさを毎回数えてから共有表を作る試作は通常の処理を遅くした。そこで、項と評価結果の代表的な経路で構築子などの分岐が11段続くかを調べる。検出しなければ従来の計算に戻す。11は性能上の閾値で、計算上限や受理条件ではない。この簡易判定では、深い分岐が別の枝やクロージャーの中に隠れた場合を取りこぼす。すべての大きな項について、異なる節点数に比例する実行時間を保証するものではない。

`tree` の片側の展開サイズは 2^(n+1)−1。40段なら2,199,023,255,551節点に対し、異なる部分木は葉を含め41個。左右は異なる関数で同じ結果を作る。`head` は最終結果自体が小さく、main でも完了する。

`show` を2回重ねる例は、異なる正規形が本質的に多い例とは区別する。束縛の内側の読み戻しと、文脈を変えて繰り返す型・使用量の検査が残る。読み戻した木をまとめ、読み戻し中の評価も保存した別の試験版は型・使用量の処理でメモリ上限に達したため採用しなかった。使わない変数だけが異なる環境を同一視するには、元の計算との一致を別途保証する必要がある。今回は異なる文脈間の流用を行っていない。

`growth` は `Known/Growth.lean` の例を18段の yuta 関数にした。左では P(Z,x)、右では P(P(Z,Z),x) として経路を残す。異なる部分項だけでも少なくとも 2^18 個ある。これは同じ部分項をまとめるだけでは一般に解消しない。測定での打ち切りと、族全体に対するこの下限は別の根拠である。

## ビルドと試験

`LEAN_NUM_THREADS=2`。指定された `turn.py` の順番待ちの後、時間・メモリ制限付きで実行した。
`lake build Yuta yuta Tests` は657件成功。追加のテスト用実行ファイルもビルドした。
`Tests/Sharing.lean` は束縛変数、止まる場合分け、進む場合分け、計算上限による失敗を含む11項を、上限0から13まで元の `computeAt` と照合する。

選択した3項目はすべて成功した（合計70秒）。実行コマンドは `python3 Tests/run.py OneReread.lean one_limits.py diagnostics.py`。外側・内側とも実行用スレッドを1に制限した。

| 選んだ試験 | 選んだ理由 |
|---|---|
| OneReread.lean | 正規形を共有しても、翻訳先の変数・構築子・分岐を故意に変えた誤りを再読で検出できるか確かめる。 |
| one_limits.py | 40段の木の受理、異なる葉の拒否、線形な値を2つの欄に渡す拒否を含め、検査の境界を確かめる。 |
| diagnostics.py | 正規形の比較に失敗した際の位置・反例・診断表示を確かめる。 |

全24項目の実行は中断後に再開していない。中断前に `one-parser` と `codegen.py` は成功した。
`source-meaning holes 4000` は中断時点で完了記録がなく、未確認とした。
次の18項目は実行しなかった。

- `one-link long`、`search.py`、`conflict.py`、`OneLexer.lean`、`one.py`、`source-meaning 4000`
- `qualified 4000`、`outside.py`、`long.py`、`tools.py`、`spec_parts.py`、`pieces.py`
- `SourceGaps.lean`、`OneGenerate.lean`、`lex_search.py`、`ecosystem.py`、`round-trip 20000`、`layers.py`

## 測り方

`/usr/bin/time -l` は `sysctl kern.clockrate: Operation not permitted` で命令数を取得できなかった。Darwin の `wait4` が返す子プロセスの user + system を CPU 秒、最大 RSS を MiB（2^20 バイト）で表示する。待ち時間は含まない。時間比は変更後 ÷ main。各組の時間・RSS は各版の中央値、合計行は時間の中央値の和と RSS の中央値の最大値。

各組で main→変更版、変更版→main の順を交互に繰り返した。通常例は main の最初の3回の CPU 中央値が0.05秒未満なら計15回、1秒未満なら計7回、それ以外は3回。その時点で main の中央値が0.1秒未満の全38組は、短時間のばらつきを確かめるため遅速を問わず各51回まで増やした。集計には初回分も含めた。遅い例は各3回。全測定を直列化し、各回で終了コードと標準出力・標準エラーを改行を含めて照合した。通常例は1プロセスあたり実時間480秒・RSS 24億バイト、遅い例は50秒・16億バイトが上限。RSS は10 ms間隔の標本なので瞬間値は上限を超え得る。`rss` はメモリ打ち切り、`time` は時間打ち切り。どちらも拒否、完了時間、合否の一致に数えない。

`Examples/` は依存ファイル込みで53組。Queue の交換は `exchange` を用いた。遅い例は `origin/exp/slow-check:research/Slow` の全25ファイルに、tree と head を40段にしたもの、growth を加えた。Decimal を使う例には Word、Bytes、Decimal を先に渡した。実際の引数は `bench.py` の `examples` と `slow` にある。

ビルド済みの SHR で再測定する手順。2つの検査器のビルドは各作業場所のものを使い、隣のファイルには書き込まない。

```sh
mkdir -p .work
export LEAN_NUM_THREADS=2 TMPDIR="$PWD/.work" PYTHONDONTWRITEBYTECODE=1
python3 research/scripts/language-speed/bench.py examples auto ms > .work/examples.jsonl
python3 research/scripts/language-speed/bench.py examples extend ms .work/examples.jsonl > .work/extra.jsonl
cat .work/examples.jsonl .work/extra.jsonl > .work/combined.jsonl
python3 research/scripts/language-speed/bench.py slow 3 ms > .work/slow.jsonl
python3 research/scripts/language-speed/summarize.py .work/combined.jsonl .work/slow.jsonl
```

## 開発中の確認

最初の PROGRESS 記入後、外部コミットまでの間に次の作業中の Walk も取り込まれた。接続後に全変更を含むビルドを再実行して確認した。途中の fe76182b では通常例合計が1.070倍、Parser/MachineProof が1.174倍だった。表の検索で要素とリストの参照を何度も増減していたため、比較の引数を借用し、共有比較を必要な箇所だけに限定した。上の表はこの修正後の再測定値。短い例の追加測定前は53組合計で0.984倍、1.05倍超は9組だった。反復回数で超過する入力の顔ぶれが変わるため、短い入力での比だけから原因を断定できない。

## 通常例の全測定

同じディレクトリの入力は先頭だけにディレクトリ名を記した。Word 系は依存ファイルをまとめ、最後のファイル名で示す。

| 入力 | main 秒 | main MiB | 変更後 秒 | 変更後 MiB | 時間比 |
|---|---:|---:|---:|---:|---:|
| Compiler | 0.0297 | 9.3 | 0.0295 | 9.4 | 0.992 |
| Count | 0.0201 | 7.6 | 0.0217 | 7.8 | 1.084 |
| Deep | 0.0878 | 10.9 | 0.0914 | 11.0 | 1.041 |
| Desk | 0.0118 | 7.4 | 0.0116 | 7.6 | 0.987 |
| Generic | 0.0154 | 7.5 | 0.0152 | 7.5 | 0.990 |
| Guarded | 0.0114 | 7.3 | 0.0122 | 7.4 | 1.067 |
| Handler | 0.0127 | 7.3 | 0.0121 | 7.4 | 0.955 |
| History | 0.0269 | 8.0 | 0.0270 | 8.0 | 1.005 |
| Indexed | 0.0272 | 7.9 | 0.0272 | 8.0 | 0.997 |
| Large | 0.0299 | 8.2 | 0.0311 | 8.4 | 1.041 |
| Laws | 0.1113 | 12.0 | 0.1109 | 12.1 | 0.996 |
| Lex | 0.0124 | 7.5 | 0.0126 | 7.7 | 1.019 |
| LinearMerge | 0.0127 | 7.6 | 0.0125 | 7.7 | 0.983 |
| Local | 0.0170 | 7.6 | 0.0157 | 7.7 | 0.927 |
| Nest | 0.2912 | 13.0 | 0.2940 | 13.1 | 1.010 |
| Pairs | 0.0880 | 10.3 | 0.0904 | 10.4 | 1.027 |
| Reach | 0.0135 | 7.5 | 0.0133 | 7.5 | 0.982 |
| Shelf | 0.0783 | 12.5 | 0.0799 | 12.5 | 1.021 |
| Switch | 0.0125 | 7.6 | 0.0124 | 7.7 | 0.997 |
| Traversal | 0.0141 | 7.8 | 0.0149 | 7.9 | 1.053 |
| Words | 0.0162 | 7.7 | 0.0150 | 7.8 | 0.925 |
| Data/Bits | 0.0105 | 7.4 | 0.0104 | 7.5 | 0.993 |
| Data/List | 0.0133 | 7.6 | 0.0135 | 7.7 | 1.014 |
| Data/Nat | 0.0115 | 7.6 | 0.0117 | 7.7 | 1.016 |
| Data/Spine | 0.0102 | 7.4 | 0.0106 | 7.5 | 1.040 |
| Data/Tree | 0.0144 | 7.6 | 0.0142 | 7.7 | 0.988 |
| Bounded/Spec Line History Client | 0.1777 | 16.0 | 0.1796 | 16.1 | 1.011 |
| Bounded/Spec Halves History Client | 0.2777 | 19.2 | 0.2701 | 19.3 | 0.973 |
| Bounded/Spec Rotation Proof History Client | 0.4089 | 25.3 | 0.4089 | 25.3 | 1.000 |
| Box/Spec Twice Client | 0.0181 | 7.7 | 0.0202 | 7.8 | 1.115 |
| Codegen/Spec Direct Proof | 22.3736 | 1460.2 | 23.1372 | 1451.8 | 1.034 |
| Format/Spec Direct | 0.0177 | 7.7 | 0.0178 | 7.8 | 1.004 |
| Format/Spec Draft | 0.0151 | 7.3 | 0.0148 | 7.4 | 0.981 |
| Format/Spec Rebuild | 0.0185 | 7.7 | 0.0186 | 7.8 | 1.004 |
| Frame/Spec Direct | 0.0238 | 8.4 | 0.0241 | 8.5 | 1.013 |
| Frame/Spec Routed | 0.0345 | 9.1 | 0.0342 | 9.2 | 0.993 |
| Lexer/Spec Direct Proof | 1.5343 | 110.8 | 1.5972 | 110.0 | 1.041 |
| Loans/Spec Shelf Promises Client | 0.2421 | 22.5 | 0.2429 | 22.4 | 1.003 |
| Loans/Spec Slips Promises Client | 0.4908 | 37.6 | 0.4960 | 36.3 | 1.011 |
| Machine/Spec Counter | 0.0213 | 7.8 | 0.0219 | 8.0 | 1.025 |
| Policy/Spec High | 0.0226 | 7.8 | 0.0239 | 7.9 | 1.057 |
| Policy/Spec Low | 0.0223 | 7.9 | 0.0225 | 7.9 | 1.009 |
| Policy/Spec Recent | 0.0240 | 8.0 | 0.0252 | 8.0 | 1.051 |
| Queue/Spec Chain Client | 0.0170 | 7.5 | 0.0165 | 7.6 | 0.969 |
| Queue/Spec Tagged Client | 0.0188 | 7.8 | 0.0199 | 7.9 | 1.057 |
| Sort/Spec Direct Order | 0.1046 | 13.2 | 0.1049 | 13.2 | 1.003 |
| Parser/Grammar Action Sets Lookahead Spec Brackets Descent DescentProof | 13.1888 | 755.7 | 11.9602 | 706.5 | 0.907 |
| Parser/Grammar Action Sets Lookahead Spec Yuta YutaSets Syntax YutaAction Machine MachineProof | 37.2496 | 862.4 | 36.4908 | 808.2 | 0.980 |
| Queue/Move (exchange) | 0.0481 | 8.3 | 0.0497 | 8.4 | 1.035 |
| Copy/Limits | 0.2166 | 12.1 | 0.1922 | 12.2 | 0.887 |
| Copy/Safe | 2.0348 | 100.4 | 2.0708 | 99.6 | 1.018 |
| Tool/Wc | 1.9335 | 100.3 | 1.7585 | 90.2 | 0.910 |
| Tool/Grep | 1.1470 | 100.2 | 1.1546 | 100.2 | 1.007 |
| 合計／最大 | 82.6813 | 1460.2 | 81.3838 | 1451.8 | 0.984 |

## 遅い例の全測定

| 入力 | main 秒 | main MiB | 変更後 秒 | 変更後 MiB | 時間比 |
|---|---:|---:|---:|---:|---:|
| abstract | 0.0128 | 7.2 | 0.0143 | 7.3 | 1.115 |
| borrowed | 0.0114 | 7.5 | 0.0114 | 7.6 | 0.998 |
| both | 0.0105 | 7.4 | 0.0103 | 7.5 | 0.976 |
| erased | 0.0091 | 7.3 | 0.0096 | 7.5 | 1.050 |
| erasedC | 0.0096 | 7.3 | 0.0113 | 7.5 | 1.173 |
| head | 0.0108 | 7.2 | 0.0096 | 7.3 | 0.892 |
| indexEvidence | 0.0092 | 7.0 | 0.0081 | 7.1 | 0.882 |
| inputs/a1 | 4.2020 | 219.7 | 3.9266 | 219.7 | 0.934 |
| inputs/a2 | rss | 1531.5 | rss | 1538.1 | — |
| inputs/hidden | 0.0171 | 7.6 | 0.0132 | 7.7 | 0.773 |
| inputs/rewrite_typed | 0.0104 | 7.1 | 0.0121 | 7.2 | 1.156 |
| inputs/rewrite_var | rss | 1538.9 | rss | 1526.9 | — |
| inputs/two_names | rss | 1543.8 | rss | 1530.3 | — |
| inputs/u1 | 7.9573 | 289.8 | 8.0209 | 289.8 | 1.008 |
| inputs/u2 | rss/time | 1528.6 | rss | 1531.3 | — |
| linear | 0.0100 | 6.5 | 0.0111 | 6.7 | 1.113 |
| naming | 0.0118 | 6.8 | 0.0163 | 6.9 | 1.376 |
| namingC | 0.0125 | 6.8 | 0.0120 | 7.0 | 0.963 |
| once | 0.0133 | 6.6 | 0.0114 | 6.7 | 0.857 |
| short | 0.0105 | 7.0 | 0.0116 | 7.1 | 1.107 |
| state | 0.0138 | 7.2 | 0.0139 | 7.3 | 1.006 |
| tree | 1.4166 | 105.3 | 0.0112 | 7.2 | 0.008 |
| unused | 0.0105 | 6.6 | 0.0085 | 6.7 | 0.808 |
| unusedIndex | 0.0095 | 7.0 | 0.0077 | 7.1 | 0.809 |
| visible | 0.0081 | 7.3 | 0.0094 | 7.4 | 1.168 |
| tree40 | rss | 1537.1 | 0.0120 | 7.3 | — |
| head40 | 0.0126 | 7.3 | 0.0113 | 7.4 | 0.897 |
| growth | rss | 1530.7 | time | 857.3 | — |
