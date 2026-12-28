|項目|判定|
|---|---|
|受理・答え・表示|完了した1,366組で終了値・標準出力・標準エラーの差は0件|
|Examples|99ファイル53組一致。52成功、Format/Draft のみ拒否|
|受理定理・公理|5件の型と公理が一致。共有の12定理も指定範囲内|
|速度|片側だけが深い木で遅延あり。768段で1.125倍|
|メモリ|12,288段で最大RSSが約11 MiB増加。連続呼び出しで共有版だけが増え続ける兆候なし|
|比較不能|40段の完全二分木は main がメモリ上限到達、共有版は受理|

**main への取り込みに賛成。** 指定の互換性を破る反例は見つからなかった。枝分かれが深くても重複の少ない入力では時間とメモリが増える。速度が常に改善するとは言えない。以下は有限の試験で、全入力の表示一致の証明ではない。

基準は ../MN の 3636a847、対象は SHR の 1fd7069f。両作業場所の実行ファイルを直接使用した。

## 差分試験

|操作|両方0|両方1|不一致|
|---|---:|---:|---:|
|check|467|469|0|
|run|258|3|0|
|fill|27|7|0|
|compare|36|16|0|
|exchange|13|70|0|
|計|801|565|0|

1組は同じ引数と入力を各版で1回ずつ走らせたもの。反復測定を含む。終了値1でも診断文、位置、名前、改行まで照合した。

- Examples 53組、Tests/one_limits.py の446組、Tests/search.py の244組。後者は固定例、生成した証明の再検査、乱数種0〜11の3操作を含む。穴の名前の衝突、異なる版で同名の宣言、移行中の状態の欠落も試した。
- research/scripts/meaning-reread/recorded_search.py の pair を種 0x5B02 で48回使用。分岐、同名変数、到達しない枝、捕捉を変えた96本を検査・実行し、さらに run1(f) を run1(h) に変えて96本すべて拒否。計288組。
- Examples 直下の21本を各6回、種12345でトークン置換。126組中109組拒否。Queue/Move の @2 を1か所ずつ削除、@1、@3 に変えた39組はすべて拒否。
- 残りは stress 101組、batch 30組、deep 6組、slow 33組。

## 方法

Yuta/Surface/Main.lean の check はファイルを直接渡す。先頭に文字通り check を置くとファイル名として扱われ、通常の52組が両版とも終了値1になることも別に確認した。これは有効な検査件数から除く。

review/diff.py は bench.py の入力一覧と資源監視を再利用し、過去の測定結果は読まない。終了値と改行を含む標準出力・標準エラーを別々に照合する。1回150秒、RSS 22億バイト、10 ms ごとの監視。打ち切りとシグナルは一致に含めない。

## Lean の照合

両版の既存 olean を別プロセスで読み、完全修飾名と暗黙引数を表示した #check と #print axioms の出力を比較した。Surface.accepted、Surface.Reread.acceptedWith、Surface.Reread.acceptedSingle、OneContext.push_iff、OneContext.termR で一致。UK2.Shared の12定理も含め、公理は propext、Classical.choice、Quot.sound のみ。Yuta と Tests の追加行に axiom、sorry、admit、unsafe、native_decide、implemented_by、extern は見つからない。

## 共有を狙った試験

review/stress.py の101比較が一致。10〜13段の二分木では葉を x から y や Z に変えた。同じ形をラムダに入れ、外側の a、b と仮引数 c を入れ替えると a だけが通った。線形型 R の10、12、24段では1回使えば通り、0回と2回は拒否。1、8、32、96個の関数を順に定義し、末尾で別の関数と先頭の関数を同一視する誤った法則はすべて拒否した。

review/Depth.lean では同じ項をラムダと split の外と内で共有し、変数番号0〜5、除外リスト4種で waitingCalls と従来の右畳み込みの結果を順序込みで比較した。ずらし、置換、計算上限8種の正規化も一致。Tests/Sharing.lean の #guard も成功。

表は memo のアドレスだけで再利用を決めず、評価では残り回数・環境・項、読み戻しでは残り回数・深さ・値も照合する。value は空の表から始まり、Walk の表は文脈ごとに作り直す。使用量は live の真偽別に保存し、辺ごとに加算する。一方、Terms.lean の waitingCalls で新しい merge が旧処理と同じ順序を返すことまでは、正規化の normal_eq からは導けない。このため実際に順序も比較した。

## 遅くなる入力とメモリ

Darwin の wait4 による user + system 秒と最大RSS（MiB）。反復時は版の順を交替し各列の中央値を載せた。Examples は各1回で CPU 合計88.462秒と88.821秒。並行作業のあるMac上での測定で、小差は安定しない。

|入力|回数/版|main 秒|共有 秒|main MiB|共有 MiB|
|---|---:|---:|---:|---:|---:|
|片側768段|11|0.06044|0.06802|8.58|9.45|
|片側1,536段|11|0.19158|0.20221|10.30|11.70|
|片側12,288段|1|10.284|11.331|32.78|43.41|
|片側20段の関数96個|3|0.06769|0.08970|9.67|9.86|
|経路ごとに葉が異なる木14段|3|6.706|6.571|707.36|125.86|
|32段を128回 run|5|0.0273|0.0280|7.06|7.27|
|同1,024回|5|0.1489|0.1682|7.22|7.39|
|同4,096回|5|0.5670|0.5815|7.59|7.78|

遅延を再現するソースをデータ型1つ、関数1つまで絞った。次の生成式で x を左にだけ伸ばす。各段で部分木の高さが違い、共有で省ける仕事が少ない。large の分岐判定はこの形でも表を使うため、表の費用が残ると考えられる。192段は初回5回で1.55倍、再測定11回で0.947倍と逆転したため、遅延の境界は主張しない。

```python
n = 768
print('Library L { data T { Z; P(T,T); } fn f(x:T):T { '+'P('*n+'x'+',Z)'*n+' } }')
```

下の slow.py がこの形を生成して両版を実行する。batch.py は同一プロセス内で Z と P(Z,Z) を交互に入力する。CLI は標準入力を一括で読み、両版とも入力数に応じて少し増えた。RSS の差は0.17〜0.21 MiB。測った範囲で古い表の蓄積を示す差はなく、長期のリークやメモリ上限を保証する試験ではない。

別枠の Tests/one_limits.py の40段は15秒・4億バイトで打ち切る設定。main は RSS 412,319,744 バイトで停止、共有版は 7,667,712 バイトで終了値0、標準出力 checked。main の合否は不明。

## 再現と未実施範囲

SHR 直下で以下を順に実行する。既存の bench.py の Darwin 用監視を使う。監査は指定の turn.py で待機後、各 Lean に120秒・22億バイト。ビルドと試験には作業場所に既存の .work/limit.py を使った。

```sh
mkdir -p .work/review
export TMPDIR="$PWD/.work" LEAN_NUM_THREADS=2 PYTHONDONTWRITEBYTECODE=1
r=research/scripts/language-speed/review
turn=/private/tmp/claude-501/s/328529050281/scratchpad/runs/turn.py
python3 "$turn" python3 .work/limit.py 300 2400 lake build yuta
python3 "$turn" python3 "$r/audit.py"
python3 "$turn" python3 .work/limit.py 240 2200 python3 Tests/run.py OneReread.lean
python3 "$r/diff.py" > .work/review/ex
for t in cases stress batch deep slow tree; do
  python3 "$r/$t.py" > ".work/review/$t" || break
done
python3 "$r/summary.py" .work/review/{ex,cases,stress,batch,deep,slow}
cat .work/review/tree
```

lake build yuta は既存成果物を利用し553ジョブ成功。Tests/run.py は OneReread.lean のみ実行し成功。全24項目は回していない。次の23項目はランナーでは未実施。search.py と one_limits.py は上記の通り例を取り出して直列実行した。

- one-parser、codegen.py、source-meaning holes 4000、one-link long、search.py、conflict.py、OneLexer.lean、one.py
- source-meaning 4000、qualified 4000、outside.py、long.py、tools.py、spec_parts.py、pieces.py、one_limits.py
- SourceGaps.lean、OneGenerate.lean、lex_search.py、diagnostics.py、ecosystem.py、round-trip 20000、layers.py
