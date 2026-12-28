# similar の探索と証明

## 結論

両方の `similarTells` は元の主張のまま証明できた。通常のCLIで試した20本のうち、旧版が監視上限に達した4本と、1行修正で新たに上限に達した10本を含め、最終版は全て受理した。指定の試験も全て成功した。最大RSSは `time -l` の制限により `wait4` で別に測定した。

### 証明着手前の判断

定理の主張は変更しない。最初の1行修正だけでは、旧版が受理する同一ソースで資源消費が悪化した。
`compare.py` の `alias_chain(1, 199)` と `alias_chain(10, 37)` で再現した。
そこで、名前で絞った比較を先に行い、失敗時だけ元の部分比較を初期予算から試して、その両方が失敗した場合に正規化する方針を採る。

## 探索方法

複製の HEAD（`924c9ea`）の Similar を旧版、作業開始時の1行修正入りを条件版とした。
`git show` で取り出した旧版と、条件版の実行に必要な定義だけを、それぞれ `.lake/sim` 以下で Lean → C → オブジェクトにした。
両者とも同じ Lake のリンク入力の Similar だけを差し替えた。作業ツリーの入れ替えはしていない。
macOS では `ulimit -v` が設定できなかったので、子プロセスの `proc_pid_rusage` を約2 msごとに調べ、常駐量と物理フットプリントの大きい方が512 MiB以上になれば停止した。
これは4 GBより手前での打ち切りで、OSによるメモリ不足や無限ループを観測したわけではない。以下の数は試行数であり、異なる原因の数ではない。

### 通常の CLI

`python3 research/scripts/language-similar/compare.py 旧実行ファイル 条件版実行ファイル` で同じ入力を順次検査した。

|入力（計11本）|旧版|条件版|
|---|---|---|
|Word + cases の1、3、4、5|4本とも監視上限|全て受理|
|Word + cases の2、6|受理|受理|
|別名1段 × 198回、10段 × 36回|受理|受理|
|別名1段 × 199回、10段 × 37回|受理（約7 MB）|2本とも監視上限|
|同じ組を返す f, g と入れ子の match|受理|受理|

最小の別名段数の例は次の形。べき記号は同じ関数の入れ子を表す略記で、実際の構文は `compare.py` が生成する。

```text
Library Main {
  data T { Leaf; Node(T, T); }
  fn dup(x: T): T { Node(x, x) }
  fn a0(k: T -> T): T -> T { k }
  fn test(k: T -> T, x: T): T {
    let (h, b) = (a0(k), Leaf);
    Node(dup^24(x), h^199(x))
  }
}
```

組を開くときに再読側は `settle` して h に k を入れる。カーネル側は `a0(k)` を残す。
`a0(k)(u)` と `k(v)` を部分で比べれば、関数の比較と引数の比較は同じ深さから始まる。
先に a0 を開くと、引数へ降りる前にもう1段使う。深さ400に達すると、無関係な第1フィールドも再計算され、完全に書き出した木は葉だけで 2^24 個になる。
直前の198回ならどちらも通った。別名を10段つなぐと同様の境目が36回と37回の間に来る。

### 翻訳を入れ替えた再読

`Reread.lean` は Tests/SourceGaps と同様、検査済みの翻訳に意味の同じ別ソースを与える。
`f(x) = g(x) = Node(x,x)` とし、翻訳の `f^n(x)` とソースの `g^n(x)` を照合した。
8、10、16回は両版とも成功。24回は旧版が約4.9 MBで成功し、条件版は512 MiBで打ち切った。
これは通常の CLI で同一ソースを読んだ上の2例とは別の試験。
旧版なら関数同士と引数同士を一度ずつ比較できる。条件版は両定義を開いてから2つの子で同じ仕事を繰り返す。
直接比較の費用はここでは旧版 3n、条件版 3(2^n−1) 歩。8回で24対765歩、9回で条件版が1,000歩を使い切り、13回では20,000歩も使い切る。

### 無作為探索と境界

`Search.lean source` で Tests.SourceSearch の program（種0〜999）と parts（種1000〜1199）を生成した。
両版とも1,200本を build でき、Reread.everything が成功した。差は0本。
別に `Search.lean` で種0〜1999の非循環な定義表と生の項の組を生成し、各組につき3回ずつ調べた。
型付けを要求しない構造試験であり、`false` をプログラムの拒否として数えていない。

|深さ、歩数|件数|両方 true|旧 true → 条件 false（残り0 / 残りあり）|旧 false → 条件 true|両方 false|
|---|---:|---:|---:|---:|---:|
|400、1,000|2,000|1,282|105 / 94|0|519|
|400、20,000|2,000|1,360|27 / 247|0|366|
|境界から抽選|2,000|282|21 / 15|0|1,682|

抽選は深さ 0,1,2,3,8,399,400,401 と歩数 0,1,2,3,9,999,1000,1001,19999,20000,20001。
差の509試行は複製する同一定義の別名154件と、関数の別名を重ねた適用355件。
他の3群（各400組）は、λ・組・構成子・変数を頭に持つ適用、異なる名前で止まる split と elim の入れ子、片側が変数や未定義名である適用。
`none == none` は部分比較を許すだけで、頭がないことから等しいとは判定しない。
`none` と `some` の場合や、`some` でも定義がない場合は、開ける側だけを開ける。両側とも開けず、部分比較も成功しなければ不明のまま。

固定の直接比較も複製12件、別名21件。別名200回は深さ400で旧版が400歩を残して成功、条件版が600歩を残して失敗した。
`computeAt` では恒等関数の適用を 1,8,24,399,400 回重ね、燃料 n は失敗、n+1 と実際の上限 2^40 は成功した（15件）。
実際の上限ぎりぎりの深さは試していない。正規形の大きさは燃料で制限されない。

## 方針の選択

部分の一致から全体の一致を言う方法と、定義を開いて一致を言う方法は、どちらも独立に十分条件になる。
同じ名前かどうかは探索順の選択に使えるが、探索を打ち切る理由としては弱い。
新しい側を先に開くのは既に条件版の動作で、上記の反例が残る。定義の字面が同じ場合に限る方法では関数の別名が残る。
歩数の増加だけでは深さに効かず、深さの増加だけでは複製に効かない。
そこで比較全体の入口で一度だけ別の探索を許す。再帰の各節で予算を戻すと試行数が枝ごとに増えるので避ける。
各探索に元の深さと歩数を渡す。先の探索が失敗した場合の合計は最大2倍の tick になり、どちらも失敗すれば従来どおり正規化が必要。各 tick の時間やメモリまでは制限しない。

## 実装と証明の差分

- もとの再帰を `similarBy tryParts` とし、弱頭部への簡約後に `if tryParts a b then parts … else pure false` を使う。展開する名前の順序、深さの減らし方、`tick`、`compute` は変えていない。
- `similar` は `retry` で、最初に `fun x y => blocks x == blocks y`、失敗時のみ `fun _ _ => true` を選ぶ。入れ子の比較の中で再試行しない。返す残り歩数は最後に実行した探索のもの。
- `Tells.guard` は既存の `Tells.ite` と `Tells.pureFalse` から、任意の条件 c と命題 P について `Tells x P → Tells (if c then x else pure false) P` を導く。共通の帰納証明で `(congruent ih _ _).guard` を渡すだけでよい。条件が成立する理由は不要。
- `retry_true` は任意の初期歩数 s で `(retry x y s).1 = true ↔ (x s).1 = true ∨ (y s).1 = true` を示す。したがって、元の部分比較か条件版のいずれかが成功する組は、合成後も成功する。これは計算結果についての定理で、実行機のメモリや時間の保証ではない。
- `Tells.retry` はこの選言を消去する。`UK3.Names.similarTellsOf` は任意の探索条件について `similarByTells` を示し、両探索の証明を `.retry` で合わせる。Kernel では `Same`、Surface では `Agree` に適用する。

`import Yuta.Surface.Agreement` に続けて各名に `#print axioms` を実行した。

```text
'UK3.Names.Tells.guard' depends on axioms: [propext]
'UK3.Names.retry_true' depends on axioms: [propext]
'UK3.Names.Tells.retry' depends on axioms: [propext]
'UK3.Names.similarTells' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.similarTells' depends on axioms: [propext, Classical.choice, Quot.sound]
'UK3.Names.equalAgrees' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.equalSame' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 最終版のケース別測定

macOS arm64、Lean 4.37.1。`LEAN_NUM_THREADS=1` で `lake build Yuta yuta Tests` が成功（484 jobs）。
各行を `Library Main { use Word; … }` で囲み、`/usr/bin/time -l .lake/build/bin/yuta research/scripts/language-similar/Word.yuta Main.yuta` として一件ずつ実行した。
6件とも `checked`。この環境では `time` 自体が実時間の表示後に `sysctl kern.clockrate: Operation not permitted` で終了コード1になる（`/usr/bin/true` でも同じ）。
そのため次表の最大常駐メモリは同じコマンドの yuta を直接起動し直し、Python の `os.wait4` から取った `ru_maxrss`。その6件も全て終了コード0だった。各列は同じ入力での別の実行を含む。

|cases の順|本体|time の real（秒）|再測定の実時間（秒）|再測定の最大 RSS（バイト）|
|---:|---|---:|---:|---:|
|1|`mul(x, x)`|0.07|0.0763|8,978,432|
|2|`mul(x, y)`|0.07|0.0742|8,962,048|
|3|`mulU64(0, x, x)`|0.07|0.0713|8,978,432|
|4|`mulU64(x, x, a)`|0.07|0.0709|8,962,048|
|5|`mul(add(x, y), sub(x, y))`|0.07|0.0747|8,978,432|
|6|`sub(mul(x, x), mul(y, y))`|0.08|0.0799|8,978,432|

`python3 research/scripts/language-similar/compare.py .lake/build/bin/yuta` でも11本全てが成功した。回帰した2本の監視中の最大値はそれぞれ7,520,256、7,454,720バイトだった。

## 最終版での再検査

- 探索中には、上の11本に加え、別名の（段数、適用回数）を (1,200), (1,201), (4,90), (10,38), (10,39), (10,40), (15,30), (20,20) とした8本でも旧版が通り、条件版が監視上限に達した。小さい対照例 `alias_chain(1, 1, 1)` は両版で成功。重複を除く通常のCLI計20本で、旧版だけが上限に達したものが4本、条件版だけが上限に達したものが10本（同じ原因の変形）、最終版は全20本受理。
- 翻訳を入れ替えた再読も4本全て成功。24回の監視値は7,094,272バイト。
- 無作為ソース1,200本も全て成功。生の項の6,000試行と固定33試行で、最終コードの `similarBy` に2通りの条件を与えた結果を、別々にリンクして先に保存した旧版・条件版の結果と照合した。真偽と残り歩数が各版とも全件一致。合成した `similar` が旧版の成功を失った例は0件。
- 追加の境界試験では、99個の β 簡約とそれを包む節で100歩を使う項を組み、必要歩数を1,000と20,000に合わせた。それぞれ1歩不足で失敗、ちょうどで残り0の成功、1歩多いと残り1の成功（6件）。
- 複製9回の組で、名前で比べたあとに正規化する判定を `computeAt` で模擬した。燃料9,10で正規化は失敗、11,12,2^40では成功。条件版では前2件が失敗になり、最終版は5件とも名前の比較で成功する。本番の燃料は変更していない。

### 実行した試験

|試験|結果|
|---|---|
|`lake build Yuta yuta Tests`|成功。新設した `Tests.Similar` の7つの `#guard` を含む|
|`python3 Tests/one.py`、`python3 Tests/one_limits.py`|両方成功|
|`python3 Tests/codegen.py`|成功。誤った生成器4件と正しい生成器を検査|
|`python3 Tests/layers.py`|成功。Lean 403ファイル、240ページのリンク|
|`lean --run Tests/SourceGaps.lean`|全て期待どおり。検出対象外の例も含む|
|`lean --run Tests/OneReread.lean`|21組、検出1,727件、影響なし42件、見逃し0件|
|`lake build source-meaning` と `.lake/build/bin/source-meaning 4000`|成功。既存例1,680呼び出し、法則609件、テスト側で18件スキップ。無作為4,000本を受理、305,456呼び出しと1,236等式に差なし。lex 4,000本を受理、80,240呼び出しに差なし、再読での指摘0件|

Lean を直接呼ぶときは `LEAN_PATH="$PWD/.lake/build/lib/lean"` を設定した。
次のコマンドで最終版から探索を再実行できる。実測では探索用の Lean ファイルを C に出力し、既存の実行ファイルの main を入れ替えて逐次実行した。

```sh
export LEAN_NUM_THREADS=1
export LEAN_PATH="$PWD/.lake/build/lib/lean"
python3 research/scripts/language-similar/compare.py .lake/build/bin/yuta
lean --run research/LanguageSimilarSearch.lean source
lean --run research/LanguageSimilarSearch.lean
lean --run research/LanguageSimilarReread.lean 24
```

`Search.lean` の通常の比較行は、識別子、深さ、予算、その後に最終版・旧版・条件版の順で真偽と残り歩数を出す。
`fallback` 行は燃料、正規化の一致、条件版と正規化の論理和、最終版と正規化の論理和。`compute` 行は恒等関数の試験。
`compare.py` は macOS 用で、複数の実行ファイルを渡すと左から順に検査し、最後の版の全件成功を要求する。

## 変更ファイルと残る点

- `Yuta/Kernel/UK3/Similar.lean`（比較と共通補題、カーネルの証明）
- `Yuta/Surface/Agreement.lean`（再読の証明）
- `Tests/Similar.lean`（回帰試験）
- `research/scripts/language-similar/compare.py`（監視付きのCLI比較とソース生成）
- `research/LanguageSimilarSearch.lean`（無作為探索と境界試験）
- `research/LanguageSimilarReread.lean`（別名で書いたソースの照合）
- `research/LanguageSimilarResult.md`（本報告）

指定の試験で未実行のものはない。`time -l` のメモリ欄だけは上記の理由で別計測とした。
監視上限を超えた版をメモリ枯渇まで走らせる試験、実燃料2^40の限界まで深くする試験、README 記載の別ブランチでの試験はしていない。
両方の探索が失敗した場合や、1回の簡約自体が巨大になる場合もある。一般のプログラムの検査時間や使用メモリに上限を証明したわけではない。
