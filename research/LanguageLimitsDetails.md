# 反例の再現と比較の内訳

[判定表と次の実装](LanguageLimitsResult.md)

## 等式の順番と表の試作

リポジトリ直下で実行。`run.py` は版の選択、直列化、時間・メモリ制限と `LEAN_NUM_THREADS=2` を含む。

```sh
d=research/scripts/language-limits
for v in WB MN L4; do for x in a b; do python3 -B $d/run.py $v $d/more/order-$x.yuta; done; done
LEAN_NUM_THREADS=2 python3 /private/tmp/claude-501/s/328529050281/scratchpad/runs/turn.py python3 -B $d/probe.py
```

## 費用と再帰

- **L3** [cost.py](scripts/language-limits/cost.py) の `source(n)` は `W(i:N){K(index n:N):W(n);}`、引数 `w0,…:W(Z)` を順に `match w0 { K(_) => …; }` で開き、末尾だけ `refl` を `N` として拒否させる。`Terms:1431–33` の衝突限定の試行も全要求も同じ失敗する残りを読み、葉は少なくとも 2ⁿ。`.stop` でも起こる。`given` の失敗診断の再試行とは別。`python3 -B $d/cost.py` の深さ10/12/14/16は0.09/0.71/4.05秒/8秒打切り。16段の `W(a)` と末尾 `Z` は各0.04秒未満。**[成功例](scripts/language-limits/more/retry.yuta)も同じ**。`python3 -B $d/positive.py` は最内で全段の `let rᵢ:W(Z)=K(kᵢ)` を要求し、10/12/14段とも `checked` で0.09/0.59/3.44秒。`refine` 自体の循環は未発見。`later` は一巡し `given=[]` で再検査、`constraints` では変数を解いてから待ち列を戻す。正規化後の項サイズの単調減少は仮定しない。
- **L5** 無条件なら [unused](scripts/language-limits/more/unused.yuta) が反例。`N` 上で `Z ⇒ Z, S(k) ⇒ f(k,r)`、`r:R` は資源。再帰結果が `N` または何度も呼べる関数なら `shareShape` が真で `locked` は空（`Terms:541,759`、`UK2/Binder:14`）。`runsLocked` は偽でも核で `r` の未使用を拒否。この拒否は必要。待機が必要なのに見落とす例は未発見。`../LM/research/Limits2/r1.yuta` の到達不能な再帰を消した関数との `refl` は L4 で通る。
- **L6** `Terms:1842–51` は `bits` の立った子への結果に等式を適用できた時だけ `site` を作る。`stress.py` は子の添字3通り、呼び先6通り（子、親、再構築、定数、別引数、子の別名）、使用回数2通りを組み合わせる。36件中、添字が合う直接の子4件だけが通り全て `S(Z)`。別名は余分に拒否。`S` が再使用欄なら `once` の子から作った結果を渡せず、`S(once N)` にすると通る。`ix.txt` の深い呼出しと主語についての法則は別途動機が必要。
- **再帰設計 §5** 主張1(d) の文面には [mutual](scripts/language-limits/more/mutual.yuta)。`type R { E; }` の2関数が後ろの `E` 行だけで互いを呼び、全版 `checked`。さらに (b) の [dead-deep](scripts/language-limits/more/dead-deep.yuta) は L4 のみ受理。`C(C(x))` の再帰は前の `C(k)` が覆い、深さ0/1/2/4の結果は深さ0/0/1/3。切替前に到達する呼び出しを確定する。2 は [grow](scripts/language-limits/more/grow.yuta) の `A → (A,A) → …` をそのまま列挙すれば無限。閉じた値ごとの減少と静的な実例集合の有限性は別で、`endlessCalls` 相当の先行判定を残す。3–5 の新方式は未実装で未確認。

```sh
python3 -B $d/run.py L4 run $d/more/dead-deep.yuta -- f 'C(C(E))'
for x in unused mutual grow; do python3 -B $d/run.py L4 $d/more/$x.yuta; done
```

**L7 との切り分け**。[fill](scripts/language-limits/more/fill.yuta) は穴を埋めると `T → F[T] → T` に戻る。中間に1〜8型を挟む `stress.py` の環の長さ、宣言順、欄数、入口を変えた32件のうち、`F` に直結する型を `leaf` の引数にすると16件 `S(S(Z))`、離れた型からは16件で型不一致。[FillProbe](LanguageLimitsFillProbe.lean) で L4 の `groupOf` は2型を同じ組に入れ、埋めてから `checkAll` すると成功。同じ環境に `beside rest` で穴が開いた時の検査結果を渡すと `T` と `Q.T` の型不一致。短縮例は MN が受理、WB は4秒で打切り。`id` を外し `f(t) { t }` にすると L4 でも通る。`since` による省略が原因とは言えない。`Link.checkFillers` と `Take.takeFn` で再利用前に族の単位が保たれたかを確認する候補（§8.2）。この試験は変換段階まで。

```sh
python3 -B $d/run.py L4 $d/more/fill.yuta
LEAN_NUM_THREADS=2 python3 /private/tmp/claude-501/s/328529050281/scratchpad/runs/turn.py python3 -B $d/probe.py fill
```

## L1 の差分

基準 WB は `75d43d72` と `Yuta/`・`Tests/` に差なし。MN は `3636a847`。比較する入力は L4 側の同じ原文。`one_limits.py` と `one.py` は検査命令を捕捉し、旧期待値が違っても次へ進む。以下は終了値・出力の比較で、元のテストの全アサーション成功を意味しない。

- 現行 MN の受理は保存しない。[equality](scripts/language-limits/more/equality.yuta) は等式の `match` で MN だけ `checked`。逆に旧 `inject/absurd` や `-o` を含む入力は MN で落ちる。
- 構文を揃えても [index-value](scripts/language-limits/more/index-value.yuta) は MN だけ `(Z, K(_))`。WB と L4 は使用量違反。`K(k)` の型合わせで得る `S(a)=S(Z)` から MN は `a` を `Z` に具体化できる。`a` だけを返す対照は3版とも拒否。**実行できる代表を求める**必要があり、表にある任意の代表では足りない。

```sh
for v in WB MN L4; do
  python3 -B $d/run.py $v $d/more/equality.yuta
  python3 -B $d/run.py $v run $d/more/index-value.yuta -- f Z 'K(S(Z))'
done
```

`lake build yuta` 成功（358 jobs）。`python3 -B $d/corpus.py one_limits one cases examples` の終了値を集計（`totals.py` に標準出力を渡せる）。数は実行引数も含む呼出し数。右2列は各基準が成功し L4 が拒否した数。

|入力|計|WB成功|MN成功|L4成功|WB→拒否|MN→拒否|
|---|---:|---:|---:|---:|---:|---:|
|one_limits|441|211|233|232|0|22|
|one|276|122|108|124|0|0|
|cases（106例＋実行9）|115|34|66|49|0|22|
|Examples（全99ファイル）|55|50|39|51|0|0|
|計（重複あり）|887|417|446|456|0|44|

`cases/g.txt` の pattern 260, 600 は全版、data chain 190 と params generic nonreg only fn は WB のみ25秒で打切り。

Examples の Parser 4組は25秒上限で WB 4、MN 1、L4 3回打切り。`one.py` の同じ4命令は120秒上限で全て WB/L4 成功、MN は旧 `absurd` で拒否。`cases` の MN→拒否は22件とも `eqm.txt`。

全4組で WB と L4 の共通成功の出力差は0。MN とは実行時の添字表示 `_` が5件、`compare` の文面が9件異なる。`one_limits` の WB で時間・メモリ・異常終了が各2件あり、これらを拒否には数えない。MN→拒否22件は旧予約名 `inject/absurd` と部品間の `use`。

`python3 -B $d/stress.py` は `K(k)` の型合わせで `k=S(b)` を必要とし、単射から残る `a=b` を後の動機に持ち込む組合せを含む。`let`、`rewrite`、同じ主語の再分岐、`as`、`once`、`refl` の128件中、WB 成功50件の合否・出力差0。MN 成功80件のうち L4 拒否24件。

`python3 -B $d/sweep.py` は LM の `generate, waiting, usage, rec`（列挙式）736件、そこから入れ子を無作為合成512件（種438）、MN `Right/recorded_search.py` の256対（種0x5B02）。検査1,760件と実行600件で WB 成功859、MN 成功1,403、L4 成功950。WB からの拒否・共通成功の出力差0、MN からの拒否541（検査278）。再帰の期待値との不一致0。冒頭の合計は固定887＋`stress` の枝128＋`sweep` 2,360回。証明や全入力の保証ではない。

|MN のみ成功する追加の縮小例|再現と出力|
|---|---|
|[inside-fn](scripts/language-limits/more/inside-fn.yuta) 関数内の分岐に依存する照合|`python3 -B $d/run.py MN run $d/more/inside-fn.yuta -- test` → `Z`。WB/L4 は `a match ... inside fn(...) cannot be compared`|
|[mut-deep](scripts/language-limits/more/mut-deep.yuta) 資源を返す相互再帰|`python3 -B $d/run.py MN run $d/more/mut-deep.yuta -- f 'S(S(Z))'` → `E`。WB/L4 は使用量違反。L4 `Terms:781–806` では `course` に進み `runsLocked` を呼ばない。L5 の前提外で、§8.1 の結果を番号で選ぶ対象|
