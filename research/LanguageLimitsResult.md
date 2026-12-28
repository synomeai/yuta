# 残っている制限の調査

|HANDOFF §7|判定|根拠|
|---|---|---|
|L1 保存|WB は反例未発見、MN は反例あり|WB 成功1,326回は全て L4 でも同じ出力。MN 成功1,929回中 L4 拒否609回（重複込み）|
|L2 意味|未確認|閉じた実行の比較に限定|
|L3 停止・費用|費用に反例あり|固定添字の入れ子で成功例も指数的。非停止は未発見|
|L4 順序|反例あり|添字2列、構成子1個で合否逆転|
|L5 再帰|無条件なら反例あり|別の使用量違反は残る。到達不能行の削除による値の差は未発見|
|L6 固定添字|反例未発見|子の出所は別に検査|
|L7 型の数え上げ|反例未発見|検査済みの部品を再利用すると別の拒否あり|

## 次の実装

**L4 の一括取り込みは見送る。MN 上で、枝ごとに根拠付きの合同閉包を持ち、使う等式と動機を先に決める。** 同じアルゴリズムで変換と照合が原文から独立に表を作る。既存の計算で足りるときは元の項を保つ。必要な等式は枝の型合わせで集め、子の失敗で親の全候補を再変換しない。代表の一括代入には使用回数や開いた項の `refl` を失う危険がある。次に、到達する呼び出しに限って再帰の番号を決める。

## L4 の反例と表の試作

[order-a](scripts/language-limits/more/order-a.yuta) は `K(p:N -> N):W(p(Z),p(p(Z)))`、[order-b](scripts/language-limits/more/order-b.yuta) はその逆。主語はともに `W(Z,Z)`、枝で `let h:p(p(Z)) == Z = refl; Z`。L4 は順に `checked` と `the two sides differ: p(p(Z)) / Z`、WB・MN は両方拒否。B では `p(Z) → Z` が先に内側に当たり、残った `p(Z)` に `p(p(Z)) → Z` は当たらない。列が1本なら交換できない。

[LanguageLimitsGroundProbe.lean](LanguageLimitsGroundProbe.lean) で MN の `Ground.solve` を直接呼び6項目とも true。両順で同値、外の等式による `Q` の合同、子の添字の可否、循環を確認。反対に組の射影は出ず、`a=b,a=k` の順で代表名は変わる。`EquationStep.lean:212 solveIff` は成功時の閉じた解釈について `Holds θ table ↔ Holds θ fs`。代表の一致、変換に使える型付き証拠、計算を含む完全性は含まない。


## 表で統一する範囲

- `Scope.given` の逐次書換え、`constraints all` の二系統、`refine` の向き選択、各枝での `bindGiven` の付け直しを、**枝の名前・型・等式の根拠を持つ文脈**に集める。外の名前を固定し、新しい枝には添字と主語を同時に抽象した写像を渡す。構成子の戻り添字と元の添字、既出の仮定、値付き `let` を登録。型の依存順に文脈全体を運び、必要な合同・推移・単射の証拠を共有して、使った等式だけを動機の引数にする。照合には変換済みの答えを渡さない。
- 判定は同値類、出力は元の項か型付きの輸送。型と証明で使える事実、実行してよい値、線形の消費、構造的な部分の関係は別に保持する。`index` と実行変数が同じ類でも読み出しの許可は増えない。依存の循環・スコープ逸脱、証拠を作れない衝突、使用量違反は引き続き検査。`Ground` だけでは `g=λx.x, g(Z)=b` と β 簡約を合わせて `Z=b` は出ない（MN `research/LanguageEquationResult3.md`）。計算と表の反復を無制限にはしない。
- 固定添字も `Π j (x:F j). j=i → R` の要求とし、子の型で具体化した式を同じ表に問い合わせる。`S(k)=S(a), a=Z` なら `k=Z`、前者だけでは不可。`RecSite` は実在する子からだけ作る。主語を含む `R` には `x` 自体の輸送も要る。表だけで `course` が扱えるわけではない。

## 追加3例

|元の入力|次の形での見込みと実験|
|---|---|
|[nested-index](scripts/language-limits/more/nested-index.yuta) 全版拒否|**可**。`h:Q(add(a,b))` を外に固定し、`Π j (e:Even(j)). j=add(a,b) → Q(add(a,b))` を作る。各枝は `h` を返せる。既存の `indicesOf` は未分解の呼出しが初出だと要求を作らず、空の表では救えない|
|[as-equation](scripts/language-limits/more/as-equation.yuta) 全版拒否|**可**。`j,w:B(j)` で同時に一般化して `match w as e` を作り、`S(a),w` を渡す。`e` を使わない本例では証拠自体を省ける。異なる繊維のまま等式を作らない|
|[move](scripts/language-limits/more/move.yuta) の `S@2.Zero(I@2.X)`|**合同閉包のみでは不可**。MN `Reader:270,1009` の `makerOf` は短名で先頭の族を選んでから欄を試す。解決済みの版・モジュール・族・構成子を原文から再取得し、その族で検査する。`let q:D@2 = S@2.Zero(I@2.X); match q …` で MN は `exchangeable`|

リポジトリ直下で `d=research/scripts/language-limits` とする。`python3 -B $d/witness.py` が原例と型注釈付きの対照、`python3 -B $d/forms.py` が前2件の動機を補助法則にした試作（全版 `checked`）。処理系での自動生成は未実装。

```sh
d=research/scripts/language-limits
python3 -B $d/run.py MN exchange $d/more/old.yuta -- $d/more/version.yuta -- $d/more/move.yuta
# 1  Zero was not translated for these fields
```

## §8 と [拒否表](LanguageRefusalsResult.md)

|§8|分類|残る仕事|
|---|---|---|
|1 再帰|ウ、複数族はア|単一族の途中の場所・自分・相互・有限な実例を番号にする。異なる族の同時除去、添字付き相互、入れ子宣言は待つ|
|2 部品|エ、一部ア|穴への既存型の接続は射の設計。別検査した族に戻る同時除去はア。分割 Proof・Proof だけの use は MN で既に可|
|3 let|イ|値のある仮定と根拠を保持。再帰の別名には部分の由来も必要|
|4 run|エ|可視範囲・式を許すかは方針。旧フラグ C6 とは独立|
|5 上限|エ|Q11 の256は再分岐の深さ。名前比較1000には再試行あり。数1001で落ちる D3c は別|
|6 組|イ＋エ|閉じた組には射影と証拠の規則を追加。依存する第2成分は輸送。開いた型で等式を作れない T4 は別|
|7 型と空分岐|エ／イ|`../LM/research/Limits2/t2-size.yuta` は全版 `type Start expands without end`。未使用型引数の需要解析が要る。空分岐は同じ矛盾判定へ。MN の単純な `Fin(Z)` は既に可|

規約 C1–6（大小、定義位置の修飾、先頭0、旧矢印、区切り、旧フラグ）は全てエ。C1・C2 を緩めても参照先の誤選択は直らない。根拠なし N1（数表記の欄が一値）はエ。N2（再帰で未使用の `as`）は使用する証拠だけを動機に入れるイに含め、再帰入口にも適用する。実際に使う等式の型付けは残す。

HANDOFF の `e4.yuta` 自体は見つからない。対応する MN の `research/scripts/language-equation/Fuel.yuta` は旧 `run()` だけ `run` に直して MN で `Z`（`forms.py`）。循環を表で読める例であり、任意の照合失敗まで消えるわけではない。

## 比較と反例

[再現命令・版ごとの出力・集計の内訳](LanguageLimitsDetails.md)。WB は `75d43d72` 相当、MN は `3636a847`。固定887回（`one_limits`、`one`、`cases` 全106例、`Examples` 全99ファイル）、枝128回、生成2,360回。時間・メモリの上限や異常終了は拒否に含めない。特に数パターン260と600は全版25秒で未決。

- **L1** MN→L4 の差は [等式の分岐](scripts/language-limits/more/equality.yuta) のほか、[添字から値を復元](scripts/language-limits/more/index-value.yuta)、[関数内の分岐](scripts/language-limits/more/inside-fn.yuta)、[深い相互再帰](scripts/language-limits/more/mut-deep.yuta) にもある。
- **L3** [成功する入れ子](scripts/language-limits/more/retry.yuta) でも、各段で衝突だけの試行と全等式の試行が同じ内側を読み直す。10/12/14段で0.09/0.59/3.44秒。
- **L5・再帰設計** [資源の未使用](scripts/language-limits/more/unused.yuta) は `runsLocked` が偽でも当然拒否。設計§5の主張1は [到達しない相互呼出し](scripts/language-limits/more/mutual.yuta) で崩れる。主張2には [増え続ける型引数](scripts/language-limits/more/grow.yuta) を先に除く判定が必要。3–5は未確認。
- **L6・L7** 再帰先36件で添字の合う直接の子4件だけ成功。[型の穴](scripts/language-limits/more/fill.yuta) は [試作](LanguageLimitsFillProbe.lean) で同じ族に数えられた。穴を埋めてからの検査は成功し、以前の検査結果を再利用すると型不一致になる。
