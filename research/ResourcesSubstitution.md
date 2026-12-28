# 文脈と置換から局所規則はどこまで決まるか

**処理系・CLI・受理集合の変更なし。** 核の基準は 75d43d72、記録は UK-H70 の 7e64b962 から。実験は archive/UK-H71。先行四ディレクトリは archive/UK-H70 と同一。

## 一般規則の完全分類

一種類の位置で、名前や並びを忘れ、使用回数だけを見る。許可を A(n) と書く。恒等置換で A(1)。n+1 個のうち一か所に k 個の使用を代入すれば n+k 個になる。

    A(n+1) ∧ A(k) → A(n+k)

[ResourcesSubstitutionArity.lean](ResourcesSubstitutionArity.lean) の Yuta.Arity.classify は、この二条件と次の三択が同値であると示す。回数の上限はない。

| 許可集合 | 意味 |
|---|---|
| 全自然数 | 任意 |
| {0,1} | 捨てられるが複製できない |
| 1 + M | M は 0 を含み加算で閉じる任意の自然数の部分集合。捨てられない |

0 と 2 以上のいずれかを許すなら、空の置換を一か所ずつ入れることで 2 に到達する。2 に任意の許可された使用を入れると一つ増えるので全回数になる。0 を許さないときは回数から 1 を引けば閉性そのものが加算になる。逆も成立する。

反例を先に考える。{0,1}、正の整数全体、奇数全体は全て閉じる。さらに {1,3,4,5,…} も閉じる。後者を下の観測で表すと 1 と 3 が同じなので 2 と 4 も同じ。1 と 4 が同じなら 2 も許すことになり矛盾する（nonPeriodic）。単に 0 と 2 で失敗するだけでは once は確定しない。

Arity.criterion による二択の必要十分条件は「0 を許せば 2 を許す」かつ「いずれかの 2 以上を許せば 0 を許す」。これは境界の記述であり、これを公理にして導出したとは数えない。

## 同じ文脈に入れても同じ、という原理

[ResourcesSubstitutionGeneral.lean](ResourcesSubstitutionGeneral.lean) で回数の観測同値 R に、一つ足しても同値という条件だけを課す。A(n) を R(1,n) で読む。任意の定数の加算と任意倍率の置換も同値を保つ（shift、scale）。Arity.forward が上の閉性を与える。

**任意の基点 a に対し R(a,a+k) が成立する k は、ある p の倍数全体に一致する**（period）。正の戻りがあれば最小のものを選び、それを引いても戻ることを示す。なければ p=0。基点 1 で 0 も許すと、両辺に一つ足すだけで全回数に広がる。従って全回数、1 のみ、正の周期 p で 1,1+p,1+2p,… の三択になる。全周期に実例がある（cycle、realize）。同値性によって {0,1} はすでに除外されている。

### 局所的な必要十分条件

論理上の使用経路を Bool の列 w とする。true は実行にも残る。実行に残る一つの供給について、総数と残存数の両方を同じ R で 1 と比較する。

**Hide** は、論理的な使用が二本以上あるとき、許された列の先頭の true を false に変えても許される、という一つの条件。順序は計数に影響しない。総数を変えず、一本だけの使用には何も要求しない。

[ResourcesSubstitutionLocal.lean](ResourcesSubstitutionLocal.lean) の minimal は Hide と「この位置の許可はちょうど once または reuse」の同値を証明する。n≥2 が許されると全て true の n 本から始められる。一本ずつ隠すと総数 n を維持しながら残存数 0 に到達する。両方で同じ R を使うので R(1,0) が得られ、加算で全回数になる。n≥2 が許されなければ 0 も許されず、残るのは一本の true だけ。逆向きはどちらの規則も Hide を満たす。odd は三本で破れる反例。

これは**複数の経路で可視性を変更できる**という追加の意味的な選択である。恒等・合成だけからは出ない。実際の項を任意に書き換える操作の健全性を主張していない。

### 全回数の同値と一位置での同値の違い

[ResourcesSubstitutionRigidity.lean](ResourcesSubstitutionRigidity.lean) はより強く、観測が一つ足す操作と 0 を下限に一つ戻す操作に安定なら、全自然数上で等号か全同値に限ると示す。異なる二数を同一視したら 0 と 1 が同じになるまで戻せる。飽和前の自然数の話である。正かどうかは加算・乗算を保つが戻せない。偶奇は加算を相殺できても戻せない。逆に戻すだけなら 0 と 1 だけをまとめられる。

一位置ではこれほどの仮定は不要。min(n,2) は 2 と 3 をまとめて戻せないが、1 の観測は正確である（Forward.strict）。represent は Hide が成立することと、供給 0,1 の全要求を上の強い観測で再現できることが同値だと示す。

## yuta への接続

[ResourcesSubstitutionClassification.lean](ResourcesSubstitutionClassification.lean) では、各要求に供給元があること（Fin after → Fin before の存在）と観測の一致を同時に求める。供給 0 からの生成は全同値でも不可能。供給は位置なし、消去される一本、残る一本のいずれか。総数と残存数で同一の観測を使う。位置ごとにどの観測を選ぶかは入力である。

| 供給 | 回数を区別 | 区別しない |
|---|---|---|
| なし | 空列 | 空列 |
| 消去 | false 一本 | false のみ任意本 |
| 残存 | true 一本 | 任意の列 |

classify、pathClasses、decodeEncode が五種類の経路許可との一致と実現を示す。位置なしに限り、型の実例を二度要求できるかも観測すると index と copied を分けられる（unique）。この追加情報は空列から復元できない。asymmetric では総数だけを厳密にすると true と false のどちらでも一本という第六の経路許可が生じる。

[ResourcesSubstitutionBalance.lean](ResourcesSubstitutionBalance.lean) の balance が上の割当条件の簡約形。原始入力として消去後の可視性を残す。消去される一本と、そもそも渡さないことは異なる。UK-H70 の経路規則の最小閉包との一致を original が示す。

[ResourcesSubstitutionSupport.lean](ResourcesSubstitutionSupport.lean) は型の構文から必要な位置を取り出し、各位置で同じ balance を用いる。簡約先のいずれかで全位置が n 回に対応できることを Supports とする。0 回、2 回、任意回への対応は同値で、2 回への対応は元の Copyable と一致する（[ResourcesSubstitutionExact.lean](ResourcesSubstitutionExact.lean)）。渡す側が受け手の全経路を支えられるという Hand から Asks を得る。消去経路も論理的には数える。これは型に対する要求で、特定の once 変数を捨てる許可とは別である。

[ResourcesSubstitutionPrincipal.lean](ResourcesSubstitutionPrincipal.lean) では全ての自由変数の印に共通する一つの簡約先が存在する。合流性と有限な依存位置を用いる存在証明であり、正規化の停止を仮定しない。[ResourcesSubstitutionTransport.lean](ResourcesSubstitutionTransport.lean) は全式・全回数での要求保存が、印付き変数の各置換像が二回に対応することと同値だと示す。恒等・合成と最大の許容元の印も得る。betaGap は単一の式では足りない構文上の反例。型付けの保存までを Pull に含めていない。

残る入力は型構文ごとの依存位置、関数の多重度、族の share と要求する引数、束縛時の印、経路と再帰枝の集計方法など。[ResourcesSubstitutionExamples.lean](ResourcesSubstitutionExamples.lean) は同じ族の形でも share を変えると結果が逆転する例と index/copied の例を示す。生の署名上の例と、実際に CLI が受理する宣言の比較を区別した。型の依存位置の選び方まで一意に導いたわけではない。

[ResourcesSubstitutionBills.lean](ResourcesSubstitutionBills.lean)、[ResourcesSubstitutionJudgment.lean](ResourcesSubstitutionJudgment.lean)、[ResourcesSubstitutionKernel.lean](ResourcesSubstitutionKernel.lean) で再帰枝を含む判断を構成し、任意の項で TermOK の存在、項目で ItemOK、宣言列で Built と双方向に一致する。UK-H67 の最小閉包とも一致する。定義の依存は [ResourcesSubstitutionBoundary.lean](ResourcesSubstitutionBoundary.lean) が検査する。旧許可・コピー判定・旧受理や判定器への指定した依存を拒否する。対応証明では旧定理を利用する。実行機械や C3j の意味保存は対象外。

## 再現

archive/UK-H71 でリポジトリ直下から実行する。

```sh
lake build yuta Tests.SpecBoundary research.ResourcesSubstitutionTests
for f in research/ResourcesSubstitution*.lean; do lake env lean -DwarningAsError=true "$f" || exit 1; done
python3 research/scripts/resources-substitution/models.py
python3 research/scripts/resources-substitution/search.py
python3 research/scripts/resources-substitution/cli.py
python3 research/scripts/resources-path/cli.py
python3 Tests/layers.py
```

models.py は 3〜8 要素の 5,292 分割、search.py は長さ 5 以下の 63 列を列挙。独立な計数で七種類、同一観測で零供給を無視すると四種類、割当を求めると五種類。cli.py は data/type と once/reuse/erase/ghost、さらにフィールドの once/erase/index を変えた計 14 例で終了値と診断を検査する。type Token は once と erase で渡せるが reuse と ghost は拒否される。data Box のフィールドに type Token を置く試験では erase でも拒否され index なら通る。これらの有限試験と、Lean の全称証明は別である。[ResourcesSubstitutionTests.lean](ResourcesSubstitutionTests.lean) で主要定理の公理を表示する。
