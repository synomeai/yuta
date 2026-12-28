# 拒否を減らす単位

|原因 → まとめる規則|拒否表の行（部分を含む）と要望|拒否の回避例／行数|省ける手書き分岐|反例・境界|
|---|---|---:|---:|---|
|枝で仮定が失われる → 型付きの等式から必要な証拠を作る|E3 E5 Q8＋ Impossible、IndexedRewrite|2/3|19|あり。到達可能な End、組の射影、添字に依存する関数|
|主語の消費と続きの使用量が混ざる → 一度だけ渡す文脈に分ける|T14＋ Discard、DirectMatch|1/1|4＋証明2|あり。別の資源の捕捉、開いた計算での refl|
|呼出し形ごとに降下を選ぶ → 子ごとの要求を動機にする|R1 R2 R5 R5b R6 R8|6/6|0|あり。二引数の往復、資源の重複|
|型の鍵に値を持てない → 依存先を明記した族にする|T1b T2 T4 T7 T9|4/5|0|あり。負の出現、タグ違い|
|接続前の名前と依存を固定する → 解決済みの依存だけで再構成|L3 L5 L8 F3 X2|3/5|0|あり。実際の循環、添字違い。型の選択は保留|
|名前から情報を復元できない → 出所と型を照合|Q6 Q14 A5c|1/3|0|あり。同名の別版、捕捉先の違い|
|表記と実行の仕様を決める必要がある|D2 A5 A5b|0/3|0|選択のみ|

[拒否表](LanguageRefusalsResult.md) の「未対応」26行を重複なしで割り当てた。回避例は、元の拒否と同じ目的を別の形で検査できた行を各1と数えた **17/26**。Q8、T1b、L5、F3、Q14、A5c と最後の3行を除いた。手書き分岐は ALO の箇所数。**19＋4＋2＝25**。生成後の分岐は残る。DirectMatch と IndexedRewrite は迂回を省き、表の削減数はともに0。行全体の撤廃や処理系の差分行数を意味しない。対象は MN `3636a847`。以下はルートから実行する。

## 仮定から閉じる枝

`python3 -B research/scripts/language-limits/clash3.py`。入力は MN `3636a847` と ALO。`Impossible` は `End` と `Busy(t)` のいずれでも、枝の代入後に `e : No == Yes`。従って **`Clash` の特別な場合**。`m=End` と `gap(m)=Yes` を入れれば `Conv.inside`、`red`、対称・推移で同族の異なるタグが一致する。`m=End` だけでは出ない。必要なのは型の付いた仮定を拾い、その枝で再計算し、矛盾の証拠で任意の目標を閉じる処理。

試作は単一の等式引数が主語に言及するとき末尾に `_ => match 証拠 { };` を補い、MN が残った各枝で検証する。`gap(End)=Yes` への変更、反射的仮定、不正な結論は拒否。ALO から空の枝を除いた後、削除位置も証拠名も渡さず再生成。Laws 18枝と FirstFit 1枝を復元し、それぞれ Spec と検査成功（Laws は仕様を開いた状態）。一般の探索は未実装。`../SLO/research/Known/Equations.lean` の定義だけを参照した。同所の `RESULT.md` にある `moves/closure/ends` は反例あり。`Matched` は任意の仮定を認めず、枝の事実を全て簡約規則にしてよいとは言えない。前回の `LanguageLimitsGroundProbe.lean` の表を使うなら計算後の照会に限り、証拠を省かない。

## 一度だけ使う引数とその後の文脈

`python3 -B research/scripts/language-limits/consume3.py`。`let _` は結果が `data` なら多回の引数になり、線形な計算を渡せない。`let once _` は使わないことが違反、`match x { _ => … }` は主語を開かない。`DirectMatch` では `Terms:1275–84` が `n` に依存する `k` も動機に移し得る。`put(n,k)` を単に `r` と命名しても同じ拒否。**主語を作るときに使う値と、残りの式に渡す値を分け、添字・主語・残りの依存引数を順に受ける一回用関数を作る**。

- `Discard` は公開された欄なしの `data` に限り、全タグで同じ続きへ。`Done` が返る。資源自体の破棄、`t` の再使用を拒否。`let _` が資源も暗黙に解放するという拡張はしない。
- `DirectMatch` の続きは `type (index i:N, once r:R(i)) → K(i)`。`next(S(Z),K(S(Z)))` は `K(S(Z))`。さらに `q:K(n)` を外に捕捉すると `K(i)` と合わない。`once u:K(i)` も一緒に渡せば成功し、子の二重使用は拒否。T14 は `let b=S(a); let x:V(b)=C(a); x` の型の中だけで `b` の定義を参照すれば通る。実行項の `b` は複製しない。今の試作は依存引数を明示し、新鮮な名前で生成する。自動の使用量推論は含めていない。
- `python3 -B research/scripts/language-limits/allocator3.py` は19枝省略と `Done` の4か所（Laws 1、Client 2、Trace 1）を組み合わせる。FirstFit / Last で `demo` は `Seen(0, 7)` / `Seen(3, 7)`、`fragmented` は両方 `Merged(1, 9, 5)`。直接分岐の試験は上の単体例。`drop(t)==Done` は開いた `t` で `refl` が失敗。そこで証明中だけ、公開された欄なし1タグの値で計算が止まればその値で分岐し、各枝で `refl` を再検査する。これで `unit` と `ended` の宣言と呼出しも取り除いた版で上記の結果を再確認。試作には止まった式を明示した。定義的等しさは変更しない。

## 再帰

`python3 -B research/scripts/language-limits/rec3.py`。到達しない相互呼出しは既に通る。場所ごとに何かが減ればよいとすると、`(S(x),Z) → (x,S(Z)) → (S(x),Z)` の往復を許す。先の引数が不変のときだけ次を開く。型引数の無限増大も除く。`grow` は現状では先頭形で既に拒否される。

`Π i. Rᵢ` の同一結果型の断片を有限な要求表から生成。深い子、元の子、相互呼出しを同じ子への番号付き要求として実行。親の再使用、子の破棄と重複は拒否。`cases/design.txt` の旧試作も再検査（wish 11件拒否、hand 8件成功）。R2 は主語の特殊化後に枝の等式を `refl` で構成し、誤った枝型は拒否。R6 の固定添字には `i==Z` を引数とする版を生成し、2段の入力で `S(S(Z))`。異なる添字の子は拒否。R5b は第2主語の未使用の等式名を消すと辞書式降下に成功。R8 の `wish-mutual-types` は降下の間の補助関数だけ展開すれば通り、元の大きさに戻すと失敗。任意の辞書式順序、異なる結果型・異なる族・無限な実例の一般解は含まない。

## 添字付きの置換

`python3 -B research/scripts/language-limits/run.py MN research/scripts/world-allocator/cases/IndexedRewrite.yuta` は型不一致。`Terms:43–62` は変数添字を目標で置き換えるが、`f` の定義域は `R(Z)` のまま。添字だけを変数にしても解消しない。等式の両端と、それらを使う項の型を一緒に動かす。

[LanguageLimitsIndexed.lean](LanguageLimitsIndexed.lean) は `rewrite e; refl` という合同の断片で、動機を `λ i x y e. Π f:(once z:R(i))→N, f(x)==f(y)` として、反射枝で `λ f. refl(f(x))` を作り、最後に元の `f` を渡す。**原文**を `signature → finish → certify prepare` で検査し、元例、`R(S(Z))`、構成子の改名が `approved`。結論や仮定を変えると試作の形検査で拒否。独自の `Builder` であり標準 `accept` の変更はない。他の Python 試作は**展開後**のソースを MN が検査する。原文の照合まで通るという主張はそちらにはしない。

```sh
LEAN_NUM_THREADS=2 python3 /private/tmp/claude-501/s/328529050281/scratchpad/runs/turn.py python3 -B research/scripts/language-limits/lab3.py LanguageLimitsIndexed.lean
```

## 型を有限な族にする

`python3 -B research/scripts/language-limits/types3.py`。閉じた型の鍵と、局所の値を渡す添字列を分離する。タグは有限な選択にだけ付ける。

- T2 の `Box[V(n)]` は `BoxV(n)`、T4 の `(V(n),N)` は `PV(n)` とし、元の欄と添字を受ける構成子を持たせる。これで等式の台も族になる。`n` を `Z` に固定すると拒否。T7 は `P(n),Q(n)` を `Both(Left,n),Both(Right,n)` にまとめる。別のタグの子は拒否。異なる使用量の族の混在、大域に戻せない型は未解決。
- T9 の正の組 `C((N,T))` は欄の順・使用量が保てれば `C(N,T)`。`C(T → N)` まで許すと、`C(f)` を開き `f(C(f))` として自己適用できる。負の出現は残す。T1b の有限選択は結果を `Out(tag)` に包み、取り出す所まで検査。一般の型値や元の型との定義的な同一視は導入していない。
- E5 にも同じ試験を利用。`(a,b)==(c,d)` の両射影は前回の `GroundProbe` からは出ない。射影関数それぞれの合同を `rewrite` で証明すれば `a==c` と `b==d` が通り、交差は拒否。依存する第2欄は第1欄で運んでから比較する必要がある。

## 接続と状態の関係

`python3 -B research/scripts/language-limits/links3.py`。依存の頂点を「公開範囲内で解決済みの宣言とその具体化」にする。実装が決まった所から、変わった頂点とその利用者を作り直す。

- L3。各本体が定数1個の断片で `A.a=B.b, B.b=Z` を B、A の順に配置。逆向き・独立でも成功。全ての `use` をそのまま辿ると循環、必要な辺を消すと名前不明、相互参照には順序がない。一般には署名・証明・型の依存、同名の曖昧性も先に確定する。
- L8。[前回の例](scripts/language-limits/more/fill.yuta) 単独は MN で通る。[利用者を加えた例](scripts/language-limits/more/join3.yuta) は `I.f does not have the type of Q.f`。`F[T]` を埋めると `T` と同じ再帰群になりタグが変わる。`LanguageLimitsFillProbe.lean` の再利用失敗を最終拒否でも確認した。外から参照されない新鮮な関数1個を仕様側で再検査して `L`。実装側へ移すと非公開の `D(K(L))` まで通るので不可。一般には所有者を保持して検査する。
- X2。単独では通る2版の `data T(n:N);` も `exchange` は `such a state cannot be exchanged yet`。異版の同じ添字を共有する `Rel(n,x:Old(n),y:New(n))` は型の具体化と同じ方法で作れる。`move` と `moved` を2通りの名前で検査し、移行先・関係の添字違いをそれぞれ拒否。これは関係を直接生成した試作。`exchange` の自動導出、添字自体が変わる移行、隠れた型を使う関数の関係は未解決。

## 読み直し

`python3 -B research/scripts/language-limits/names3.py`。短名で先頭を取ると [別版の Zero](scripts/language-limits/more/move.yuta) が `Zero was not translated for these fields`。候補を版・所有者・名前・計算済み引数・捕捉した束縛子の番号で引き、唯一のときだけ型を付けて再検査。Q6 は候補順を逆にしても `D@2` となり `exchangeable`。旧版 `D` は拒否。

Q14 は同じ型で捕捉先だけ違う関数が `S(Z)` と `Z` を返す。A5c は `Box[N]` と `Box[B]` を同時に表示。捕捉先や具体化がない場合は検索失敗を保つ。Q8 は束縛子の内側で添字を比較し、関数に分けても誤った全称証明を拒否。これら3行は対照試験で、現行版が落とす正例の解消は未確認。非公開の型を開かず、不可能な枝から値を作らず、`Reader.verify` も残す。

## 方針を決める所（試作なし）

|行|選ぶこと|
|---|---|
|L5・F3|既存の型と同一にする指定を公開するか。穴の型を作者が選ぶか、生成器が候補を選んでよいか。指定後の再配置だけが接続の仕事。提供元の不足は残す|
|T1b・T9|一般の型を返す分岐を言語に持つか。添字付き構成子の結果を省略したときに何を既定にするか|
|D2|数表記を公開された一定の構造に限定するか、数との対応を作者が別途宣言できるようにするか|
|A5・A5b|実行入口で型引数付きの式を解釈するか。関数を含む結果を表示対象にするか、その場合は何を観察できるようにするか|
|X2|添字間の対応や関数の観測関係を提供者に書かせるか。選択なしに同一視しない|

## 実装の順と再現

最初は **省略した枝だけ** で仮定から空の除去を作る。次は一回用の続きと、証明中の一意な場合分けを分けて入れる。`Indexed3` はこの続きと同じ依存順を使うが、証明専用の独立した変更にできる。再帰・型・接続・照合はそれぞれ別に進められる。表全体を簡約規則にする変更は要らない。

`python3 -B research/scripts/language-limits/audit3.py` で26行と4例の対応、元の拒否、[以前の試作](scripts/language-limits/forms.py) の入れ子と式添字、上記の Python 試験を順に確認する。終了時は `all surface probes passed`。Lean の試験は上記の1命令で別に実行。入力は `research/Allocator/cases/` と`../ALO/Examples/Allocator/`、`research/scripts/world-allocator/Trace.yuta`、試作中の小例。生成器は記載した構文の断片用で、任意の原文の意味保存は未証明。核と受理の定理は変更していない。
