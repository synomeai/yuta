|反例|修正前|修正後|
|---|---|---|
|extra|compare が bad を読まず equivalent|compare・exchange とも追加の Proof と Impl の bad を拒否（合格）|
|cycle|X,D の採用で未採用の Y と循環|X,D は checked、run f は L。採用した X,Y の循環は拒否|
|ready|独立の J を足すと ?p の目標が消える|S.a と目標を表示。I が未指定の U に依存しても表示|
|pending|P で欠けた S.b しか出ない|P の S.b、?p の S.a と S.b を併記|
|body|P の S.b の不足だけが出る|S.b と P.a の ?x を位置付きで併記|
|orphan|未検査の Q を黙って省く|I がないので Q を未検査と明示。I があれば bad を拒否|
|Spec S@2|yuta 版だけ受理|Descent・Machine とも拒否|
|draft|exchangeable だけで採用の未完成を示さない|判定後に採用 (I, ?p) の未完成を1行表示|
|implicit|引数省略を拒否|拒否を維持し、唯一の実装が I なら Proof P : S(I) と案内|
|orderS・orderT|ひな形が入力順|維持|
|AllowedRequests|不足で本来の誤りが隠れる|wrong の6件はすべて必要な等式が偽と診断。check.py 合格|

## 追加ファイル

比較の前に両版と追加ファイルを合わせ、exchange と同じ allAtOnce で本文を検査する。比較する仕様の仮定は残せる。exchange は既に移行の本文を同じ検査に通してから答えている。修正前の extra.yuta で equivalent を再現し、修正後は unknown name bad。ビルドと Tests/choose.py が成功した。

## 候補と不足

提案の規則で直せた。候補の起点はその Impl と Proof で、use、Proof の引数、対象の Spec をたどる。Spec から採用先へは進まない。採用外の候補は splitParts で本文を検査し、接続順を求めない。実行には従来どおり、採用したプログラムを接続して再読した結果だけを渡す。

不足は全部品の宣言、採用の穴、本文の穴をまとめる。宣言不足で型が付けられないときも本文の穴の名前と位置を構文木から拾う。?p の法則は、実行に使える部分に限定せず、その Spec と実装が参照する範囲で求める。Q の本文は I がそろうまで検査できないので、その旨を明示する。

## 検証

指定のビルドとホストの再リンクに成功。review/cases.py、parser.sh、prove.sh が成功し、4補題の公理は propext、Classical.choice、Quot.sound のみ。randomized.py は種 20261228 の112組に、2、3、4個の Spec の輪の全採用パターン（4＋8＋16組）を追加。check 380、run 380、fill 60、compare 90、exchange 90 の計1000回で期待と一致した。

`lake build Yuta yuta Tests one-parser round-trip` が成功。指定の9項目を直列で実行し **9/9合格**。choose.py、pieces.py、one.py、one_limits.py、search.py、spec_parts.py、diagnostics.py、round-trip（2万件と109ファイル）、one-parser（変更例486件、共通の拒否439件）。構文解析の変更は Tests/OneParser.lean での復元時の版名検査とその照合例だけ。Parse、Print、Examples/Parser、Yuta/Kernel と受理の定理は変更していない。

全試験は走らせていない。Tests/run.py の未実行項目は codegen.py、source-meaning（holes と通常）、one-link、conflict.py、OneLexer.lean、OneReread.lean、qualified、outside.py、long.py、tools.py、SourceGaps.lean、OneGenerate.lean、lex_search.py、ecosystem.py、layers.py の16項目。

## 番号付き Notes の例

wrong の6件は、各誤実装に必要な等式が成立すれば矛盾から conversation を導ける形にした。必要な等式そのものを refl で証明できず、それぞれ想定した左右の値で `the law necessary is false` になる。Slow は現行の Hear と rule の引数で合格した。

旧 Review の主張は弱めず、応答に当時の要求番号を付けた。以前は同じだった入力が番号で区別でき、古い OK は読出しを許さず、古い Note は新しい読出しを完了させず、古い Failed も新しい確認を消さない。旧予測7件は等式の不一致として拒否される。これを意図した拒否例として check.py に加えた。

## 再見直し（REVIEW2）

比較・交換は左右と追加を `readGroups` で読み、候補選択前に各組の `Choose.deferred` を集める。未検査の本文があれば名前と理由を出して終了1。判定は出さない。通常検査の `checked, open` と警告は維持した。`yuta` のビルドと `review2/check.py`（238回）が成功。

yuta 版は構文木の復元時に、名前を導入するトークンをすべて `newName` に通す。参照と、版付き Spec の穴を埋める項目名は従来どおり版を許す。

| Lean 版の `noVersion` 呼出元（Parse.lean） | yuta 版（OneParser.lean） |
|---|---|
| `parse` のモジュール名 | `module` の名前 |
| `parse` の項目名（use と版付き Spec の穴を除く） | `item` の Type・Def の `itemName` |
| `ctors` の構築子名 | `ctor` の名前 |
| `newName` 経由の `tparams` | `item` の `types` |
| `newName` 経由の `variable_`（型注釈付きの引数・対の欄、match as） | `param` と Cases の `variable_` |
| `checkParams`（データの添字、構築子の欄、関数・法則・ラムダ・矢印の引数） | Type・Ctor・Def・Lambda・Function の `params → param → variable_` |
| `pattern`（let・match の変数） | `pat` の Var |

`one-parser` のビルドが成功。`review2/versions.py` では Descent・Machine とも23組で版付き宣言を拒否し、版なしを受理。版付き参照3例も受理した。

指定の `choose.py`、`search.py`、`one-parser`（変更例494件、共通拒否445件）、`one_limits.py` は **4/4合格**。核は変更していない。

今回未実行の21項目は codegen.py、source-meaning（holes と通常）、one-link、conflict.py、OneLexer.lean、one.py、OneReread.lean、qualified、outside.py、long.py、tools.py、spec_parts.py、pieces.py、SourceGaps.lean、OneGenerate.lean、lex_search.py、diagnostics.py、ecosystem.py、round-trip、layers.py。
