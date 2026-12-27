|反例|修正前|修正後|
|---|---|---|
|extra|compare が bad を読まず equivalent|compare・exchange とも追加の Proof と Impl の bad を拒否（合格）|
|cycle|X,D の採用で未採用の Y と循環|X,D は checked、run f は L。採用した X,Y の循環は拒否|
|ready・pending・body|独立の組や宣言不足で他の穴が消える|ready は S.a と目標、pending は P の S.b と ?p の法則、body は S.b と ?x を併記|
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

指定のビルドとホストの再リンクに成功。review/cases.py、parser.sh、prove.sh が成功し、4補題の公理は propext、Classical.choice、Quot.sound のみ。randomized.py は種 20261228 の112組に、2、3、4個の Spec の輪の全採用パターン（4＋8＋16組）を追加。check 380、run 380、fill 60、compare 90、exchange 90 の計1000回で期待と一致した。指定9項目を直列で検証中。
