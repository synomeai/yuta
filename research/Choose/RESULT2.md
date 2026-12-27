|反例|修正前|修正後|
|---|---|---|
|extra|compare が bad を読まず equivalent|compare・exchange とも追加の Proof と Impl の bad を拒否（合格）|
|cycle|X,D の採用で未採用の Y と循環|未着手|
|ready・pending・body|独立の組や宣言不足で他の穴が消える|未着手|
|orphan|未検査の Q を黙って省く|未着手|
|Spec S@2|yuta 版だけ受理|未着手|
|draft|exchangeable だけで採用の未完成を示さない|未着手|
|implicit|引数省略を拒否|拒否を維持|
|orderS・orderT|ひな形が入力順|維持|
|AllowedRequests|不足で本来の誤りが隠れる|未着手|

## 追加ファイル

比較の前に両版と追加ファイルを合わせ、exchange と同じ allAtOnce で本文を検査する。比較する仕様の仮定は残せる。exchange は既に移行の本文を同じ検査に通してから答えている。修正前の extra.yuta で equivalent を再現し、修正後は unknown name bad。ビルドと Tests/choose.py が成功した。
