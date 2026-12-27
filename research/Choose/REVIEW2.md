**main への取り込みは保留。** 未検査の Q があっても自己比較が成功する。

|項目|判定|
|---|---|
|比較・交換|反例あり。元の extra は拒否、orphan の自己比較は equivalent|
|循環|合格。2〜4 Spec の全28採用を宣言順と逆順で確認|
|不足一覧|合格。別 Spec・独立部品の追加と順序変更で不足を維持|
|未検査部品|元の orphan は Q と理由を表示。I 追加で bad を拒否|
|版名|元の S@2 は両方式で拒否。構築子 L@2 は Descent と Lean で不一致|
|既存例|合格。choose.py と Examples 全109ファイルを確認|

[check.py](review2/check.py) で元の例と循環の計137呼び出しが期待どおり。全辺を採用した時だけ check・run が circle。ほかは checked かつ f0 の値は採用どおり。元の版名は review/parser.sh で確認。
