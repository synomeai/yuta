|項目|判定|
|---|---|
|Examples|99ファイル53組一致。52成功、Format/Draft のみ拒否|
|Tests・生成・改変|未判定|
|性能・メモリ|測定中|
|受理定理・公理|5件の型と公理が一致。共有の12定理も指定範囲内|

main への取り込みは照合が終わるまで保留。基準は ../MN の 3636a847、対象は SHR の 1fd7069f。両作業場所にある実行ファイルを使用。

## 方法

Yuta/Surface/Main.lean の check はファイルを直接渡す。先頭に文字通り check を置くとファイル名として扱われ、通常の52組が両版とも終了値1になることも別に確認した。これは有効な検査件数から除く。

review/diff.py は bench.py の入力一覧と資源監視を再利用し、過去の測定結果は読まない。終了値と改行を含む標準出力・標準エラーを別々に照合する。1回150秒、RSS 22億バイト、10 ms ごとの監視。打ち切りとシグナルは一致に含めない。

## Lean の照合

両版の既存 olean を別プロセスで読み、完全修飾名と暗黙引数を表示した #check と #print axioms の出力を比較した。Surface.accepted、Surface.Reread.acceptedWith、Surface.Reread.acceptedSingle、OneContext.push_iff、OneContext.termR で一致。UK2.Shared の12定理も含め、公理は propext、Classical.choice、Quot.sound のみ。Yuta と Tests の追加行に axiom、sorry、admit、unsafe、native_decide、implemented_by、extern は見つからない。
