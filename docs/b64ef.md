# B6.4d〜f と B6.5 の検証範囲

> この文書で使うコマンド(`yuta-old`、`yuta-gen`)とファイルの一部は、以前の構文と一緒に 2026-12-25 に外した。タグ `archive/yuta-old` で読める。[外したものと代わり](removed-commands.md)

## 公開仕様から操作列まで

FIFO.yuta(`Examples/B64D/FIFO.yuta`) は容量 n、格納列 xs、履歴 h に対する初期化・投入・取出しを定める。満杯では入力を返し、空読みでは Miss を残す。Layout.yuta(`Examples/B64D/Layout.yuta`) が内部の Ring と公開状態の関係を定める。両ファイルは 検査用ドライバー(`Examples/B64D/Verify.lean`) が読む試験用記法。通常の yuta check の入力形式への統合は残る。

| 段階 | 検査内容 | 境界 |
|---|---|---|
| d | init の帰納検査で得る形に対して四条件、空列、空履歴を照合 | 状態の分割は指定した Layout 専用。異なる条件は拒否 |
| e | 検査済み宣言から push と pop を再生。front の順序補題を使用し、更新後の四条件と公開結果を照合 | 記号演算と場合分け自体の健全性は未形式化 |
| f | Begin、Grow、Seed と Live からの Put・Get、finish、run を記号再生。途中の Grow は Invalid になることを検査 | 任意長の全称証明は Lean の比較系(`research/B64/FIFO.lean.in`) が担う。有効な操作列を対象とする |

分割の根拠は i = |w| + b と j + 1 = |q| + e。b と |w| は 0 または正、e と |q| は 0、1、2 以上に分ける。右区間の大きさが 0 の場合と、右側に空きがあり w が空でない場合を除くと 20 通りになる。正の部分の残りは自由変数で、列では先頭と残りの順番を保持する。例えば j = 0 で取出しに成功した場合は |q| = 1、e = 0 が従う。周回後に残るのは w だけになる。異なる記号が異なる値であるとは仮定しない。

回帰試験(`Tests/b64ef.py`) は初期化、先頭順序、満杯、空読み、周回、終了、容量変更、公開仕様、読み出し関係の計 11 件を変更する。実装変更は単独の型検査を通した後で拒否を確認する。

## 統合核と証明生成

UK4 までは現行核を維持する。UK2 で先に必要なのは、記号式の型、ケース分割の網羅性、別の検査済み補題を適用した箇所を共通項で表すこと。現在のドライバーは検査に成功した補題の結論を再記述するため、ここに食い違いの余地がある。UK3 で代入・消去・使用量の保存、UK4 で再生と実行の一致を追う。FIFO 専用規則を Kernel や VM に追加していない。

Induction.generate(`YutaLang/Induction.lean`) は型付き残件に構築子と再帰欄から作った候補を戻し、全枝の再検査後だけ証明を出力する。対象は既存の equals と preserves。未知の不変条件や算術補題の生成は範囲外。

同じプロセスの呼出側が Memo を保持できる。仕様か実装の全文が変化すると再生成する。cached_eq は失敗も含め毎回の生成と結果が一致することを示す。CLI の永続キャッシュと依存ごとの最小再検査は未実装。

## B6.5 固定長の第2実装

[Fixed.lean](../research/B65/Fixed.lean) は正の容量と任意の要素型を受け取る。各論理位置の Option がリストの対応要素に一致する。未使用欄は none。投入失敗では入力を返し、取出し成功では元の欄を消す。位置計算は残り幅と比較してから加減算する。

交換証明(`research/B65/Exchange.lean.in`) の fixedTrace は B6.3 から出力したリングと固定長版を同じ公開仕様に接続し、任意の有限要求列に対する全時点の応答履歴の一致を示す。履歴は観測用で、固定領域外に置く。

accessBound は欄に触れずに選んだ命令の実行結果と put/get の欄・応答が一致し、欄アクセスが投入で最大 1、取出しで最大 2 であることを示す。Nat と Vector 上の費用モデル。実行系による配列コピー、機械整数、実メモリの排他的所有、再確保の有無はこの定理に含まれない。次に固定領域の実行命令とこのモデルの対応が必要になる。

## 再現

~~~sh
bash Tools/verify-b64.sh
.lake/build/bin/yuta-old induct --auto Examples/B64/Initial.yuta Examples/B63/Ring.yuta
lake env lean --run Examples/B64D/Verify.lean Examples/B63/Ring.yuta Examples/B64D/FIFO.yuta Examples/B64D/Layout.yuta
~~~
