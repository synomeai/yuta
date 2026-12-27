# 十進表示の読み戻し

穴なし。反例は見つからず、`DigitsSaid.yuta` の `back` と `before` は DG で一括 `checked`（20.59秒）。`Spec Digits` は変更していない。

`loop` は正の数の末尾一桁を、続きの先頭に移しても結果が変わらない関数についての帰納法。商が0なら `reads` で先頭を読み、それ以外は `more` に渡す。最大値を20回割った結果と商の単調性で桁数を抑え、加算の各段階が元の値を超えないことを使った。`before` は任意の末尾を取る `tail` から従う。

`python3 research/Record/check.py digits` で再検査する。検査時だけ `interfaces.py` が元の `addU64` と `ten` の本体を別名にして Spec の後ろに置く。定義との一致も同じ入力で `refl` により検査する。検査の上限は60秒、常駐メモリ2 GiB。反例探索は `python3 research/Record/digits_test.py` で U64 の923値と不正な文字列128件を確認した。

今の main（`../MN/.lake/build/bin/yuta`）でも同じ一括検査は `checked`（30.08秒）。前回の切り分け用ファイルは `.work/` に移した。
