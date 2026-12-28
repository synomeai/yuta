# 十進表示の読み戻し

反例は見つからず、穴は残っていない。`back`、`before` と `Decimal.show` との一致 `same` を、補題も含めて一括で検査した。DG は `checked`（16.69秒）、現行 main も `checked`（19.79秒）。`Spec Digits` と処理系は変更せず、新しい公理や `inject`、`absurd` は使っていない。

正の数の末尾一桁を続きの先頭に移しても、読み戻す結果は変わらない。これを `consume` で示し、`loop` で全桁に広げた。商が0なら先頭として読み、それ以外は `more` で読み進める。最大値の商と余りから `fits` と20桁の上限を導き、`10q + d` の各加算が範囲内であることも示した。`before` は任意の末尾を取る `tail` の系。

そのまま展開すると60秒を超えたため、[検査用のスクリプト](scripts/world-record/interfaces.py) が元の `addU64` と `ten` の本体を別名で残し、呼び出しを `Spec` の後ろに置く。元の定義との等式も同じ検査で `refl` により証明する。再検査は DG のルートで行う。各 yuta 実行は2スレッド、60秒、常駐メモリ2 GiBが上限。

```sh
python3 research/scripts/world-record/check.py digits
YUTA=../MN/.lake/build/bin/yuta python3 research/scripts/world-record/check.py digits
```

別途 `python3 research/scripts/world-record/digits_test.py` で元の関数を実行した。10と2のべき、最大値とその商の前後、固定シードの乱数を含む923値で表示・末尾・読み戻しが一致し、先頭の余分な0、非数字、範囲外など128件は全て拒否した。再実行は160件ずつ直列で計103秒。
