| 主張 | 判定 | 確認したこと |
|---|---|---|
| 1 既存の受理 | 調査中 | main 3636a847 と比較 |
| 2 名前と数 | **反例あり** | [field.yuta](field.yuta) の `A.1` は欄を補って `1(0)` になる |
| 3 位置 | 調査中 | 構文と型検査を区別する |
| 4 書き出し | 調査中 | 印字と再読で木が変わる例は未発見 |
| 5 字句 | 調査中 | 標準試験では一致 |
| 6 構文 | 反例は見つからない | Descent と Machine の両方で Lean と比較 |

## 数の省略記法に戻ってしまう

`Library A { data N { 0; 1(N); } fn f: N { A.1 } law value: f == 1(0) { refl } }` が通る。`Terms.construct` は `ownCtor` で修飾を外した **後** の `1` を `isNumeral` に渡す。欄が足りず、関数も要求されていないとき `number` に進む。宣言のない数を自由に書けるという意味ではない。

## 再現

NN のルートで実行。ビルド先は `.work/NN`。

```sh
D=research/NumberNames
python3 -B "$D/run.py" NN "$D/field.yuta"
python3 -B "$D/build.py" NN
python3 -B "$D/tests.py"
python3 -B "$D/probe.py"
```

`lake build round-trip one-parser` 成功。OneLexer は99ファイルと5,024短文、OneParser は各99ファイルと476変更例、RoundTrip は乱数20,000件と99ファイルを通過。追加の440文では両構文解析器とも260件受理、Lean と木・合否の差なし。受理文の印字と再読も一致。
