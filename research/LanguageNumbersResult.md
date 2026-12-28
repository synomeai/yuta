| 主張 | 判定 | 結果 |
|---|---|---|
| 1 既存の受理 | 反例は見つからない | main 3636a847 の境界例444件と、生成60本の実行等を比較 |
| 2 名前と数 | **反例あり** | [origin.yuta](scripts/language-numbers/origin.yuta) の `A.2` が別のモジュールの数になる |
| 3 位置 | 受理の反例は見つからない | 型の位置では構文木まで作れるが、型としては通らない |
| 4 書き出し | 反例は見つからない | `S@2.0` の印字・再読と交換を確認 |
| 5 字句 | **文面に既存の差あり** | `-o` のみ。標準試験の補正後は一致 |
| 6 構文 | 反例は見つからない | Lean、Descent、Machine で木と合否が一致。印字往復でも差なし |

## 同じ綴りに二つの意味

```yuta
Library A { data D { 2; } }
Library B { data N { 0; S(N) = 1; } }
Library L { use A; use B; fn d: D { A.2 } fn f: N { A.2 } law value: f == S(S(0)) { refl } }
```

`d` は A の構成子、`f` は B の `S(S(0))`。同じ構文木の名前が期待型で違う値になる。`oneName` の `Place.word` が候補の同じ `A.2` を `2` に縮め、`Terms.construct` が期待型にその構成子がなくても `number` に進む。先頭に `Library C { data E { 2; } }` を足し L に `use C;` を足すだけで、修飾が残り `A.2 is not a constructor of N` と断られる。[同一モジュール](scripts/language-numbers/other.yuta)でも元の現象が起きる。[field.yuta](scripts/language-numbers/field.yuta) の `1(N)` に対する `A.1` は `1(0)`、[zero.yuta](scripts/language-numbers/zero.yuta) の `0(B)` に対する `A.0` は `0(0)` になる。ここでは `ownCtor` も修飾を外し得る。関数を要求すれば部分適用が通り、数の規則がない型で欄を省くと拒否。

[mixed.yuta](scripts/language-numbers/mixed.yuta) は `0` と `A.0` の枝を両方受理し、先の枝が勝つ。入力0で `f` は0、順を替えた `g` は1。宣言・束縛・`= A.0` は不可。`fn f: A.0` は型名の解決で失敗し、添字 `T(A.0)` は通る。

## 試験

- `lake build round-trip one-parser` 成功。OneLexer は99ファイルと5,024短文、OneParser は各99ファイルと476変更例、RoundTrip は乱数20,000件と99ファイルを通過。追加440文は両構文解析器とも260件受理、180件拒否。受理文の印字往復も一致。
- 追加3,532文字列のうち `-o` を含む4件だけ、同じ位置で Lean は `write 'type A -> B' instead of 'A -o B'`、yuta は `unexpected character '-'`。最小入力は `-o`。`Tests/OneLexer.lean` の `compare` は前者を後者に置き換える。点に由来する差は未発見。
- 旧版の `one_limits.py` の444件で検査結果が一致。うち250件で印字したソース、警告位置、核の定義本体も一致。生成60本の検査・`run`・`compare`・`exchange` 計240対で終了値・出力が一致。
- 数字名4種で `exchange V -- V` が旧版の点のエラーから仕様表示に変わった（表示のみは終了値1）。`second` と `original` はモジュール名等に作用し、構成子の数字は残る。`match f@2` の `S@2.0(x)` は交換成功。直接 `match S@2.0(I@2.X)` は README の英字名と同じ既存の照合エラー。2モジュールが同じ数字を持つ `compare` では別の所有者を明記したものは拒否。

## 再現

NN 直下で実行。共通の [run.py](scripts/language-numbers/run.py) が Lean と yuta を直列にし、2スレッド、実時間57秒、RSS 2.3 GB で打ち切る。ビルド先は `.work/`。

```sh
D=research/scripts/language-numbers
python3 -B "$D/run.py" NN run "$D/origin.yuta" -- f
for f in f g; do python3 -B "$D/run.py" NN run "$D/mixed.yuta" -- "$f" 0; done
for x in field zero other; do python3 -B "$D/run.py" NN "$D/$x.yuta"; done
python3 -B "$D/build.py" NN
for x in tests probe old names; do python3 -B "$D/$x.py"; done
```
