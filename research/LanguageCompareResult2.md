| 例 | 修正前 CMPS 4bd33d5e | 修正後 |
|---|---|---|
| pick | weaker、W(pick(A)) | 同じ入力、核が証明内で受理。fill は needed |
| a/b | A を偽と誤表示（MN も同じ） | Z を提示、移すと変わると警告 |
| c/d | 同じ A でも警告 | A で一致、警告なし |
| reg1/reg2 | A を偽と誤表示 | Z を提示、移すと変わると警告 |
| 空の Proof | 名前の衝突だけで警告 | 警告なし |
| 対 (A,A) と (A,Z) | A を入力として偽と表示 | weaker のみ。該当方向の反例行なし |

**取り込み判断**　**この修正をまとめて main に入れてよい。** 反例の入力と警告の誤りは今回の試験で0件。強弱・同値からの後退もなく、全体試験は24項目すべて通った。

## 何を検査したか

併置した仕様に元の実装を入れる。法則を入力に適用した項を `index` で検査し、等式の両辺が異なる構成子なら空の `match` と同じ方法で矛盾を導く。核がその項を受理し、`emptyLaw?` が構成子のない型の証明を確認したときだけ `is false` を出す。確認できたのが閉じた値の違いまでなら、強弱にだけ反映する。`fill` の `needed` も同じ検査を通す。pick の証拠の実行は保証しない。

読み直しは移した先でも同じ操作になるかの注意にだけ使う。`Kernel.view` で参照先の本体を展開し、族の引数も明示して比べる。計算して同じ値を返す全ての関数を同一視する検査ではない。使われていない空の Proof だけをモデルから外し、表示するモジュールを元の仕様でも再検査した。

## 試験

[再試験](scripts/language-compare/recheck.py) の種は 9001。下の数は保存した修正前の実行ファイルと同じ組で比較した結果。

| 試験 | 結果 |
|---|---|
| 2値関数の全4通り、仕様160組 | stronger 26、weaker 28、equivalent 37、incomparable 69。全て包含関係と一致 |
| 実装を読み直す320組 | 反例246組。入力の誤り69→0、警告の過不足131→0。残り74組は両版とも undecided |
| 添字付き72組 | 全て weaker と needed。両版の fill の出力144本を再検査 |

`undecided` に戻った組は0件。読み直しでは同じ Spec、Library、別の Spec、型引数、相互参照型の5通りに参照を0〜3段追加した。両側で全入力を実行し、表示された入力での元の応答を `refl` でも確認した。

```sh
# 修正前に CMPS 4bd33d5e の実行ファイルを .work/before に保存しておく
python3 -B research/scripts/language-compare/recheck.py .work/before
```

[回帰試験](../Tests/search.py) の `joint_cases` には参照をたどる例、空の Proof、逆向きの強弱、矛盾の証明が作れない対の例も入れた。a/b は次の命令で MN の A と今回の Z を比較できる。

```sh
m=research/scripts/language-compare
for y in ../MN/.lake/build/bin/yuta .lake/build/bin/yuta; do
  python3 -B research/scripts/language-evidence/limit.py "$y" compare "$m/a.yuta" "$m/i.yuta" "$m/eq.yuta" -- "$m/b.yuta"
done
```

`lake build Yuta yuta Tests` は652ジョブ成功。`python3 Tests/run.py` は24/24成功。どちらも turn.py 経由、同時実行1、LEAN_NUM_THREADS=2、合計メモリ上限4 GiB。ビルドの時間上限は20分、全体試験は90分とした。核と受理定理の文に変更はない。
