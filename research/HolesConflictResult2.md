# 表示された法則から何が言えるか

対象は `exp/hole-conflict` の `08471de3b4fb37520a50103dc634031e9a644971`。

## 結論

**UK-H53 は「条件付き」のままが妥当。** `--fill` が `contradiction` を表示し、出力の Library を通常の検査が受理しても、その法則の本体について `∃ u, TermOK D (scope is) t (.fam key xs) u` が成り立たない例がある。族の検索と型の検査は成功している。現行の [Linked.conflict](HolesConflictProof.lean) にそのまま渡す前提が欠ける。

これは**受理から前提を取り出す推論への反例**である。同じ入力を実際に満たす完成実装は見つけていない。表示の意味そのものが偽だとも、別の項なら証明できないとも結論しない。

反例があれば証明に進まないという指示に従い、新しい定理の追加、既存の証明の移動と重複削除は行っていない。`Yuta/`、台帳、既存の文書は変更していない。再現用に [Resource.yuta](scripts/holes-conflict/Resource.yuta) と [HolesConflictChecks.lean](HolesConflictChecks.lean) を置いた。

## 1. 実際の出力と通常検査

```yuta
Spec S {
  data B { T; F; }
  type R;
  law give: (once r: R, T == T);
  law bad(once r: R, once s: R): T == F;
}
```

`.lake/build/bin/yuta research/scripts/holes-conflict/Resource.yuta --fill` は終了コード1で次を出力した。

```text
contradiction: nothing can satisfy S.give, S.bad together
  1. T == T for some t1: R    (give)
  2. T == F    (bad(t1, t1), from 1)

Library Contradiction {
  use S;
  data Never { }
  law no: Never {
    let h1: (x0: R, T == T) = give;
    let (t1, h2) = h1; let h3: T == F = bad(t1, t1); absurd(h3)
  }
}
```

これを Library から末尾まで取り出し、元の Spec と一緒に通常の CLI に渡すと終了コード0、`checked, open: S.R, S.give, S.bad` と矛盾の警告が出た。`give` を一度開いて得た同じ局所名 `t1` を2回使っている。`law no` を `fn no` に替えた対照実験では「only laws may use it」と拒否された。

### 検査が分かれる位置

1. [Conflict.lean](../Yuta/Surface/Conflict.lean) 648–652 行で、引数なしの `law` と構築子0個の `data` を Library に置く。695–698 行では入力も含めて文字列化・再構文解析し、`certify build program` を通す。[Main.lean](../Yuta/Surface/Main.lean) 81–86 行はこの結果を表示する。
2. [Terms.lean](../Yuta/Surface/Terms.lean) 1499–1500 行は線形引数のある法則の穴 `bad` を `.index` にする。1545–1552 行の `finish` では、本体付き法則は `reuse` で通らないと `.index` で再度検査する。この例の `no` も `.index` になる。
3. [ItemOK.body](../Yuta/Kernel/Spec/Terms.lean) が与えるのは型付け、`Gives`、`Admit D S i.mode.consumes t u`、消費する場合の `Reusable` である。`.index.consumes = false` なのでここでは `Admit ... false` まででよい。`TermOK` は `Admit ... true` と `Budget` を要求する。通常検査が意図的に許す法則と、実行できる項の判定がここで分かれる。

### 核での切り分け

`ConflictChecks.inspectLaw` は `Surface.contradiction` が返した Library をもう一度印字・構文解析し、元の入力に足して通常検査と同じ `certify (built true)` を通す。探索の検査結果と宣言列（モード、型、本体）および族の宣言列を比較した。以下は生成される補題のない3例での実測値。

| 入力 | `no` のモード | 本体の `termR` | 登録後の `.var 0` の `termR` | `reuse` に替えた `itemR` |
|---|---|---|---|---|
| `plain`　`law bad: T == F;` | `.pass .reuse` | 成功 | 成功 | 成功 |
| `single`　`type R { Mk; }` と `law bad(once r: R): T == F;` | `.index` | 失敗 | 失敗 | 失敗 |
| `resource`　上記の同じ資源を2回使う例 | `.index` | 失敗 | 失敗 | 失敗 |

- 3例とも、実際の `no` に対する `itemR` は成功。`no` が最新の項目で、その型が `.fam key []`、`D.sig.find key = some g`、`g.shape.rows = []` であることを確認した。生成した族は元の Spec だけの表にはない。
- 本体の検査には **Library を含む表を維持し、宣言列から `no` だけを外した**。残りの宣言列が Spec 単体のものと一致することを確認し、古い順に `Module.push` で再構築した。これで表の不足、自己参照、変数番号のずれを除外した。登録後の名前で試す列では `no` も含めた。
- [Walk.lean](../Yuta/Kernel/OneContext/Walk.lean) の `termR` は、目標型の `TypeOf` と `Admit ... false` と `∃ u, TermOK ...` の連言を判定する。最初の2条件を判定する `typeR` がどちらの文脈でも成功したため、失敗は最後の条件に絞れる。1引数の例でも失敗するので、二重使用を探索から除くだけでは解消しない。
- `#guard` は具体的な計算の回帰テストである。一般定理や探索手続きの正しさの証明としては扱っていない。

## 2. 補助 Library、実装、接続の違い

矛盾する例に架空の完成実装を仮定して測ることはできない。そこで、満たせる次の仕様と補助 Library で接続の挙動を調べた。`Client.ok` は通常の反射律である。

```yuta
Spec S { data B { T; F; } fn x: B; fn y: B; }
Impl I : S {
  data Extra { K; }
  fn x { helper(y) }
  fn y { T }
  fn helper(z: B): B { z }
}
Library Client { use S; data Never { } law ok: x == x { refl } }
```

| 入力 | 核の項目数 | 族数 | 全項目に本体あり | `Built.parts` の `part.spec` |
|---|---:|---:|---|---|
| S | 2 | 1 | いいえ | `[]` |
| S + I | 3 | 2 | はい | `[some "S"]` |
| S + Client | 3 | 3 | いいえ | `[]` |
| S + I + Client | 6 | 4 | はい | `[some "S", none]` |

`S` の古い側からの番号は `x = 0, y = 1`。実装だけを足すと `helper = 0, y = 1, x = 2` になり、`I.Extra` も増えた。`Client.ok` は実装なしでは2、接続後は5。これらは `Kernel.level` の値で、最新から数える項中の変数番号とは区別している。

[Link.lean](../Yuta/Surface/Link.lean) 81–109、135–139 行の `splitParts` と `link` は、実装以外の利用側がいないときに開いた側の部品を省く。`S + I` の成功履歴には、矛盾探索で付け足すような Library からのリンクは含まれない。`Linked` の別の証人を構成できないことまでは意味しない。

[Kernel.link](../Yuta/Surface/Kernel.lean) は両方の表を `union` し、`larger` と `Built.grow` の後に `linkAll` を呼ぶ。ここで得る `Linked` の元はその呼び出しに渡された部品であり、結果の `Kernel` は `l.out` を保存する。表の拡大は `Larger.find`、`typesGrow`、`TermOK.grow` で扱えるが、元のプログラムになかった `Never` まで実装側に存在するとは限らない。**同じ Spec を含むというだけで `is` と `D` を同一視できない。**

### 前提ごとの判定

| 前提 | 受理結果から言える範囲 |
|---|---|
| `Table D` と `Param.Declared D.sig` | 各 `Kernel` の `log.tabled.table` から得られる。それぞれの表についての証拠。 |
| `found` と `rows = []` | この3例では追加後の表で確認した。一般には、生成された目標の実際のキーと宣言の対応が必要。`Contradiction.checked` の型だけには入っていない。 |
| `TermOK` | 上記2例で生成された本体にも登録名にも成立しない。 |
| `Linked D is` | 実際に接続した部品と合併後の表については `linkAll` が作る。任意の完成世界の受理から、探索時の部品について取り出す対応は未証明。 |
| `Whole` | 開いたプログラムの通常受理は `Whole` を含意しない。`Resource.yuta` は未充足の3項目を残したまま受理される。完成の定義で要求するか、対象の接続結果について別途導く必要がある。 |

## 3. 引数、複数ファイル、部分実装

- `Spec E { data State; data Never { } fn no(x: State): Never; }` は `contradiction` を表示しなかった。`Impl I : E { data State { } fn no(x) { match x { } } }` を足すと `checked` で、核の全項目に本体があった。法則に替えて Proof で空の場合分けを与えた例も通った。生成される最終目標に引数はなく、補題の引数と区別されている。
- 別々のファイルに `Spec Base { data B { T; F; } fn f: B; law one: f == T; }` と `Spec Extra { use Base; law two: f == F; }` を置くと、`Base.one, Extra.two together` と表示された。両方を使う出力 Library も通常検査を通った。`Base` 単独なら `f := T` と `refl` で完成した。結論の対象は、依存先も含む入力全体である。
- `Spec S { data B { T; F; } law bad: T == F; fn f: B; }` に `Impl I : S { fn f { T } }` だけを付けると通常検査は `unfinished`、`--fill` は `nothing found: neither a way to fill it nor a contradiction`。別の Spec だけを完成させて `S.bad` を残した例では `nothing fills S.bad` で止まった。[assess](../Yuta/Surface/Link.lean) 166–183 行では `build` が未完成の結果を返す経路と、未充足のまま接続しようとしてエラーを返す経路がある。`build` の成功だけでは完成も `certify` の成功も言えない。

## 4. 一般化の候補と残る証明

次の方針を候補とする。今回は反例の報告で止めており、いずれも新しい定理としては実装していない。

- **核では型付けだけを運ぶ形を選ぶ。** `Built` から対象の宣言の `ItemOK.body` を取り出し、展開後の `Param.Types` を使う。`Linked.ext` が含む型付き代入で移し、閉じた先で `Param.Declared.consistent` を使う形なら、法則のモードに依存しない。既存の `Linked.conflict` の文を維持するなら、これを特殊例として扱える。単一の閉じた文脈に関する補題は `Module.lean` の `Built.consistent` の隣、`Linked` を使う補題はその型を定義する `Tables.lean` の `Linked.term` の隣が候補。
- **表層の結論は任意の完成実装を量化する。** 検査した目標が本体付きの引数なし宣言で、その結果の族に構築子がないことを証拠として保持する。元の入力を満たす完成実装から、必要な族と補題を含む文脈の閉じた型付き代入を作れることが別途必要。入力の再印字・再解析、部品の省略、型引数ごとの具体化もここに属する。探索の手順を信頼する必要はない。
- **採らない形。** `TermOK` への直接変換は今回の反例で崩れる。全ての出力に追加で実行用の検査を要求すると、現在受理される法則の一部を捨てる。`Filling` だけでは補助宣言と改名を表せない。「完成世界」の定義に最初から探索側の `Linked` を入れると、通常受理された全実装を覆うという核心が前提に残る。

## 5. 実行結果

リポジトリ直下でビルドと Lean の検査を順番に実行した。

```sh
LEAN_NUM_THREADS=1 lake build Yuta yuta Tests
LEAN_PATH="$PWD/.lake/build/lib/lean" lean -j1 research/HolesConflictChecks.lean
export TMPDIR="$PWD/research/scripts/holes-conflict" PYTHONDONTWRITEBYTECODE=1
python3 Tests/conflict.py
python3 Tests/search.py
python3 Tests/layers.py
```

- ビルドは成功（485 jobs）。既存の未使用変数などの警告あり。
- `HolesConflictChecks.lean` の全 `#guard` が成功。追加したのは検査用の定義と実行例だけで、新しい定理の `#print axioms` はない。
- `Tests/conflict.py` は成功。1法則 4/4、2法則 5/5、段階的な推論 3/3、帰納法 2/2、改変例 5/5 を検出。未検出予定の2例、整合例4件、既存の12仕様では表示なし。
- `Tests/search.py` は成功。各60件で、生成は矛盾22件・完成38件、交換は受理26件・拒否34件、比較は同値1件・比較不能32件・強い1件・弱い1件・未決25件。
- `Tests/layers.py` は成功。
