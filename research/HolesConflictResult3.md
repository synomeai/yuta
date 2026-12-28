# 検査済みの矛盾を含む部品は接続しても完成しない

## 定理の文の差

[旧報告](HolesConflictResult2.md) の `Linked.conflict` の最後の前提を変更した。使用量 `u` の量化も外した。

```lean
-- 旧
TermOK D (scope is) t (.fam key xs) u
-- 新
Param.Types D.sig (scope is).ctx t (.fam key xs)
```

新しい `t` と `xs` は名前を展開した後の項と添字である。旧前提からは `ok.typed` に `atFam` を適用すれば、新しい前提の一例が得られる。法則のモードも、実行用の使用量検査も要求しない。

`Filling.term`、`Filling.conflict`、`Filling.conflictOfTypes` の命題は維持した。`Filling.conflict` で不要になった初期の `Built` 引数は位置を保ち、名前だけ `h` から `_h` にした。`Built.consistent`、`Linked.term` など既存のライブラリの定理の文は変えていない。

## 結論

[Surface.Contradiction.noCompletion](../Yuta/Surface/Conflict.lean) を証明した。`--fill` が表示する結果 `c` の検査済み世界を C とする。**どの世界 I を使っても、C を I に接続して成功し、かつ出力の全宣言に本体がある、ということはない。** I の受理を仮定する必要さえない。

```lean
theorem Contradiction.noCompletion (c : Contradiction) :
    ¬ ∃ (i : World) (l : Linking), linkAll c.checked.world i = .ok l ∧
      OneContext.Whole l.out.env.kernel.module.items
```

**UK-H53 は無条件の主張としては「条件付き」のまま。** 元の仕様を満たす任意の完成実装から、生成した補助宣言と具体化を含む C に対しても、表を保って穴を閉じる型付き代入が得られることが残る条件である。

台帳が挙げる、穴のある文脈から埋めた文脈へ型付けを運ぶ段階は証明済みである。C との接続を完成の条件とする範囲では成立する。探索の完全性、表示中の法則名だけで十分かどうか、元のソースと再印字したソースの一般的な同値性は主張しない。台帳と既存文書は変更していない。

## 1. 接続できるかを先に調べた結果

別々に受理した S + 利用側と S + I の `world` を [Surface.linkAll](../Yuta/Surface/Link.lean) に直接渡した。ソースをまとめて再検査した結果も調べた。[HolesConflictChecks.lean](HolesConflictChecks.lean) の `direct`、`shape`、`rejection` が再現用の検査である。接続可能性を単独で調べるため、以下の利用側の法則はいずれも反射律とした。**一般の接続保証への反例であり、実際に矛盾が表示された仕様の完成例ではない。**

### 型引数ごとに使用回数の検査が変わる

```yuta
Spec S {
  data B { T; F; }
  fn b: B;
  type R { Mk; }
  fn discard[X](x: X): B;
}
Impl I : S {
  fn discard[X](x) { T }
  fn b { discard[B](T) }
}
Library Contradiction {
  use S;
  data Never { }
  law ok: discard[R](Mk) == discard[R](Mk) { refl }
}
```

- S + I は受理され、核の2項目 `I.discard[S.B]`、`I.b` はどちらも本体を持つ。S + Library も受理される。
- 両者の直接接続も、3モジュールの同時検査も `what fills discard does not work at these types`、`discard does not use every value as declared` で失敗する。
- [generic](../Yuta/Surface/Check.lean) は未知の型を資源と情報の両方で試し、片方の成功を許す。情報型 B で使えるこの実装は引数を捨てる。利用側が要求した R で [linkTerm](../Yuta/Surface/Take.lean) が具体化すると、ちょうど1回使うべき値が使われていない。必要な具体化すべてを実装が満たすという条件が要る。

### 名前、表の合併、型の穴

```yuta
Spec S { data State; fn start: State; }
Impl Contradiction : S {
  data Never { K; }
  data State { Start; }
  fn start { Start }
}
Library Contradiction {
  use S;
  data Never { }
  law ok: start == start { refl }
}
```

S + Impl は受理され全項目に本体がある。S + Library も受理される。直接接続では `Contradiction.Never has two different meanings`、全ソースを一緒に読むと `module Contradiction appears twice` となる。生成名は探索時の入力に対して新鮮でも、後で足す実装に対しては衝突し得る。実装を `Impl I` とし、実装側に `Never` を置かない対照例では直接接続に成功し、出力が完成する。

表層の名前と核のキーは区別した。[Kernel.closed](../Yuta/Surface/Kernel.lean) は形などのハッシュをキーに含める。上の直接接続の失敗は表層の `linkType` による。核の [union](../Yuta/Kernel/OneContext/Tables.lean) は共通キーでは宣言と `need` の一致を要求する。成功すれば両側の `Larger` が得られる。新しい空の族を加えること自体に問題はない。型の穴には `linkType` が埋める型の項目を用意することもある。生の I と空の充足リストだけではこの処理は得られない。

### 部品の省略と番号

[前回の対照例](HolesConflictResult2.md) の `spec`、`impl`、`client` も再検査した。I は `Extra` と補助関数を追加する。

| 入力 | 核の項目数 | 族数 | 全項目に本体あり | 接続履歴の `part.spec` |
|---|---:|---:|---|---|
| S | 2 | 1 | いいえ | `[]` |
| S + I | 3 | 2 | はい | `[some "S"]` |
| S + Client | 3 | 3 | いいえ | `[]` |
| S + I + Client | 6 | 4 | はい | `[some "S", none]` |

この例の直接接続も完成した。`splitParts` と `link` は他の利用者がいない部品を省ける。S + I の成功履歴から、追加した利用側に対する `Linked` は取り出せない。そこで宣言列、表、番号の同一性を前提にせず、C の実際の宣言列からのリンクと合併後の表を使った。

## 2. 核の証明

[Module.lean](../Yuta/Kernel/OneContext/Module.lean) の `Built.consistent` の近くに、代入先が空の文脈である場合の共通定理を置いた。

```lean
theorem noClosedMap {d : Sig} (K : Declared d) (cl : d.holes = []) {g s}
    (maps : Maps d s g []) {key f xs t} (found : d.find key = some f)
    (empty : f.shape.rows = []) (j : Types d g t (.fam key xs)) : False
```

`substitution K.tidy j maps` と `runFam` で同じ族の閉じた項を得る。添字は代入に伴って変わってよい。`K.consistent` がこれを排除する。表の穴がないことと、宣言列が `Whole` であることは別の条件である。

[Tables.lean](../Yuta/Kernel/OneContext/Tables.lean) の `Linked.term` の隣に次を置いた。

```lean
theorem Linked.conflict (T : Table D) (K : Declared D.sig) {is}
    (l : Linked D is) (w : Whole l.out.items)
    {key g xs t} (found : D.sig.find key = some g) (empty : g.shape.rows = [])
    (j : Types D.sig (scope is).ctx t (.fam key xs)) : False
```

- `Linked.values` が `l.ext` と `wholeCtx w` から閉じた型付き代入を取り出す。[Parts.lean](../Yuta/Surface/Parts.lean) の `Reread.linkedEntry` はこの結論を受け取る。
- 逐次充足には `Filling.maps` が各段階の代入を合成する。`Filling.conflictOfTypes` は `wholeCtx w` で代入先を閉じ、同じ `noClosedMap` を使う。`Filling.conflict` はその特殊例である。1つの変数を置換する `plugTyped` と、名前の展開が一致する `plugBind` も既存の充足処理と共有した。
- `Filling` だけでは追加宣言や改名を扱えない。一方、型付けだけの逐次充足に `Linked` が持つ使用量の証拠まで要求する必要はない。そこで両者に共通する `Maps` を選んだ。使用量も保存する元の `Filling.term` は `Built.fill` を使う。

## 3. 受理から表示まで

1. [Conflict.lean](../Yuta/Surface/Conflict.lean) は従来どおりプログラムを再解析し、[certify build](../Yuta/Surface/Approval.lean) に通す。その直後に `Kernel.emptyLaw?` を追加した。対象名のレベルから宣言列を引き、本体付きで型が直接 `.fam key xs` であることと、実際の族の行が空であることを確認する。名前の文字列だけから空性を推論しない。
2. `Built.inhabitedFamily` はその宣言の `ItemOK.body` の型付けを使う。後続の本体付き宣言は文脈を変えず、後続の穴には弱化を使う。最新の宣言である必要はない。得た存在証明を `Contradiction.refuted : checked.world.env.kernel.ProvesEmpty` に保存する。証拠の取得に失敗した候補は表示しない。受理規則、探索の手順、[CLI の表示処理](../Yuta/Surface/Main.lean) は変えていない。
3. `Kernel.ProvesEmpty.notWhole` は任意の `Log L`、`Larger C.fams L`、`Linked L C.module.items` に使える。`Larger.find` と `typesGrow` で空の族と型付けを同じ拡大表へ運び、`Log.tabled.table` の `Declared` と `Table` を使って `Linked.conflict` に渡す。
4. `Kernel.linkConflict` は `d.link p fills rename act = some out` から合併と核の `linkAll` の成功を取り出す。最後の名前登録の畳み込みが宣言列を保存することも示した。`Surface.linkAllConflict` は表層の `.ok` からこの成功を取り出す。最後に `Contradiction.noCompletion` が接続先と出力を量化する。探索がどの手順で項を発見したかは使わない。

[HolesConflictClaims.lean](HolesConflictClaims.lean) は元の命題の参照、[HolesConflictProof.lean](HolesConflictProof.lean) は公理の検査だけにした。研究用ファイルには定理の再定義を残していない。

## 4. 前提の実測

[Resource.yuta](scripts/holes-conflict/Resource.yuta) は `give` から取り出した同じ資源を `bad(t1, t1)` に渡す。`--fill` は今回も `contradiction: nothing can satisfy S.give, S.bad together` を出し、終了コードは1だった。`single` は次の1引数の法則を使う。引数を持つのは `bad` で、最終目標 `no` は引数を持たない。

```yuta
Spec S { data B { T; F; } type R { Mk; } law bad(once r: R): T == F; }
```

| 入力 | `no` のモード | 本体と登録名の `termR` | 通常検査後の `emptyLaw?` | 拡大表での核リンク |
|---|---|---|---|---|
| plain | `.pass .reuse` | 両方成功 | 成功 | 成功、穴あり |
| single | `.index` | 両方失敗 | 成功 | 成功、穴あり |
| Resource.yuta | `.index` | 両方失敗 | 成功 | 成功、穴あり |

`inspectLaw` は出力の Library を再解析し、`certify (built true)` の結果からも証拠を得る。`openLink` は別に受理した `Library Support { data Extra { K; } }` と表を合併し、族数が実際に増えたことを確認する。充足指定を空にして核の `linkAll` を実行し、`Table`、`Declared`、族の検索成功、空の行、`Types`、`Linked` と出力の `¬ Whole` を持つ証人を返した。全前提を同時に満たすと矛盾するため、ここで実例を作れるのは `Whole` 以外の部分である。

本体のない `law no: Never;` と、空の `State` で実装できる `fn no(x: State): Never` は、名前の登録を確認した上でどちらも証拠取得に失敗した。複数ファイルにまたがる `Base.one` と `Extra.two`、一部の穴だけを埋めた実装の検査も再実行した。

## 5. 検証

```sh
LEAN_NUM_THREADS=1 lake build Yuta yuta Tests
export LEAN_PATH="$PWD/.lake/build/lib/lean"
for f in research/HolesConflict*.lean; do lean -j1 "$f" || exit 1; done
export TMPDIR="$PWD/research/scripts/holes-conflict" PYTHONDONTWRITEBYTECODE=1
python3 Tests/conflict.py
python3 Tests/search.py
python3 Tests/layers.py
```

- ビルドは成功（485 jobs）。既存の警告あり。研究用の Lean 4ファイルも成功し、`HolesConflictChecks.lean` の25個の `#guard` が通った。
- `Tests/conflict.py` は成功。1法則 4/4、2法則 5/5、段階的な推論 3/3、帰納法 2/2、改変例 5/5。未検出予定の2件、整合例4件、既存の12仕様では表示なし。
- `Tests/search.py` は成功。各60件で、生成は矛盾22件・完成38件、交換は受理26件・拒否34件、比較は同値1件・比較不能32件・強い1件・弱い1件・未決25件。
- `Tests/layers.py` は成功。

[HolesConflictProof.lean](HolesConflictProof.lean) の `#print axioms` の出力は次のとおり。

```text
'OneContext.plugTyped' depends on axioms: [propext, Classical.choice, Quot.sound]
'OneContext.Built.inhabitedFamily' depends on axioms: [propext, Classical.choice, Quot.sound]
'OneContext.noClosedMap' depends on axioms: [propext, Classical.choice, Quot.sound]
'OneContext.Filling.term' depends on axioms: [propext, Classical.choice, Quot.sound]
'OneContext.Filling.maps' depends on axioms: [propext, Classical.choice, Quot.sound]
'OneContext.Filling.conflictOfTypes' depends on axioms: [propext, Classical.choice, Quot.sound]
'OneContext.Filling.conflict' depends on axioms: [propext, Classical.choice, Quot.sound]
'OneContext.Linked.values' depends on axioms: [propext, Classical.choice, Quot.sound]
'OneContext.Linked.conflict' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Kernel.emptyLaw?' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Kernel.ProvesEmpty.notWhole' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Kernel.linkConflict' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.linkAllConflict' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Contradiction.noCompletion' depends on axioms: [propext, Classical.choice, Quot.sound]
```
