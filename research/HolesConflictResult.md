# 穴を残して示した矛盾と、仕様を埋められる範囲

## 結論

[HolesConflictProof.lean](HolesConflictProof.lean) で `HolesConflictClaims.lean` の2文を変更せずに証明した。空の族の項が受理されたなら、**その文脈から `Filling` で到達できる `Whole` な文脈は存在しない**。部分的な穴埋めが可能な例もある。探索で項が見つからなかった場合については何も言わない。

反例を先に探した。2文への反例はなかったが、「受理された部品の接続結果はすべて元の文脈の `Filling` である」には反例があった。補助宣言や名前の付け替えを含む接続について、補足の `Linked.conflict` も証明した。いずれも核の定理であり、CLI の全経路への適用は残る。

## 前提を満たすプログラム

[Conflict.yuta](scripts/holes-conflict/Conflict.yuta) は次のとおり。

```yuta
Spec Clash {
  data Never { }
  data A;
  fn a: A;
  law deny(x: A): Never;
}

Library Client {
  use Clash;
  law impossible: Never { deny(a) }
}
```

`yuta research/scripts/holes-conflict/Conflict.yuta` は `checked, open: Clash.A, Clash.a, Clash.deny` と表示した。空の族を直接穴として要求せず、未知の型の値とそれを否定する法則を組み合わせた。

[HolesConflictExamples.lean](HolesConflictExamples.lean) の `witness` は全体を `Surface.accept` に通して `Client.impossible` の本体を取得し、次に **Spec だけ**を独立に検査する。新しい順に `[deny, a, A]` が並び、取り出した本体は `.app (.var 0) (.var 1)` になる。法則自身はこの文脈にない。`Kernel.entry` で解決した族のキーを使い、`termR` でこの項を再検査した。

- `#guard witness.isSome` が通った。成功時には `Table D`、`Param.Declared D.sig`、`Built D is`、`¬ Whole is`、族の検索結果、行が空であること、ある `u` についての `TermOK` の証拠をまとめて返す。これは具体例を実行して確認するテストで、一般定理の証明はこの計算に依存しない。
- `.copied` の穴 `A` に `Never` を入れる一段も `itemR` が受理した。`late = [deny, a]` とすれば `Filling.refl` の後に `step` が使える。まだ `a : Never` が残る。`Whole` を外して矛盾を主張すると、この例が反例になる。
- `conflict` の全前提を同時に満たす例は、結論が `False` なので存在しない。ここで実現したのは開いた側の前提である。矛盾のない別の例で、空でない手順と `Whole` の両立も確認した。

## 反例の探し方と結果

### 依存、名前、使用量

`Filling.step` の `js` は対象より古い宣言、`late` は新しい宣言である。穴を埋める順と宣言順は別である。

- `HoleConflict.stages` では、再利用できる `x` と線形の `y` をともに `.univ 1` の穴とした。先に `y := x`、次に `x := .univ 0` とした。最初の段は `late = []`、次の段は `late = [y := x]` になる。3段階とも項 `y` を受理し、最後は全項目に本体がある。既知の大域名 `x` は `.var 0` に変わり、未登録の `missing` は拒否された。核の `Table.closed` は署名側の未解決な大域定数を許さない。
- 相互に相手の値をそのまま要求する循環は、この固定順の `js` には書けない。下の `Helper.yuta` で `y` の本体を `x` にすると循環呼び出しで拒否された。`Clash` に `A` と `a` を実装し、`deny` の証明に `Client.impossible` を使う試みも `deny depends on itself` で拒否された。
- `usage` では、線形の穴を一度使う項は通り、無視する項と再利用可能な定義への取り込みは落ちた。`.pass .reuse` に変えると3件とも通った。項の `Budget` と宣言本体の `Reusable` は別の検査である。[Walk.lean](../Yuta/Kernel/OneContext/Walk.lean) の `push_iff` により、同じ文脈と同じ宣言なら `ItemOK` は `Module.push` の成功と同値である。[Tables.lean](../Yuta/Kernel/OneContext/Tables.lean) の `Linked.fill` も、接続先の変数を本体とする `ItemOK` を型、`Gives`、必要な `Reusable` から作る。

### 空の型の表し方

- 判定は名前に依存しない。`found` はそのキーの実際の宣言と `g` を結び付け、`none` は族全体の構築子が0個であることを要求する。`xs` は任意で、添字があってもよい。
- `data Never { Hit; }` で `a := Hit` を与えると、`law ok: Never { a }` を含めて受理された。`data Never;` と書いて実装で `Hit` を足した場合も通った。前者には構築子があり、後者は型の穴である。名前や非公開であることから空とは言えない。
- `data Bit { Off; On; }` と `data Never(b: Bit) { Possible: Never(On); }` では `Never(Off)` に該当する行がなくても族全体には1行ある。`none` は成立しない。`fn a: Never(Off);` の下で、別に `data Void { }` を置き `law impossible: Void { match a { } }` と書くと受理された。このときは `Void` に定理を適用できる。

### 補助宣言と接続

[Helper.yuta](scripts/holes-conflict/Helper.yuta) の Spec は `x`、`y` の順で要求する。実装は `x := helper(y)`、`y := U` と補助関数 `helper` を与える。`--run Use.read` の結果は `U`。`linkSizes` で、Spec と利用側だけなら核の宣言は3個、実装込みなら6個で全てに本体があると確認した。

`Filling` はどの段でもリスト長、位置、モード、書かれた型、既存の本体を保つ。途中に補助宣言を挿入したり、参照先を付け替えたりはできない。この例の3個から6個への変化は表せない。補助関数を展開して別の実装を作れるかどうかは、この反例の論点に影響しない。

補足の `Linked.conflict` は、`Table D`、`Declared D.sig`、`l : Linked D is`、`Whole l.out.items` と元の `found`、`none`、`ok` から `False` を示す。`l.ext` の途中のスコープに `Follows.term` で項を移す。`Wide.ctx` によりその変数文脈は接続結果と等しく、既に空である。したがって `Linked.term` で追加の名前を含む使用量まで移すときの `Fits m 0` は不要である。

## 証明した文と公理

```lean
theorem Filling.term (T : Table D) {is js} (h : Built D is) (f : Filling D is js) {x A u}
    (ok : TermOK D (scope is) x A u) : Built D js ∧ TermOK D (scope js) x A u

theorem Filling.conflict (T : Table D) (K : _root_.Param.Declared D.sig) {is js} (h : Built D is) (f : Filling D is js) (w : Whole js)
    {key g xs t u} (found : D.sig.find key = some g) (none : g.shape.rows = [])
    (ok : TermOK D (scope is) t (.fam key xs) u) : False
```

指定の2定理では `Filling.term` だけを `f` で帰納した。`refl` は元の証拠を返す。`step` では `Built.fill` の結果の両方を使い、`Built` を得ると同時に `Follows.term` で同じ `x, A, u` を保つ。これは `TermOK.fill` の内部と同じ処理である。各段で展開後の項や型が同じとは主張していない。`Filling.conflict` は第1の定理を空の族に特殊化し、`Built.consistent` に渡す1行で済んだ。

**前提の強さ**も別に検証した。`term` は `refl` でも `Built` を返すため、初期文脈の正しさが必要である。たとえば、存在しない変数を型に書いた未使用の再利用可能な穴があっても、定数項 `.univ 0 : .univ 1` 自体の `TermOK` は成立する。一方、矛盾だけなら `Built D is` を外せる。補足の `Filling.conflictOfTypes` は `K`、`D.sig.holes = []`、`f`、`w`、`found`、`none` と、変数文脈での `Param.Types D.sig (scope is).ctx t (.fam key xs)` だけを要求する。元の `ok.typed` は `atFam` でこの形になる。各段の本体の型付けから `Param.Maps` を作り、代入した項と添字の存在だけを運ぶ。したがって矛盾の導出には `Table` のうち `closed` だけで足り、元の項の使用量の証拠も省ける。`Filling.step` 自体の条件は両方の証明で共通である。

`#print axioms` の実出力は以下のとおり。

```text
'OneContext.Filling.term' depends on axioms: [propext, Classical.choice, Quot.sound]
'OneContext.Filling.conflict' depends on axioms: [propext, Classical.choice, Quot.sound]
'OneContext.Linked.conflict' depends on axioms: [propext, Classical.choice, Quot.sound]
'OneContext.Filling.conflictOfTypes' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 残ることと置き場所

- この複製の [Main.lean](../Yuta/Surface/Main.lean) の `fill` には、README にある「この仕様を満たすものはない」という表示分岐がない。`Conflict.yuta --fill` は型 `A` の選択を求めた。型の穴を具体型に替えた例では `nothing found` だった。どちらも矛盾の証明を返した結果ではない。
- [Kernel.link](../Yuta/Surface/Kernel.lean) は表を合併してから `linkAll` を呼ぶ。表が広がる場合は `Larger.find` と `TermOK.grow` で前提を合併後の表へ移せる。表示まで保証するには、探索が得た項を該当する Spec の文脈で検査し、対象とする全実装についてその文脈からの閉じた接続が得られることを示す必要がある。今回、ソースからその対応を作る一般定理や探索の完全性は証明していない。
- 本体への移植先は [Module.lean](../Yuta/Kernel/OneContext/Module.lean) の `Built.consistent` 直後に `Filling` と指定の2定理、[Tables.lean](../Yuta/Kernel/OneContext/Tables.lean) の `Linked.term` 直後に `Linked.conflict` が適する。前提を弱めた版は検討用に分けておける。`Yuta/` と元の `HolesConflictClaims.lean` は変更していない。

### 再検査

リポジトリ直下で既存のビルド成果物と Lean 4.37.1 を使い、各コマンドを順番に実行する。`HolesConflictProof.lean` は `HolesConflictClaims.lean` を import せず、同じ定義と文を独立に検査する。

```sh
export LEAN_PATH="$PWD/.lake/build/lib/lean"
lean -j1 research/HolesConflictProof.lean
lean -j1 research/HolesConflictExamples.lean
.lake/build/bin/yuta research/scripts/holes-conflict/Conflict.yuta
.lake/build/bin/yuta research/scripts/holes-conflict/Helper.yuta --run Use.read
```
