# 検査木の代表と Program の前提

## 閉じた文、残る文、全体ビルド

**現行の `Program.right` の反例がある。** 定理の文と前提、核、照合器、受理条件は変更していない。
手で作った `Program` であり、実際の翻訳器がこの定義を生成したという例ではない。
`research/Right/Program10.lean` で、空の表、空の facts、局所変数なしで始まる例について次を証明した。
ここで `s` は `Kept3.s`、`marks` は `Retry6.marks`。

```lean
notRightClaim : ¬ RightClaim
program : Program s marks lib views
named : Names v "test" mainInfo
evaluated : Meaning.evalAt lib 12 "M" [] (nm "test") = some (.con "Z" [])
wrongResult (K : Nat) :
  ¬ At s marks lib K (.con "Z" []) (θ.act (.global mainInfo.key)) (θ.act mainInfo.ty)
notRight : ¬ (_root_.Param.Declared s → s.holes = [] →
    Program s marks lib views → views θ c "M" v → Names v "test" mainInfo →
    Meaning.evalAt lib 12 "M" [] (nm "test") = some (.con "Z" []) →
    ∀ K, At s marks lib K (.con "Z" []) (θ.act (.global mainInfo.key)) (θ.act mainInfo.ty))
```

`RightClaim` は `Tests/SourceProof/Programs.lean` の `Program.right` の量化と結論を、ビルドが止まるモジュールに依存せず書いた命題。`notRight` の括弧内は同じ文をこのプログラムに特殊化したもの。`Visit10` でも次を証明した。

```lean
notVisits : ¬ VisitsRead s marks
notBodies : ¬ BodyRule s marks Waiting3.Example.mods (Rests s)
```

**残る文** は `VisitsRead`、`programBodies`、`Program.right`。いずれも現行の前提では偽。
`rightOfVisits` は条件付きのまま。19 関数の一般証明への移行、旧定理の削除は行っていない。

**全体ビルド** は `LEAN_NUM_THREADS=1 lake build Yuta yuta Tests` が終了値 1。
`Yuta.Surface.Compared` の既存の2目標で止まった。`Program.right` 自身の公理は検査できていない。

```text
Yuta/Surface/Compared.lean:28:2   ⊢ ws = []
Yuta/Surface/Compared.lean:31:2   ⊢ ValueIs s (fun x => x = η) M v e a (check deep body a)
```

## どこで止まるか

不足する補題を1つに絞ると、初回の実行で `.never` を解釈する次の文になる。
ここでの定数は `Right.Program10` のもの。必要な前提はすべてこの例で証明済みである。

```lean
∀ ws, Reread.check deep body N v c = .error (.never ws) → Judgement.DeadEnd s v
```

`noDeadEnd` はこの文の否定。`skipped` は `ws = [slot]` で前件を証明する。
後件は `DeadEnd.absurd Kept3.declared rfl` と矛盾する。
`notValueIs : ¬ ValueIs s (· = θ) Plain v c N (check deep body N)` も証明した。
したがって `Compared.lean` の31行目を初期状態に限っても同じ問題がある。

### 2宣言の具体例

以下は手で作った構文木の略記である。空型を E、2構築子の型を N とした。

```text
h(f : E → N) = Z
test() = let Z = h(fn(x) { match x {} }); (fn(x) { x })(Z)
```

1. 原文では h は引数を使わない。test は Z を受け取ってパターンに成功し、末尾の恒等関数から Z を返す。
2. `θ.glob "M.h"` は `constant = λ f. Z`、`θ.glob "M.test"` は S。
   `Program.told` の h の比較には `constant` を渡し、`aux` が成功を示す。
3. 呼び出しを読むときの `world.defs` には `("M.h", Visit10.h)` を置いた。
   この h は `λ f. elim One [[]] motive [Z] (f Z)`。唯一の枝は対象を使わない。
   `Even.drop` により定数関数と `Ev` で等しく、`Defines θ world.defs` が成り立つ。
   関数自身にも `El` がある。しかし One はこの環境に宣言されておらず、
   `untyped {Γ a} : ¬ Judges world.env Γ h a` が成り立つ。内部の適用も E に Z を渡している。
4. 照合は `fn(x) { match x {} }` を E → N の待つ関数 F として登録する。
   Z パターンは対象の値を要求する。One の除去は照合の計算では直ちに消えず、
   `goesOn` が F Z を開く。空の分岐で `.never [slot]` が返り、`everywhere` は
   原文の続きと S の比較をしないまま成功する（`skipped`、`run`）。
   定義を `constant` に戻すと同じ比較は成功しない（`noSkipWithConstant`）。
5. `Rests.done` は `check` が成功したときだけ制約する。この例では、どの状態でも
   末尾まで進むと、期待型なしの無名関数から型を推論するところで失敗する。
   `Visit10.restsAny` は任意の view、型についてこの条件を証明する。
   `Program.told` の全称条件も満たす。末尾の選択はこの条件を満たすためで、
   原文の評価には期待型は要らない。

`Visit10` は同じ h を局所値として使う。`corresponds` は原文の定数関数との `At` を任意の K で示し、
`seen` は `Sees` を満たす。`At` は正しい引数での結果を制約するが、計算が途中で通る
すべての適用について型導出を与えない。`Program10` ではその局所値も不要になった。

**前提の見直し候補** は、実際に展開する定義に核の型導出を要求すること。
この例だけなら `∃ a, Judges world.env [] h a` を課すと排除できる。
実際の環境や展開前の定義からどの導出を運べば一般に十分かは未証明。
`Program` の定義を強めると実質的に前提が変わるので適用していない。
この反例は手で置いた定義に依存する。パーサー、翻訳、核検査を通るプログラムでの誤訳受理は確認していない。

## （ウ）の検査

`Tree10.lean` では検査木の各段を手で核の項にし、`called` と `Ev` を別々に検査した。

| 例 | 代表と検査結果 |
|---|---|
| Pair9 | `pair` は x を開き、両枝で組を作る。Z で開いた組と `Ev`（`pairOpened`）。 |
| Beta9 | `beta` は x を開き、両枝で `λ y : E. Z` を返す。Z で一致（`betaOpened`）。 |
| Retry6 | `flip` は Z と S を入れ替える。表を引き継いだ状態で両入力とも一致（`retryOpened`）。 |
| Empty7 の通常名 | `make` は外の x を捕捉した `inner x` を返す。Z と S のそれぞれで新規登録と、さらに Z に適用した結果を確認（`made`、`captured`）。 |
| Input9 | `empty` は枝なしの除去。中立な引数ではその除去が残る。閉じた E の引数は存在しない。Z を渡すと実行は `.never`、代表の適用は Z と `Ev` で等しくない（`input`、`emptyNeutral`、`emptyAtZ`）。 |

`Order.request` では最初の登録を持ち越す。再試行ごとに2関数を逆順に登録し、
`Order.left` と `Order.right` は番号ごとの本体を検査する。どちらも Z を返し、比較も通る（`Order.complete`）。

### 代入すると除去の位置が変わる

`Shift` の本体は `fn(x,y,w) { match x(y) { Z => Z; S => S; } }`。
x は N → N、y と w は N。登録時には中立な適用 x(y) を `opens` で外へ出せず、w の内側で分岐する。
x に型の付いた恒等関数を実際に渡して読み直すと、要求の対象は y になり、w の外へ出る。
`registered`、`middle`、`last`、`neutral`、`opened`、`escapes` が実行を、
`leaf` と `known` がそれぞれの facts の下での成功を確認する。

```text
generic ident  ↠  λ y. λ w. case y of Z ⇒ Z | S ⇒ S
special        =  λ y. case y of Z ⇒ (λ w. Z) | S ⇒ (λ w. S)
```

中立な q に適用すると、一方は λ、もう一方は q を開く2枝の除去で止まる。
`Drift` の各段でこの違いは保存される。戻り型は定数なので、依存する動機の組み立て以前にこの方式の一般の `Ev` が破れる。

```lean
different : ¬ Ev (.app generic ident) special
agrees : Meets s (arr N A) (.app generic ident) special
transfer {M all K w} (r : At s M all K w special (arr N A)) :
  At s M all K w (.app generic ident) (arr N A)
indices (k : String) (xs ys : List Expr) :
  ¬ Ev (.fam k (.app generic ident :: xs)) (.fam k (special :: ys))
```

このため（ウ）の検査木をそのまま項にする方式を捨てた。任意の代表の存在を否定したわけではない。
（イ）なら `pointwise` と `At.meets` で値については上記の `transfer` が出る。
同じ置き換えを型の添字で行うと、`Ev.ofFam` により `different` と矛盾する。

## （イ）で型に現れる登録名

`Type10.lean` は2本の原文をパーサーに通し、`Surface.build`、`everything` の成功を検査する。
そこから test の let の右辺を取り出して `term` で読み、表の名前が戻り型に実際に出ることを確認した。
等式の例とデータの添字の例の両方で、名前は1個。原文と核の結果も照合した。

```text
accepted, table=[$fn0], type=$fn0(Z) == $fn0(Z)
kernel=Z, source=(some Z)
accepted, table=[$fn0], type=At($fn0)
kernel=Z, source=(some Z)
```

これは登録名が型に現れる実行の存在を示す試験。上の `Shift` の2項を同じ添字に使って誤訳を受理させる例ではない。

## 公理と試験

新しいファイルの `#print axioms` 38件はすべて `[propext, Classical.choice, Quot.sound]`。主な出力を抜粋する。

```text
'Right.Visit10.notBodies' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Visit10.notVisits' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Program10.untyped' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Program10.program' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Program10.notRightClaim' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Program10.notValueIs' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Program10.noDeadEnd' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Tree10.Shift.different' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Tree10.Shift.agrees' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Tree10.Shift.transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Tree10.Shift.indices' depends on axioms: [propext, Classical.choice, Quot.sound]
```

すべて `LEAN_NUM_THREADS=1` で順に実行した。

| コマンド | 結果 |
|---|---|
| `lake build research.Right.Program10 research.Right.Tree10 research.Right.Type10 yuta Tests.OneReread Tests.SourceMain` | 成功、521 jobs。依存先の Visit10 と SourceMeaning を含む。 |
| `lake build Yuta yuta Tests` | 失敗。冒頭の2目標。 |
| `lake env lean --run Tests/OneReread.lean` | 21組。検出1,727件、結果不変42件、見逃し0件。 |
| `lake env lean --run Tests/SourceMain.lean 400` | SourceMeaning は1,680呼び出し、法則609件、不一致0、スキップ18件。生成400本は全件受理、30,544呼び出しと等式127件で不一致0。字句解析400本も全件受理、7,960呼び出しで不一致0。 |
| `lake env lean --run research/MeaningRereadThirdGap.lean` | swapped は順に拒否、拒否、受理。3番目は両側 Z。元の翻訳は3件とも受理。 |
| `lake env lean --run research/MeaningRereadEtaGap.lean` | swapped は拒否、元の翻訳は受理。 |
| `lake env lean --run research/Right/Empty7.lean` | 通常名と空名の両方で Z への差し替えを拒否、S を受理。 |
| `python3 Tests/one.py` | `one language: passed`。一時ファイルは複製内の `.lake/tmp10` に置いた。 |

## 変更ファイル

追加したのは `research/` 以下の5ファイルだけ。

- `Tree10.lean` で各代表の計算、要求の位置、登録順、意味と添字の違いを検査。
- `Type10.lean` で実際の原文から登録名が型に現れる例を検査。
- `Visit10.lean` で局所値を使った `VisitsRead` と `BodyRule` の反例を証明。
- `Program10.lean` で宣言を使った `Program.right` の反例を証明。
- `MeaningRereadTree.md` が本報告。
