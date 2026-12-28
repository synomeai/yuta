# 読みの基本補題と待つ関数の代表

## 閉じた文、残る文、全体ビルド

**未完。** 既存の定理の文と前提、核、照合器、受理条件に変更はない。
19 関数をまとめた最初の候補 `Fundamental` の否定が、型の付いた適用を含む
`Pair9` で証明できた。修正案ではパターンが変数に渡す値を `At` で関係付ける。
この方法で `Pair9` の let と `Retry6` の比較全体は閉じた。全構文への拡張は残る。
パーサーを通った原文で誤訳を受理する例は見つかっていない。

**閉じた主な文**。以下では名前空間、暗黙引数の一部を省略する。
`rightOfVisits` は新しい条件付き補題で、依頼の `Program.right` は未証明。

```lean
Right.Pair9.notFundamental : ¬ Fundamental context 65
Right.Pair9.inputTyped : Judges after.env [] callZ B
Right.Pair9.semanticBind : MatchAt context.D [] pat (.app rep z) B (some result)
Right.Pair9.validLet (K : Nat) :
  At s Retry6.marks Waiting3.Example.mods K get actual outerType
Right.Retry9.complete (sh : Shut u) (j : El s.fams u N) :
  Semantic (lang u) [] (ctx u) src ((interp u).act target) ((interp u).act N)
CheckedVisit.compare (h : CheckedVisit R₀ s M L θ v c Φ e a)
    (ty : IsTy s (One θ) L a) (kt : In L 0 t) :
  ComparedVisit R₀ s M L θ v c Φ e a t (sameBody p name e a t v c)
bodiesOfVisits (D : Declared s) (full : s.holes = [])
    (read : VisitsRead s M) : BodyRule s M all (Rests s)
rightOfVisits (D : Declared s) (full : s.holes = [])
    (read : VisitsRead s M) (P : Program s M all views)
    (vw : views θ c m v) (nm : Names v x f)
    (ev : Meaning.evalAt all N m [] (.name p x ts) = some w) (K : Nat) :
  At s M all K w (θ.act (.global f.key)) (θ.act f.ty)
```

**残る文**。直接意味を示す経路で次に必要な文は第 1 行。
第 2 行は元の導出を作る経路での目標で、直接意味を示す経路では不要。

```lean
(D : Declared s) → s.holes = [] → VisitsRead s M
(D : Declared s) → s.holes = [] → ExtractsNamed s M (Rests s)
programBodies (D : Declared s) (full : s.holes = []) : BodyRule s M all (Rests s)
Program.right (D : Declared s) (full : s.holes = []) (P : Program s M all views)
    (vw : views θ c m v) (nm : Names v x f)
    (ev : Meaning.evalAt all N m [] (.name p x ts) = some w) (K : Nat) :
  At s M all K w (θ.act (.global f.key)) (θ.act f.ty)
```

**全体ビルド**。`lake build Yuta yuta Tests` は失敗。失敗したモジュールは
`Yuta.Surface.Compared`。以下の既存の目標が残り、`Program.right` の公理も未検査。

```text
Yuta/Surface/Compared.lean:28:2   ⊢ ws = []
Yuta/Surface/Compared.lean:31:2   ⊢ ValueIs s (fun x => x = η) M v e a (check deep body a)
```

## 代表を決める時点

最初に二つの実行を紙の上で追った。

- `Retry6` は `h(fn(b) { ... })` で反転関数を登録する。h は引数を使わず、
  tag を開くときに表が渡る。最後の比較対象から、捨てた引数の核の項は取り出せない。
- 通常名の `Empty7` は `make(Z)(Z)` と `make(S)(Z)` を順に開く。内側の
  関数は同じ原文でも捕捉した x が異なる。比較される最終結果は S だけである。

そこで（イ）を選んだ。（ア）の「比較対象を代表にする」という操作ができない登録も両例にある。
まず既存の `Reads` を使って、代表と閉包が対応することを `Represents` とした。
`Expansion.push` は `Origin`、以前の登録名しか参照しないこと、型のメンバーシップ、
`Reads` を積む。同一の `SigMap` が変数、型、等式、値に作用する。
これは各代表を与えたときの関係であり、`Trail` だけからその存在を示す定理はない。

`Fundamental.lean` で 19 関数の文を先に型検査した。`Outcome` は実行結果を一度だけ
調べ、成功なら拡張と事後条件、矛盾なら `DeadEnd`、要求なら `TypedRequest` を返す。
`wrong` と `impossible` に成功の意味を課さない。下記の反例があるので、証明済みの
各帰納段では `Fundamental` 全体を仮定していない。

## 帰納段の範囲

| 関数 | 証明したこと | 残る条件 |
|---|---|---|
| `called` | `fundamentalCalled` で実際の表の要素を引き、保存した環境に型付き引数を足す。`delayedCalled` は部分適用の結果が新規登録になる場合も扱う | 実際の残りの引数列に対する `LambdaAt` または `ReadResidual` |
| `lambda` | 空列は `fundamentalLambdaNil`。非空列は `fundamentalLambda` で `outside`、`opens`、即時の関数、再利用、新規登録を扱う | 本体の `ScopedTrial`。即時に戻す場合は `Clear` な結果の `AtArgument` |
| `function` | 宣言の検索、単相の場合、型実例を複数試す場合、候補の重複除去まで | 候補に対する `apply` の読み |
| `goesOn`、`reached` | `Redex`、`Reduction` に実際に開く呼び出しとその残りの本体を保存 | 再帰先の規則と、たどる適用の引数の型を表す `Focused`、`Path` |
| `check`、`apply` | 型変換と依存する戻り型への代入を含む帰納段 | 子の `term`、残りの `apply`。全状態の `TermRule` は使用可能な定理ではない |
| 残りの 12 関数 | `MatchAt` から let と match の意味保存を証明 | `term`、`bindPat`、`bindAll`、`armsOf`、`type`、`written`、`family_`、`indices`、`params`、`build`、`buildIn`、`fields` の一般の帰納段 |

`ScopedTrial` は本体の成功時と要求時の名前の範囲を扱う。空の型を引数に取る場合、
引数ごとの意味からは構文上の範囲を出せないため分けた。`Deferred` では新規登録のとき
`Origin` と `Trail` を保存し、後で与えるどの適合する代表でも `Advance` になることを示した。
この枝から代表が存在するとは結論していない。`Pair9.delayed` はこの規則を実際の試行に適用する。
既存登録の再利用は `sameWaiting` の成功と `reuseClosure` を使う。

## どの文が成り立たなかったか

### Beta9 と Pair9

`Beta9` では N が Z と S を持ち、E は空である。登録される関数は
`fn(x,y) { match x { Z => Z; S => Z; } }` で型は `N → E → N`。
`other = λx.λy.S` にも `Reads` と `El` があり、どのコストでも原文の関数に
`At` で対応する。E の引数は存在しない。`F Z` を開いた結果は `λy.Z` で、
`other Z` とは `Ev` で等しくない。実行で使った引数は Z で、型は N。
非等価性の証明では両項を同じ Z に適用して構築子の違いを示す。この最後の適用は
E の値を与える実行ではない。

`Residual.observed` が示すのは、捕捉した環境と引数に対応する原文の適用が値 y を
返した場合に、代表の適用と残りの本体の双方が y に `At` で対応すること。
`Redex.observed` は周囲の評価文脈の穴でこれを使う。任意の文脈での `Ev` は要請しない。

`Pair9` は同じ相違を組の第 1 成分に置いた。

```text
make(x) = (fn(y) { match x { Z => Z; S => Z; } }, x)
make    : N → ((E → N) × N)
rep     = λx.(λy.S, x)
let (g, _) = make(Z)
g
```

実際の `lambda 64` で空の表から登録した。`rep` は `Reads` と `El` を満たす。
`inputTyped` は核の型導出、`path` は開く経路の定義域の条件を与える。
`bindPat 65` は g に `λy.Z` を束縛する。`Pattern.conv` が許す変換をすべて剥がしても、
`Pattern.var` からは第 1 成分と g の `Ev` が必要になる。
`impossibleBind` がその否定を示し、`notFundamental` が 19 関数の候補を反証する。
引数の型導出だけではこの問題は消えない。

代わりに `MatchAt` は、照合対象に関係する原文の値をパターンに渡したとき、
返る変数環境が `Values` を満たすことを求める。
`semanticBind`、`runLet`、`evalLet`、`validLet` は上の let でこの方法を検査した。
`Semantic.bind` と `Semantic.casesOf` は任意の本体とその続きに使える。
`Observed` が扱う一つの適用結果から、任意の関連する値を対象とする `ObserveAt` への
一般の移行は未証明。この区別は、待つ適用の観察を組や構築子の下で使うときに残る。

### Input9

`Argument4` の `F : E → N` を実際に登録し、型と本体の双方に対応する代表を与えた。
その後で局所変数 y に `F Z` を手で与えると `Begin` が成り立つ。結果は N のメンバーだが
Z は E に属さない。`notCheck` と `notLambda` は、この任意の局所環境まで許す
`CheckRule S 80`、`LambdaRule S 80` の否定。ここで y を加えた部分は実行で作っていない。
`AtRetry` からの抽出や `Program.right` への反例ではない。
`fundamentalCalled`、`fundamentalLambda`、`fundamentalFunction`、`checkedFirst` は
必要な子の実行に局所化した。全状態を仮定する帰納段をそのまま組み合わせることはできない。

## 実行から結論への接続

`CheckedVisit.compare` が `sameBody` を一度分解して三つの帰結をまとめて与える。
`extractVisits` は `Reads` を返す場合に `fromVisits` を使う。
`semanticVisits` は `Result` を使い、`Covered` の帰納法で `AtRetry.opened` が選ぶ
枝だけを進む。次の文が `ReadVisits.lean` に残した十分条件である。

```lean
def VisitsRead (s : Sig) (M : Marks) :=
  ∀ {v first L θ p name e a t c Φ}, Here s M L θ v first → first.waiting = [] →
    IsTy s (One θ) L a → In L 0 t → Rests s v e a →
    (∀ x f, Names v x f → (x == "refl") = false) →
    AtRetry s M v (sameBody p name e a t) first L θ c Φ →
    Covered (sameBody p name e a t) v c → CheckedVisit Semantic s M L θ v c Φ e a
```

`CheckedVisit` は `check deep e a v c` の結果に対して次を要求する。

- 成功時は結果と等式に表を使わない `Unused`、終了時と同じ next と facts を持つ
  解釈可能な状態、初期解釈の拡張、結果の名前の範囲、原文の `Semantic`。
- `.never` では `DeadEnd`、`.open_` では `TypedRequest`。

初回の成功には `Rests.done` が使える。再試行では `Unused` が常に出るか不明。
結果や等式に登録名が残る場合は `Unused.comparison` が使えないため、比較中に
開いた登録の本体と比較相手を関係付ける補題も必要になる。
`VisitsRead` は十分条件であって、元の定理と同値とは示していない。

`Retry9.checked` は `Retry6` の初回と両再試行でこの条件の結論を直接示した。
最初に tag のメンバーシップを使い、枝では `AtRetry.frame` から tag の等式を戻す。
登録を残したまま成功する両枝とも、結果と等式に登録名は出ない。
`Semantic.discard` が捨てられる引数の代表を不要にする。
`Retry9.complete` は任意の閉じた N のメンバーについて、この実行に
`semanticVisits` を適用したもので、コストや評価の燃料を定数に限定していない。

## 試験とファイル

- `lake build Tests.SourceProof.ReadPatterns research.Right.Pair9 research.Right.Input9 research.Right.Retry9 yuta Tests.OneReread Tests.SourceMeaning` は成功（506 jobs）。
- `lake env lean --run Tests/OneReread.lean` は 21 組で検出 1727、影響なし 42、見逃し 0。
- `lake env lean --run research/MeaningRereadThirdGap.lean` は swapped が順に拒否、拒否、受理。
  最後の例は原文と核がともに Z。own は全件受理。
- `lake env lean --run research/MeaningRereadEtaGap.lean` は swapped を拒否、own を受理。
- `lake env lean --run research/Right/Empty7.lean` は通常名と空文字の両方で核 Z を拒否、核 S を受理。
- `python3 Tests/one.py` は `one language: passed`。一時ファイルは複製内に置いた。
- 追加した本体側のファイルは `Yuta/Surface/` の `Fundamental.lean`、`ReadClosures.lean`、
  `ReadFunction.lean`、`ReadObservation.lean`、`ReadLambda.lean`、`ReadHead.lean`、
  `ReadArguments.lean`、`ReadVisits.lean`、`ReadPatterns.lean`。
- 研究側は `research/` の `Beta9.lean`、`Pair9.lean`、`Input9.lean`、
  `Retry9.lean`、本報告 `MeaningRereadBasics.md`。既存の追跡ファイルに差分はない。
  一般の定理からの置き換えができていないので `Local`、`BodySyntax`、`Applied`、
  `Program.localRight` と `Compared.lean` は残した。

## 公理の検査

ビルドログからファイル位置を除いた `#print axioms` の出力。

```text
'Surface.Reread.Judgement.fundamentalCalled' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Judgement.Expansion.ext' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Judgement.Begin.register' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Judgement.fundamentalLater' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Judgement.fundamentalLambdaNil' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Judgement.trialAt' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Judgement.immediateLambda' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Judgement.fundamentalFunction' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Beta9.asFunction' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Beta9.expansion' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Beta9.notUniform' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Beta9.saved' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Beta9.forced' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Beta9.sameSource' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Beta9.apart' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Judgement.beginBody' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Judgement.Residual.observed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Judgement.fundamentalLambda' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Judgement.delayedCalled' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Judgement.Redex.observed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Judgement.fundamentalGoesOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Judgement.fundamentalReached' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Judgement.checkAt' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Judgement.fundamentalCheck' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Judgement.fundamentalApply' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Judgement.checkedVisitOfRun' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Judgement.checkedFirst' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Judgement.CheckedVisit.compare' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Judgement.extractVisits' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Judgement.semanticVisits' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Judgement.bodiesOfVisits' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Judgement.rightOfVisits' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Judgement.Pattern.observed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Judgement.Semantic.bind' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Judgement.Semantic.casesOf' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Judgement.Semantic.discard' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Pair9.notFundamental' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Pair9.bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Pair9.sameSource' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Pair9.expansion' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Pair9.inputTyped' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Pair9.path' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Pair9.semanticBind' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Pair9.runLet' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Pair9.readLet' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Pair9.validLet' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Pair9.delayed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Input9.forged' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Input9.notCheck' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Input9.notLambda' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Retry9.states' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Retry9.checked' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Retry9.complete' depends on axioms: [propext, Classical.choice, Quot.sound]
```
