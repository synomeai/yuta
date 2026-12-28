# 実行時の表の型と添字の対応

**足した前提はない。** 候補 `Right.Typed11.AllTyped w` は `running w` の全項に、名前を核の文脈に置いた後で宣言の型の導出があるという命題。翻訳と核の検査の成功からの一般証明は未完。追加の検査を入口に挿入していない。

**結論**　型の導出を足しても、関数の添字が同じ原文の値を表すことから、一般の `At` の移送は出ない。等式型を定義域とする関数が反例になる。該当する型を持つ原文は実際に照合が受理した。試した範囲で誤訳の受理は見つからなかった。正しい訳が `refl` で拒否される例がある。

**閉じた文**（名前空間と暗黙引数の一部を省略）

```lean
pushed (h : d.push (.const k b (some t)) = some d') : HasType d t b.ty
preserved (j : HasType d t a) (p : UK3.Star (d.module.scope.at_ (d.entry t)) u) :
  Param.Types d.fams.sig d.module.scope.ctx u (d.module.scope.at_ (d.entry a))
certified (h : (checkAll w).isSome = true) : AllTyped w
expanded (al : Aligned d defs) (j : HasType d t a) : HasType d (expand defs t) a
runningTyped (ok : TableOK w w.defs) (h : Entries w) : AllTyped w
accepted : (Let11.d.push Let11.decl).isSome = true
unplaced {a} : ¬ Param.Types Let11.d.fams.sig [] Let11.term a
visit : ¬ ∀ e ∈ Visit10.v.vars, Param.Types s [] e.2.1 e.2.2
program : ¬ ∀ e ∈ Program10.world.defs, ∃ a, Param.Types s [] e.2 a
dead (D : Declared s) (full : s.holes = []) (h : Subject s L θ t a)
    (H : Here s M L θ v c) (stop : Reason v c a) : DeadEnd s v
noDomain : ¬ (∀ a b, SameType a b → Includes d b a)
noTypedTransport : ¬ (∀ {a b w t u K}, SameType a b →
    Types d [] t a → Types d [] u b → Ev t u →
    (At d M mods K w t a ↔ At d M mods K w u b))
noTransport : ¬ (∀ {a b w t K}, SameType a b →
    (At d M mods K w t a ↔ At d M mods K w t b))
```

**残る文** は実際の入口からの `AllTyped`、型付きの `VisitsRead`、`programBodies`、`Program.right`、証明書との接続。`SameType` による一般の移送は偽。

**全体ビルド** は `LEAN_NUM_THREADS=1 lake build Yuta yuta Tests` が終了値 1。`Yuta/Surface/Compared.lean` の 28 行で `ws = []`、31 行で `ValueIs s (fun x => x = η) M v e a (check deep body a)` が未解決。今回の研究ファイルと `yuta`、`Tests.OneReread`、`Tests.SourceMain` の個別ビルドは成功した。

## 入口

`Typed11.pushed` は `Kernel.push` の成功から `OneContext.push_iff` を通じて `ItemOK.body` を取り出す。型付けの対象は `d.module.scope.at_ (d.entry t)`。名前を文脈の変数に書き換え、族に必要なパラメータを入れ、文脈の定義を代入した項である。`preserved` には核の `Param.multiType` を使った。

`Running11` の `law keep(): N { Z }` と `data Box { Pack(At(keep())); }` では、`running` が `give` の本体を `Pack(Here(Z, Z))` に展開する。名前が残る環境では `UK2.infer` が `At(Z)` と `At(keep)` の違いで失敗する。核の文脈では `checkAll` が成功する。原文と核の結果はともに Z。原文だけ S に替えた照合は拒否。空型からの関数を渡した版も同じで、直接 `f(Z)` を書くと翻訳時に拒否される。

## 核が調べる段階と表の展開

同じ項に見えても、次の三つの検査の対象は異なる。

1. `UK2.infer w.env` は名前が残った項を調べる。上記の `Pack` で失敗する。
2. `Raw11.raw d t = UK3.run d.module.scope.sub (d.entry t)` は名前を核での値にし、書かれている β 赤式を残す。`Raw11.walks` は空の列を使った `Param.walk` と `against` で型を判定し、`Raw11.typed` は成功からその項の導出を返す。実行中の `θ.act` と常に同一という主張はしていない。
3. `Typed11.HasType` は `OneContext.place` の後の型付け。ここでは `(.app (.lam _ _ _ e) x)` は先に `x` を代入してから本体を調べる。`OneContext.walk` の `redexW` へ行く前に `x` 自身も定義域に対して検査される。消える引数にもこの検査がある。

`Let11` は 3 から 2 へ逆向きに戻れない例。核に直接与えた項を略記すると

```text
let A : U₂ = U₁
let x : A = U₀
U₀
```

である。代入後は `U₀ : U₁`。代入前の内側の適用には `U₀ : A` が要るが、変数 `A` と `U₁` は異なる正規形。`Let11.itemOK` で使用条件を含め、`accepted` で実際の `Kernel.push` の成功を証明した。これはパーサーからの例ではない。原文で `let n = Z; let p: n == Z = refl; …` を試すと、翻訳時に両辺の違いで断られる。`n == n` の版は受理された。

`Expansion11` では、`Aligned` を「表で引いた値へ、任意の束縛の深さで、核の文脈に置いた名前から `Star` で進む」とした。`expansion` は全構文の帰納法。関数の頭が展開後に λ になると、`place` は新たな β 簡約をする。展開前から λ なら両側で代入済みなので、本体と引数への帰納法と `starInst` を使う。`Needs.idle` で前に加わる引数も `placeLift` で扱った。`expanded` はここで得た順方向の簡約に `preserved` を適用する。`TableOK.push` で法則の追加を扱い、`runningOK` は実際の `running` の選択と畳み込みを通す。どの法則を選んでもこの部分の証明は共通である。

この定理の入力条件は、既存の表の `TableOK` と、各 `.definition` の元の項の型と名前からの簡約を表す `Entries`。これらを `Program` に仮定していない。`pushed` が保証するのは登録時点であり、最終文脈、特にリンク後にも同じ名前と項が対応するという証明は残る。

- `Terms.lean` の関数登録で通常の本体は既存の表で展開される。`Reread.everything` から呼ぶ `Reread.compare` と `Certify.placing` がそれぞれ `running` を使う。
- `Take.lean` の 132 行付近では元の部品の `defs` にある名前に対して `expand out.defs (act body)` を入れる。`Linking.constant` の `single` の経路では `Env.push` を呼ぶ。ほかは `Env.know` で名前表を作り、核では `Kernel.link` が `OneContext.linkAll` で部品を移す。ここで全項を改めて `push` したという証明は使えない。
- `Certify.ground?` が表について持つのは `Level (θ.glob k) (θ.act t)`。計算して注釈を消した結果の一致である。`cell?` からは核のセルに導出が付く。`said?` は置換後の項への対応に再び `Level` を使う。これだけで任意の展開前の項に導出が付くという推論はしなかった。`read?` は今も `noFn` を検査する。
- `Reread.term` は `local_` の次に型引数なしの `refl` を扱い、期待型を等式として開いて両辺が一致するときに限って構築子を返す。`proofOnly` の法則を `running` が採用しないことと、核がその本体を検査することは別である。`unmoved` は等式の除去で枝が添字を使わないときにその移動を落とす。この操作の根拠は `Ev` であり、一般の `Star` には含めていない。

## 次に要る補題を一つに絞る

入口について次に必要なのは、`Expansion11.FromBuild`。この命題の定義と、それを仮定して全環境の `AllTyped` を得る `fromBuild` は型検査済み。`FromBuild` 自体の証明はない。

```lean
def FromBuild : Prop :=
  ∀ {ms b}, Surface.build ms = .ok b → ∀ w ∈ worlds b, TableOK w w.defs ∧ Entries w
```

`worlds b` は最後の世界、各部品の世界、型引数の試行の世界。`Running11.packed` では `give` の引数を展開した後、`Box` の欄の型にはまだ `keep` がある。この場合を、`keep` の登録時点の型から、`Box` を追加した文脈に移して示す必要がある。この具体例では核の文脈での検査が成功する。`Expansion11.constant` は `Env.constant` の成功から登録時点の型を得る。ここから後の環境変化については、`Entry.lean` の `entryPush` と、部品を移す場合の `linkAll` を通じて名前と型の対応を保つ必要がある。

## 適用と停止

`Reject11.argument` は型変換をまたいで適用の導出から引数の型を取り出す。`noHidden` は `N` の宣言が同じなら、ほかに何を宣言しても、どの文脈でも `Visit10.h` には型が付かないことを示す。理由は `f : E → N` に `Z : N` を渡していること。`One` という名前の宣言がないことには依存しない。`visit` は局所変数、`program` は定義表で同じ例を排除する。`notAllTyped` は `Program10.world` 自体が候補条件を満たさないことも示す。この世界には `M.h` の宣言もない。

局所の条件を置く候補は `Here` の `Good` 側。解釈 `θ` と型と値の両方がある。`In L 0 t` が使っているのは名前の範囲だけなので、そこに導出は加えなかった。`Stop11.Subject` は、型が付いた閉項から観測対象 `θ.act t` まで `Star` で進む証拠を持つ。`Subject.typed` は主部簡約、`Subject.argument` は引数への分解、`Subject.request` は同じフレームでの `TypedRequest` を証明した。`visitBlocked` は `Visit10.h` をこの条件で排除する。

`Stop11.dead` は空の族の消去と、等式の両辺の異なる構築子番号という二つの停止理由を `Reason` にまとめ、対象が `Subject` なら `DeadEnd` を返す。まだ `check … = .error (.never ws)` だけからこの対象を取り出す証明はない。特に `unmoved`、枝の等式、待つ関数を開く操作を一律に核の簡約とみなすことはできない。`AllTyped` を得ても、これだけで19関数の帰納法が終わるわけではない。

## 関数を添字にした実行

`Shift11.lean` は `parse`、`Surface.build`、`everything` を実行する。`generic(ident)` は λ が二つ続いた中で場合分けし、`special()` は二つの λ の間で場合分けする。

- `At(generic(ident))` と `At(special())` の値からそれぞれの欄を読む実行は、原文と核で Z、S が一致した。読む欄を取り替えると両方向とも拒否された。前者を後者の型の値としてそのまま返すと翻訳時に型が合わない。
- 実際の添字を `agree` に渡すと `true`、`facts = [(l,r)]` となった。`agree` は `settle` 後の二つの構築子の番号か欄数が違うとき、またはその再帰比較に失敗したときだけ `false` を返す。そのとき `shapeOf` は `.impossible` を返す。関数の正規形が異なるだけでは枝を落とさない。`absurd` は左右が構築子で番号が違う場合、`armsOf` は空の族の場合に `.never` で止まる。
- `special() == special()` を要求する関数への `refl` は通る。`generic(ident) == special()` を要求する関数に替えると、翻訳と差し替え照合の両方が拒否した。

登録名が等式の引数として実際に現れたのは次の原文である。前の宣言は `Shift11.pre` にある。

```text
fn guard(index f: N -> N -> N): (f == special()) -> N { fn(p) { Z } }
fn test(): N {
  let guarded = guard(fn(y,w) { match y { Z => Z; S => S; } });
  Z
}
```

受理された `let` の右辺の読みは、登録数 1、型 `(x0: $fn0 == special) -> N`。最後の Z を S に替えると照合は拒否。最後を `guarded(refl)` に替えると、翻訳時に等式の両辺が合わない。

**正しい訳を拒否する例**　引数を `fn(y) { match y { Z => fn(w) { Z }; S => fn(w) { S }; } }` とし、最後を `guarded(refl)` とする。翻訳成功、原文の評価も核の実行も Z。照合は `refl between different values` で拒否した。待つ関数名と `special` が `equation` の後にも構文上同じにならない。これを通す変更は加えていない。

## 型の対応の限界

`SameType11` は型のついた小さい署名での検証。`Declared d` を証明し、`Shift` の除去の動機を実際の翻訳と同じ index 束縛で書いた。`leftEv` と `rightEv` で既存の項との対応を確認した。比較する添字には `Joint` で、両側が閉じてそれぞれの型に属し、双方向の `Meets` を満たし、同じ原文の値と全深さで `At` により対応することを求めた。`SameType` は同一の型、添字の型を順に代入する族、Π、組の規則を持つ。署名の族のパラメータ数はすべて 0。宇宙と変数は同一のときに限った。

`Type10` の等式の例は `flip Z` と S の計算を用い、`type10Eq`、`type10EqAt` を証明。データの例は同じ `flip` を両側に置き、`flipAt` と族の規則から `type10Data` を証明した。`tagAt` はこの族で添字を任意に替えられる。どちらも原文の例に対応する小さい署名での証明であり、パーサーから導出を抽出したという主張ではない。

| 場所 | 成り立つこと | 成り立たないこと |
|---|---|---|
| 添字 L と R | 両方とも `N → N → N`。同じ原文の関数に対応し、両方向に `Meets` | `Ev L R` |
| 等式型 `eq L R` と `eq R R` | `SameType`、同じ値と項に対する `At` の同値 | 閉じたメンバーの集合の一致 |
| それぞれを定義域とする `X` と `Y` | `SameType X Y`、両方の型の導出 | 一般の `At` の移送 |

`L = generic ident`、`R = special` と略記した。`empty` は `eq L R` の閉じたメンバーから `Ev L R` を導いて矛盾させる。`reflTyped` と `inhabited` は `eq R R` に導出のあるメンバーを与える。原文が常に Z、核が常に S を返す例では、`X` では検査する引数がないため `At` が成り立つ。`Y` には `reflR` を渡せるので成り立たない。`noTypedTransport` ではさらに、核の二つの項にそれぞれの型での導出があり、注釈を消すと同じになることまで要求している。この反例は移送の文に対するもので、照合が Z から S への翻訳を受理した例ではない。

`Transport11` では成立する一方向の規則を証明した。`Transfers.fam` は族の先頭パラメータが `Ev` なら残りの添字が異なってもよい。`Transfers.pi` は定義域で逆向き、値域で順向きに `At` を運び、さらに新しい定義域の閉じたメンバーを元の定義域で使えること（`Includes`）を使う。`Transfers.sigma` も証明した。`noDomain` はこの `Includes` が `SameType` からは出ないことを示す。`common` は、両側の型付き項が注釈を消す前に共通の簡約先を持てば、主部簡約と型の一意性で `At` の同値が出ることを示す。したがって、関数の添字を任意の代表で置き換える段階で、実際に適用できる引数の情報を失う。これを `Program` の追加前提にはしなかった。

## 検査結果

すべて `LEAN_NUM_THREADS=1` で逐次実行した。

| 検査 | 結果 |
|---|---|
| `lake build Yuta yuta Tests` | 終了値 1。冒頭の2目標 |
| 追加した11モジュール、`yuta`、`Tests.OneReread`、`Tests.SourceMain`、`Tests.SourceGaps`、`Tests.SurfaceNames`、`Tests.SourceSearch` の個別ビルド | 成功。547 jobs |
| `lake env lean --run research/MeaningRereadScan.lean` | `SourceMeaning.programs` の19組で `build` と `everything` 成功。最終環境19個で125項、部品10個で37項、試行36個で334項。延べ496項で `UK2.infer` の型の計算結果が一致し、`Raw11.test` と `Typed11.checkAll` も成功。展開前の定義延べ954件の `checkEntry` が成功し、深さ0の名前と本体を核の文脈に置いた結果はすべて一致。任意の深さの証明ではない |
| `lake env lean --run Tests/OneReread.lean` | 21組、変更検出1727、効果なし42、見逃し0 |
| `lake env lean --run Tests/SourceMain.lean 400` | 既存例は1680呼び出し、法則609件、スキップ18件。生成400本は30544呼び出しと等式127件で相違0。lex 400本は7960呼び出しで相違0、照合の指摘0 |
| `MeaningRereadThirdGap.lean`、`MeaningRereadEtaGap.lean` の `--run` | Third の差し替えは順に拒否、拒否、受理（最後は同じ Z）。Eta の差し替えは拒否。自身の訳はすべて受理 |
| `python3 Tests/one.py` | `one language: passed` |

追加ファイルで実行した `#print axioms` 44件はすべて同じ3公理だった。主な出力を抜粋する。

```text
'Right.Expansion11.runningTyped' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Expansion11.constant' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Expansion11.fromBuild' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Reject11.notAllTyped' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Let11.accepted' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Let11.unplaced' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Transport11.common' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.SameType11.noTypedTransport' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.SameType11.noDomain' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Stop11.visitBlocked' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Stop11.dead' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`Program.right` と `Certify.lean` の入口の公理は未確認。一般定理が閉じていないため旧定理の置換、削除はしていない。

## 変更したファイル

すべて `research/` に新規追加。`MeaningRereadTyped.lean`、`MeaningRereadExpansion.lean`、`MeaningRereadRaw.lean`、`Let11.lean`、`Reject11.lean`、`Stop11.lean`、`SameType11.lean`、`MeaningRereadTransport.lean`、`MeaningRereadRunning.lean`、`Shift11.lean`、`MeaningRereadScan.lean`、本報告 `MeaningRereadTables.md`。核、照合器、受理条件、既存の定理の文には変更なし。
