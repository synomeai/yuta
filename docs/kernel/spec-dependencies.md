# Spec の充足と検査済みの項が必要とする文脈

## 書き方

```yuta
Spec (I,P) : S {
  data B { L; H; }
  fn f: B;
  law ok: f == f;
}
Spec (I,P) -> S {
  fn f { L }
  law ok { refl }
}
Spec C { use S; fn read: B { f } }
```

`:` で採用し、`->` で提供する。上の提供部分は次の二つにも分けられる。

```yuta
Spec I -> S { fn f { L } }
Spec P -> S(I) { law ok { refl } }
```

関数と法則を同じ名前で提供する場合は `Spec A -> S { fn f { L } law ok { refl } }`
と書き、採用は `Spec A : S` とする。二つの名前を付ける略記だけは
[Parse.lean](../../Yuta/Surface/Parse.lean) の specPair が law とそれ以外に分ける。
同居した use が名前解決を変える場合は、名前を修飾するか、必要な段階だけで import する。
旧キーワードの Impl と Proof は入力時の別名として読み、出力は Spec に統一した。

## 部分充足をつなぐ

```yuta
Spec (A,P,Z) : S {
  data B { L; H; }
  fn f: B;
  fn g: B;
  law ok: f == L;
}
Spec A -> S { fn f { L } }
Spec P -> S(A) { law ok { refl } }
Spec Z -> S(P) { fn g { f } }
```

各段階は同じ Spec で、of が充足対象、via が直前の段階を指す。宣言の種類は
元の穴と照合する。A の後には g と ok が残り、P の後には g だけが残る。
末尾の Z だけで採用しても親をたどれる。途中までのプログラムを検査するには
採用を `Spec P : S` とするか、採用指定を外して Z を削除する。
同じ親の子は別候補で、二重充足や循環は拒否する。

先に P で `f == L` を refl で証明し、後の A で初めて f を L と定義する順序は
一括検査だけでは通り得る。Choose は先行する段階も独立した入力として取り出す。
Recheck.edit の Stage.approved はその入力に対する承認を保持する。
後続の追加時は前の入力が一致すればその承認を再利用できる。同じ仕様を埋める
選択済みの段階は最終的に一組で検査する。別の仕様の充足は独立して再利用できる。

[Link.lean](../../Yuta/Surface/Link.lean) の remainingItems_append は、
二段階で穴を取り除いた結果と連結した列で取り除いた結果の一致を示す。
outstanding_iff は未解決の要求を残さずに済む条件を、残った宣言の仮定だけで
あることと同値にする。本文の `?x` は仮定に含まれない。複数の開いた仕様を
合わせる際は各スコープの検査後に全体を再構築する。

Kernel.project_filling と Kernel.project_exchange は、同一の型族表で
Filling が与えられた場合、共通段階で検査した項を左右の充足に移せることを示す。
ソースの任意の編集がこの前提を満たすことや、両側の計算結果の一致は主張しない。

## どの意味で最小か

[Surface の入口](../../Yuta/Surface/Dependencies.lean) は Kernel.project?。
署名と解決済みの項・注釈を固定する。project_iff で accepts と成功条件が一致する。
すでに CheckedTerm があれば projectCtx を直接呼べる。Lean の Prop に入った証明木は
実行時に消去されるので、判断の添字とスコープから計算し、証明は保存性に使う。

* direct は定義を含む全エントリに対する代入前の自由変数のビット集合。project_selected
  はこの集合に見える名前を絞った後にも使用量込みの CheckedTerm を与える。
* positions は定義を代入した後の未充足の変数番号で、先頭が最新。項と型に現れる変数を
  残し、残した変数の型から必要になる変数も残す。project_ok は番号の必要十分性、
  縮小した文脈の整合性、移した項と注釈の型付けを保証する。

[カーネルの証明](../../Yuta/Kernel/ContextStrengthening.lean) の `Yuta.Minimality.context` がこの閉包の包含順序での最小性を与える。
別の証明を探したり、定義的に等しい式に書き換えたりした場合の最小性は主張しない。
署名の変更、表層名の再解決、実装の差し替えに positions だけを使ってはいけない。
例えば x の型を A から (λ _ => A) X に書き換えると代入後の集合は同じだが、
元の検査には X が要る。名前の解決が変わる場合は direct も再計算する。

## 部分充足と交換

改訂の仕様は `revised r late bs = fillBodies (renamed r late) bs` である。
補充する式はすでに接続先の名前で書かれているため、名前変更は既存の宣言だけに施す。
`Linked.over` は `Prepared.built` と `Built.over` から補充前の宣言列の正しさを導く。
`Linked.revise_filling` は改訂の成功を、この開いた宣言列からの `Filling` に変換する。

`Filling.transport` は一回の代入で保たれる文脈の性質を、何段階の補充にも移す。
`Filling.term` と `Filling.checked` はその特殊化である。`Linked.exchange` は
補充前の接続先で得た一つの `CheckedTerm` を二つの成功した改訂に移す。
利用側で f が B を返すという判断は L と H のどちらでも成立する。

さらに、接続元で検査した項については `Linked.revise_checked_iff` が再受理の必要十分条件を与える。
改訂が成功したとき、接続先で増えたすべての名前が使用量 0 を許すかどうかだけで決まる。
たとえば未使用の線形名を追加すると、穴の実装が L と H のどちらでも元の項は拒否される。
[Revision.lean](../../Tests/OneContext/Revision.lean) で、再検査とこの判定を比較する。

返り値の一致を求める CLI の exchange では f_same が必要で、L と H の間では refl が失敗する。

[回帰テスト](../../Tests/SpecDependencies.lean) は
`lake build Tests.SpecDependencies` で検査できる。
## 編集単位と検査結果

[Recheck.lean](../../Yuta/Surface/Recheck.lean) の `recheck old files .declarations`
または `step files .declarations` で宣言ごとの結果を得る。従来の `.modules` は
モジュールごと、`.program` は選択・リンク済みプログラム全体の検査に使う。

1. 編集後のファイルを読み直し、採用と名前解決をやり直す。検査単位を絞る前に
   load が曖昧さや重複を検出した場合は、元のモジュール単位に戻す。
2. 宣言の型と本体から解決した参照に、以前の検査で同じ解決済み宣言に対して
   記録したカーネルの直接参照を加える。各段階には前の段階と明示的な import が入る。
3. 開いた Spec の各宣言から依存先をたどる。Boundary.exact と Boundary.least は
   このグラフについて到達可能性と包含最小性を証明する。各モジュールのヘッダーと
   use は残す。切り出して解決先が変わる場合は元の入力に戻す。
4. 位置情報も含めて検査入力が一致するときだけ保存済みの結果を再利用する。
   recheck_eq は計画した各入力を accept で検査した結果との一致を保証する。
   以前の参照が保守的に辺を加えることがあり、空のキャッシュと常に同じ計画に
   なることは主張しない。各宣言に対する結果だけで全体の承認を作ることもできない。

S の f と g をそれぞれ C.see と C.other が呼ぶとき、同じ位置で f の本体だけを
変更すると S.f と C.see の検査入力が変わる。両入力に含まれる型宣言がそれぞれの
検査中に読まれることはある。宣言ごとの入力を別々に検査するため、初回検査の
時間や使用メモリが最小になる保証はない。

## 交換で残す証明

[Exchange.lean](../../Yuta/Surface/Exchange.lean) の exchangeDraft は、
従来の settled で省けない操作に対する証明を要求する。exchange は両版を
並べた環境でその要求を読み、未充足の位置がない法則に対して refl を試す。
remaining_iff はこの判定で残る穴を特徴づける。候補は独立に certify で確認し、
成功した証明は生成した Spec に本体として残す。全体の交換を認める前に、
与えられた移行処理や証明を含めたプログラムを改めて検査する。
状態を移す関係や別の補題が必要な場合に、証明が存在しないとは結論しない。

[EditBoundary.lean](../../Tests/EditBoundary.lean) は宣言の削除・参照の変更・
型エラー・曖昧な名前を検査し、二つの定数操作がそれぞれ二値を返す全16通りの
新旧の組について、残った穴と値の違う操作が一致することを確認する。

## 宣言ごとの導出を再接続する

[Derivation.lean](../../Yuta/Surface/Derivation.lean) の Recheck.edit と Session.advance は
ソース全体を受け取る。編集前と編集後のファイルをそれぞれ before, after とすると、
次のように呼べる。

```lean
import Yuta.Surface.Derivation
open Surface

def updateAnswer (before after : String) : Err String := do
  let initial ← Recheck.edit [] [("example",before)]
  let current ← initial.2.advance [("example",after)]
  current.2.world.run "S.x" []
```

Judgment は入力と結果、同じ入力を新たに検査した結果との等式を持つ。
Check は accept の成功と失敗を記録する。Chain は linked が成功したときの
World だけを持つ。両方に同じ Judgment.reuse を使い、ファイル名と位置を含む
入力の一致を要求する。Judgment.agree は同じ入力の結果が一致することを示す。
Judgment.entry から成功時の各エントリの ItemOK を取り出せる。Lean の Prop は実行時に消去
されるので、証明木をシリアライズする必要はない。セッションはメモリ上で保持する。

* **構築**。開いた宣言を単独で検査する。所有する宣言だけに本体を残し、
  依存する関数と法則を仮定に変える。成功すれば、変更後にも同じ仮定が成立する
  範囲でその導出を使える。失敗すれば元の入力を検査し、展開履歴にある本体を
  残して再度小さな境界を試す。成功した入力だけが再接続の対象になる。
* **代入**。未充足の宣言とその依存先から開いた文脈を作る。各仕様の充足を
  その import の下で検査し、依存順に World.substitute で接続する。
  通常の接続ではその結果に照合用の名前の対応を付ける。
* **再利用**。以前と一致する検査入力には保存済みの結果を使う。接続順の先頭から
  一致する部分は Chain をそのまま使い、最初の不一致から後を再接続する。
  Connection.fresh は同じ入力列を新規に accept して接続した結果との一致を示す。
  Session.reread は全体を現在のソースと照合し未解決の要求がないことを示す。

**反例**　f の本体が L のとき、f を仮定に変えると f == L の反射律による証明は
失敗する。同じ仮定の検査にはその失敗を再利用できる。ところが derive がこの記録を
最終結果として選ぶと、本体を使う証明まで拒否する。そこで最初に本体を隠した入力を検査し、
失敗した場合は具体的な入力を試す。

### 展開履歴と必要な仮定

World.unfolds は表層の式と型を処理する expandFor が定義表から実際に置換した
名前を所有宣言ごとに記録する。定義表の本体はすでに展開済みのため、
Report.reads は元の宣言ログからその準備に使った定義もたどる。
カーネル内部の全簡約ステップや失敗して巻き戻された試行のログは含めない。

例として f が L を返すとき、f == f と f == L の具体的な検査はどちらも f を
展開し得る。前者は f の本体を隠しても refl が通る。後者は f の本体が必要になる。
x が f を呼ぶときの x == L には x と f の両方が関わる。
履歴は境界の候補を作るためにだけ使う。履歴が空でも等価性は仮定しない。

### 検査済み文脈と照合

構文の Spec は出所、名前、充足先、宣言列と採用の指定を持つ。
[Link.lean](../../Yuta/Surface/Link.lean) の build と
[Derivation.lean](../../Yuta/Surface/Derivation.lean) の reconnect はいずれも
World を返し、World.substitute で検査済みの文脈に代入する。
表層の Module、Origin、Placed、Built は廃止した。論理核の Yuta.Admission.Module
と Yuta.Admission.Built は引き続き宣言列の型付け導出を保持する。

### 型付け導出から復元できる情報

最終的な宣言列を取り出すときに、どの仮定の下でどの宣言を調べたかという
情報の一部が失われる。[OpenContexts.lean](../../Tests/OpenContexts.lean) の
recoveryLimits は型、使用モード、本体の列を比較して次の例を検査する。

| 同じ宣言列を与える例 | 異なる情報 |
|---|---|
| f[T] と g[A,B] をそれぞれ宣言し、特殊化しない | どちらも空の列だが、検査した多相宣言と未知の型引数が異なる |
| 本体のない S.f を build と allAtOnce で検査する | 同じ仮定を外に公開できるか、今ここで充足すべきかが異なる |
| I と J が同じ値を S.f に提供する | 提供元が異なる。片方の記録をもう片方のソースに流用すると再照合が拒否する |

**核の仮定とソースの義務**　Kernel.isClosed は検査済みの module.scope.ctx が
空かどうかを直接調べる。Kernel.isClosed_iff は既存の Yuta.Admission.wholeCtx と
逆向きの帰納法により、全宣言に本体があることと同値と示す。
実行、再接続、ソース照合と証明書の検査に用いる。型検査中の World.holes は
発見した穴を持つ。構築を終えるときに Requirements.remaining で委譲できる
仮定を取り除き、同じ欄に未充足の義務を残す。World.owed は廃止した。
公開された仮定は引き続き核の文脈に残る。名前付きの穴 ?x は委譲できない。
未完成のときは別の入力の穴を含むこともあり、診断位置や予算は核の宣言列だけからは決まらない。

### 型付け導出の合成履歴

[World.lean](../../Yuta/Surface/World.lean) の World.history は、
再照合に必要な前提を順番に記録する。World.trials と World.parts は廃止した。
World.generics と World.substitutions は同じ履歴から必要な種類だけを順に取り出す関数である。
Reread.Tables も履歴に沿ったヒント列を一つだけ持つ。

Session.history は同じ DerivationStep に、宣言の検査 checked と接続済みの
接頭辞 composed を加えた列である。接続ごとにこの順で対を記録し、現在の
World の前提、独立に検査した段階の記録を続ける。接続中の検査列が要求した
宣言列の順序と重複を保つことは Connection.history に含まれる。
Connection.agree は同じ報告列の接続が成功すれば、使用した過去の履歴によらず
同じ World になることを示す。

World 自身は追加の二種類の引数を Empty に制限する。これで検査対象の中に
検査器への参照を持たずに済む。premises_world は埋め込んだ前提の復元を、
Session.approved は今回の実行用 World と履歴の前提から復元した World が
選択された構築方法で承認されていることを示す。編集時には過去の前提を
直接持ち越さず、今回の入力から構築した結果を再照合する。

**generic**　可視範囲の名前と未知の型で検査した World を持つ。
World.genericKey? は型文脈の末尾に追加された新しい型変数の修飾名から
宣言名を読む。retainTrials_exact はこの射影が成功時に元の識別子と文脈を
順序も含めて復元することを保証する。構築時には元の識別子と一致しなければ拒否する。
再照合には現在のソースから該当する Spec を選ぶ。検査時の Spec の列と識別子を別に保存する必要はない。

**subst**　充足対象、元のソース、開いた検査済み文脈と名前の対応を持つ。
World.destinations は代入元の宣言ログと名前の対応から核の順序で行き先を復元する。
型の仮定は元のスロットを使い、項の仮定は代入先を使う。定義は行き先を持たない。
World.substitute_destinations は成功した代入の行き先と復元結果の一致を示す。
badStep は行き先だけを壊した代入が拒否されることを検査する。Reread.joined は
現在のソースと接続先に照らして復元結果を確認する。増分検査は保存した導出と
入力を照合し、完成した文脈でソースを読み直すため途中の対応表を保持しない。

skip_iff は、充足先を持たず全ての仕様が既に充足対象に含まれる入力だけを
省くことを示す。多相宣言の検査記録はこのときも残す。
[Substitution.lean](../../Yuta/Surface/Substitution.lean) の link_derived は
接続成功時の記録を World.Derived に沿って辿れることを示す。各段階で
World.substitute_context により、その時点の結果に対する型付き代入と、
使用量を保存できる条件を得る。World.core は history を取り除く。
World.run_core はこの射影が World.run の結果を変えないことを示す。
検査前にこの射影を適用してもよいという主張は含まない。

[Reread.lean](../../Yuta/Surface/Reread.lean) の readHistory は各ステップで
ヒントを一つ消費する。generic は型引数を未知として調べる。利用側の本体が
照合済みだという根拠にできるのは subst だけである。genericCoverage は必要な
宣言の網羅性に加え、同じ宣言の別の記録も全て trialFor を満たすことを示す。
異なる文脈で同じ多相宣言を検査することがあるため、識別子だけで重複を排除しない。

link_inputs は実際に選択した代入元の列と記録の順序・回数の一致を示す。
withGenerics_substitutions により多相検査を先頭に加えてもこの列は変わらない。
checked_history は、接続が成功し、そこに多相検査を追加した履歴が再照合を通れば、
多相検査を含む履歴全体に対して World.Derived が成立することを示す。
多相検査の段階では代入先の文脈は変わらない。

**反例と保証の範囲**　historyAudit は多相関数 id と公開された f を使う利用者を検査する。
以前は代入元を逆順にする、二重にする、または片方を落とすといった変更を
ソース再照合だけでは検出できなかった。現在は代入記録が一つでもあれば、
sourceScopes と orderContexts が定める全入力と順番を照合する。
また、代入の後に多相検査を移した場合も拒否する。

全ての代入記録を消すと、完成した文脈だけで照合する経路と見分けがつかない場合がある。
この経路は全体検査と増分検査が使う。再照合の成功だけでは生成経路を確定できない。
[Approval.lean](../../Yuta/Surface/Approval.lean) の Approved.history_unique は
生成関数とソースを固定すると承認された履歴が一意であることを示す。
したがって、元の承認をそのまま短い履歴に移すことはできない。

[OpenContexts.lean](../../Tests/OpenContexts.lean) の hiddenBody は、
S が f の型だけを公開し I が f を L で満たすとき、利用者 C が f == L を
refl で証明しようとする例である。最初に全体を結合するとソース再照合まで
成功する。公開した仮定だけで C を検査するため、通常検査と編集後の再検査は
ともに拒否する。実装の中身も使う比較用の allAtOnce と区別する。

### 多相宣言

Check.generic は多相関数・法則・データ型を未知の型引数で試す。
以前は、記録を全て削除した結果でも、Reread.everything が残った記録だけを調べて
通す場合があった。検査した型引数の一部だけを消す例もあった。
[Reread.lean](../../Yuta/Surface/Reread.lean) の generic は、再照合の成功から
各多相宣言について元の宣言を含むスコープと未知の型引数の記録が存在することを
導く。構築子のある多相データ型では、対応する型のインスタンスも確認する。
Session.generic はこの共通の定理を使う。全ての具体的な型での実行までは主張しない。

[OpenContexts.lean](../../Tests/OpenContexts.lean) は提供側だけで完結する場合と
利用側も接続する場合について、記録の削除、スコープや検査結果の差し替え、
型引数や型インスタンスの欠落を検査する。
[SpecStages.lean](../../Tests/SpecStages.lean) は充足の追加と取り消し、多相宣言の
再利用、後の定義に依存する証明、型引数の数の不一致などを検査する。

### 開いた文脈への代入

[Substitution.lean](../../Yuta/Surface/Substitution.lean) で
[UK-H64 の結果](../../research/Four/Link.lean) を開いた出力に拡張した。
Linked.openMap は、宣言を名前で移してから本体を展開する結果と、先に展開してから
仮定に型付き代入を施す結果が全ての項で同じと示す。Linked.composeMap は、同じ
型族表の下でさらに別の型付き代入を合成できることを示す。

World.substitute_context は、実際の接続が成功すると、元の文脈から結果の文脈への
型付き代入が存在することを示す。元の使用量を移したまま項の判断が成立する
必要十分条件は、名前の対応に含まれない各位置で使用ゼロが許されること。
既存の Extends.term_iff を使って証明した。Judgment.instanceOf は、二つ目以降の
接続結果について、最後に接続した検査済み入力との間にこの関係を与える。

[OpenContexts.lean](../../Tests/OpenContexts.lean) は宣言列を保って公開名を交換すると
同じ名前での実行結果が変わる例を含む。名前の解決先や採用経路を捨てて
宣言列だけで再利用を判定することはできない。未使用の線形変数を追加したときの
反例も同じファイルにある。

### 空の履歴からの通常検証

CLI の検査と `run` は `(certify (reconnect []) ms).map release` から直接
`CheckedWorld` を得る。`verify_checked` は、任意の履歴について
`verify` の結果から `Session.checked` を取り出す場合と、診断も含めて一致することを示す。
接続時の検査記録は作るが、次回の編集用に `worldSteps` を追加してセッションを組み立てる必要はない。

編集時は `verify` に前回の履歴を渡す。`Recheck.ordinary` は比較の基準となる
`verify []` である。`verify_eq` は任意の履歴 old について

```lean
(verify old ms).map Session.restore =
  (certify (reconnect old) ms).map Subtype.val
```

を示す。失敗時はエラーも一致する。接続やソース再照合の失敗から別の
ビルドで受理し直す経路はない。CLI は未充足の穴や診断を表示するために
ソースを再度調べることがある。セッションは CLI 呼び出しをまたいで保存しない。

**分割の反例**　相互再帰する even と odd を別々に検査し、相手の本体を
仮定に変えると、接続後も仮定が残ることがある。また単独の多相宣言を接続する
最初の段階で World.core だけを残すと、全体の再照合に必要な履歴を失う。
linked_single は一つの入力を接続した結果が履歴を含めて accept と一致することを示す。

planComposition は検査に先立って単位を決める。sharedScope は名前解決後の
直接依存先から Boundary.retain をたどり、元の関数に戻る経路を調べる。
再帰関数、抽象・添字付き・多相のデータ型、複合型の引数、充足側の外部参照が
あるときは共通の文脈を保持する。独立した Spec だけなら対象の Spec ごとに、
import や充足が絡む場合には選択した入力全体を一つの判断として検査する。
この場合も履歴への記録と再利用、接続、最終照合を通る。

### 検証結果の履歴独立性

[Derivation.lean](../../Yuta/Surface/Derivation.lean) の verify_independent は
任意の履歴とソースについて次を証明する。

```lean
theorem verify_independent (old : History) (ms : List Spec) :
    (verify old ms).map Session.restore = (verify [] ms).map Session.restore
```

成功時には多相検査と代入の前提を含む World 全体が等しい。失敗時には
エラー文字列も等しい。再利用回数や報告の reused フラグは比較に含めない。
履歴の並び、重複、過去のセッションからの到達可能性に仮定は置かない。
History に格納する個々の判断は型により妥当性が保証される。

以前の derive は履歴で先に見つかった成功例を選んだ。f == f に対して
具体的な判断を先に保存すると、空の履歴では不要な f が展開記録に現れた。
現在は planComposition が現在のソースから分割を決め、derive は決まった順に
候補を調べる。個々の候補は入力が一致すれば再利用する。reports_eq により
判断の列が一致する。connect_eq は途中の失敗が後続の接続で変わらないことと
Connection.fresh から、再利用時も新規接続と同じ結果になることを示す。
この二つから reconnect_independent を得て verify_eq を適用する。

### モジュラー検証の分割独立性

[Partition.lean](../../Yuta/Surface/Partition.lean) の Partition は入力列 xs に対し、
連結すれば xs に戻るブロック列を返す。各要素の出現回数と順序を保つ。
空のブロックも許す。例えば Partition.cut [1,2] は先頭の一件、次の二件、残りに分ける。
どの境界で区切るかは入力に依存してよい。

| 層 | 定理 | 保存するもの |
|---|---|---|
| 型付け導出 | Yuta.Admission.Built.partition_iff | 一括の Built と各ブロックの BlockOK の必要十分条件 |
| カーネル | Env.partition_eq | 任意の初期環境からの checkChunk の結果。失敗も含む |
| 充足の検査 | splitting_independent | 複数の充足先を検査したときの途中の Steps と最終結果 |
| 従来の検証 | accept_independent | acceptBy p と accept の関数としての等式 |
| 宣言の検査 | modular_independent | ブロックごとの履歴と接続履歴によらず ordinary が復元する World またはエラー |

型付け導出の宣言列は新しい順に並ぶ。各ブロックの宣言は、そのブロック内の
古い宣言と後続ブロックにある古い宣言を合わせた文脈で検査する。
Built.append_iff を繰り返すと任意個のブロックに分けられる。実行する検査器では
古い順に Env を渡す。成功した前半は resume_eq で接続し、失敗した前半には
後半を適用しない。

[Link.lean](../../Yuta/Surface/Link.lean) の checkScope は共通の開いた文脈と
自分の import だけを使う。隣の充足先の検査結果を見ずに各ブロックを検査し、
元の順でまとめてから既存の接続と照合を行う。宣言単位の modular では、
planComposition が選んだ文脈の列と利用側の宣言列をそれぞれ分割する。
グループごとに異なる履歴を使える。block_facts が判断列の一致を示し、
既存の connect_eq と最終照合を共通に使う。

```lean
theorem modular_independent (p : Partition Job) (saved : List Job → History)
    (links : History) (ms : List Spec) :
    modular p saved links ms = (ordinary ms).map Session.restore
```

**反例と境界**　[Tests/Partition.lean](../../Tests/Partition.lean) は次の二つを区別する。

* S の f を実装 I が L で満たす。利用側が S だけを import したとき、
  f == L は refl では証明できない。allAtOnce で I の本体まで公開すると
  再照合を含めて成功する。公開範囲の変更は上の分割に含まれない。
* 同じ状況で利用側が x = f を定義すると、accept と ordinary はどちらも
  x に L を返す。復元した World の代入記録は前者が二件、後者がゼロ件である。
  二つの検査器の World の無条件の等式には反例がある。分割前の計画が
  ソース全体を一つの前提にする SingleScope の場合、modular_accept は
  accept との直接の一致も保証する。

### 独立な宣言の順序交換と並列検査

[Reorder.lean](../../Yuta/Kernel/Reorder.lean) は同じ base で個別に
ItemOK を満たす二宣言を交換する。カーネルのリストは新しい順で、pairOver base a b
では先に b を追加し、a の参照を一つずらしてから追加する。交換後には後続の
宣言の参照も Ren.exchange で入れ替える。両方が仮定なら型文脈の二つの位置も
交換する。片方以上が定義なら、仮定だけを収める型文脈の位置は変わらない。
Built.exchange_iff は Built.over と交換を二度行うと元に戻る性質から従う。
TermOK.exchange は項・型・使用量を一緒に移す。Reorders.built_iff はこれを
有限回の交換に拡張する。

[Topological.lean](../../Yuta/Kernel/Topological.lean) では、辺を前提から
利用者に向け、宣言を古い順に並べる。独立な二頂点とは、相異なり、双方への
有向経路がない二頂点である。Topological.iff_swaps は、一つのトポロジカル順序から
独立な隣接交換で到達できる列が、同じ頂点のトポロジカル順序全体に一致することを示す。
目標列の先頭を現在の列で探して左へ移す。追い越す各頂点との間の経路は、
一方向を現在の順序が、逆方向を目標の順序が排除する。残りの列にも同じ操作を行う。

Topological.built_iff はこの定理をカーネルに接続する。Realizes は、同じ頂点集合の
各交換について共通の base、独立な二つの ItemOK、後続の宣言の正しい参照変更を
要求する。ソースの依存抽出が任意の入力でこの条件を満たすことは未証明である。
宣言名の一致だけでは位置による参照の保存は分からない。

[Parallel.lean](../../Yuta/Surface/Parallel.lean) と Recheck.parallel は各ブロックの
入力文脈を事前に固定する。Schedule.pick の順に Task.spawn し、Schedule.slot で
元の位置に結果を戻す。各ブロックが必要な入力をすでに持つため、タスクの起動順に
依存制約は要らない。代入とソース再照合は検査計画の順に進める。
parallel_independent は任意の起動順・分割・保存履歴・接続履歴について、
ordinary の復元結果と同じ World または同じエラーを返すことを示す。
これは Lean の純粋な Task の意味論に関する証明であり、実行時の速度や
スレッドの公平性は扱わない。並列版は明示的に呼び出す API である。

[Tests/Parallel.lean](../../Tests/Parallel.lean) は、参照位置を変えずに定義だけを
交換すると別の値に展開される例と、同時に失敗する二つの証明で診断位置が異なる例を含む。
完了順に最初の失敗を選ぶと、通常検証とのエラーの一致を保証できない。

### 限界

個々の前提を検査する accept は引き続き Surface.build を使う。まとまった
入力は内部の一部だけが変わっても判断全体を再検査する。位置が変わっても
再利用しない。具体的な判断だけが保存されている場合、先に開いた判断を
試す費用がかかる。従来の accept との全入力にわたる受理可否の同値性や、
再接続回数の最小性は未証明である。modular_independent の対象は選択済みの List Spec である。過去の依存を加える個別の recheck の計画は対象外である。
fill、compare、exchange の候補生成と検査には各操作の入口が残る。

[Tests/Derivation.lean](../../Tests/Derivation.lean) に再利用、定義変更、証明の失効、
複数モジュールの接続と実行の例がある。

## 交換対象と観測点から境界を決める

[Change.lean](../../Yuta/Surface/Change.lean) の `Session.compareEdit` は、
検査済みセッション、新しいソース、交換する宣言名、保存したい関数・法則名を受け取る。
次の編集に使えるセッションも返す。すでに両側を検査した場合は `Session.change` を使える。

```lean
open Surface Surface.Recheck

def inspectEdit (old new : Sources) : Err (List String) := do
  let a ← edit [] old
  let (c, _) ← a.2.compareEdit new ["S.f"] ["C.see"]
  return c.pending
```

`S.f` が仮定なら、各版でそれを充足する宣言も交換対象に含める。
提供側の `I.f` だけを指定することもできる。選択された宣言について、
指定外の追加・削除・解決後の変更はエラーにする。前段階や代替候補は
従来どおり別途検査する。次の三つの問いでは使う情報が異なる。

- **何が影響し得るか**　各版で解決済み参照、導出の直接入力、展開記録、充足先から提供元への辺を合わせる。
  `before.inside` と `after.inside` は観測点からたどれて、かつ交換対象へ到達できる宣言である。
  `Boundary.slice_iff` はこの両方向を証明する。`imports` はその外側の直接の前提である。
  `imports_least` はこの範囲を固定したときの最小性を、`imports_stable` は前提から交換対象に到達しないことを示す。
- **何を保存するか**　法則なら両版で同じ記述の命題が検査され、未充足でないことを要求する。
  各版の記号で解釈した命題が成り立っても、関数の結果が等しいとは限らない。
  関数なら共有済みのものを除き、指定した結果を直接比較する。
  `Versions.observationTypes_iff` の型依存に従い、境界を渡る状態に移行の条件を生成する。
  `Versions.remaining_iff` の条件で自動証明を試みる。`comparison` は生成した Spec で、
  `pending` はその中の未充足の宣言名である。最終的には `finish` に追加の証明などを渡し、
  両版を含めて `Approved allAtOnce` を取得する。元から残る仮定もここでは充足が必要になる。
- **どこを検査し直したか**　`rechecked` は再利用されなかった主検査の報告名で、
  充足を含む場合は複数宣言がまとまることがある。`stages` は別段階の再検査、`reusedLinks` は再利用した接続数である。
  探索中の試行や比較証明の検査は含めない。`Session.cold` は同じ世界が履歴なしでも承認されることを示す。

[Tests/Change.lean](../../Tests/Change.lean) には、値の変わる関数を参照しても型検査を再利用できる例、
引数を無視するため結果が変わらない例、内部状態が観測型に現れない例がある。
このため依存経路だけで同値や再検査の要否を判定しない。複数の観測結果を一つの補題で
証明できる場合もあり、すべての証明方法にわたる最小性は主張しない。

## 保存したい性質に対する極小性

[Minimal.lean](../../Yuta/Surface/Minimal.lean) の `Surface.Recheck.Minimal` は、
固定した旧版に対し、どの交換を許すか、どの仮定を使えるか、何を保存するかを区別する。
許される交換を W、候補の集合を A、目的を G とする。S ⊆ A が十分であるとは、
W のすべての交換で S の全条件が成り立つなら G も成り立つことである。

- **極小**　S は十分であり、どの真部分集合も十分ではない。
  `witnesses_iff` により、十分な S が極小であることは、S の各条件を一つずつ外したときに
  残りをすべて満たして G を破る交換があることと同値である。
- **最小**　すべての十分な集合に含まれる十分な集合。
  `forced` は候補全体から一つだけ除いて G を破れる条件を集める。
  `forced_iff` と `least_iff` により、この共通部分が十分な場合に限って最小が存在する。
  共通部分が空の場合、何も要求しなくてよいとは限らない。

旧版で f と g がともに真、観測結果が f OR g なら、f の真を保つ案と g の真を保つ案がある。
それぞれ単独の編集しか調べないと、仮定なしで十分に見える。両方が偽になる交換を加えると
この結論は崩れる。[Tests/Minimal.lean](../../Tests/Minimal.lean) の `noLeast` は
真偽値の全域について最小が存在しないことを証明する。同じ例を yuta の実行でも検査する。

### 使い方と各判定の意味

```lean
open Surface Surface.Recheck Surface.Recheck.Minimal

def inspectAlternatives (base : Sources) (edits : List Sources) := do
  let a ← edit [] base
  analyse a.2 edits ["S.f", "S.g"] [⟨"S.either", []⟩]
```

| API | 候補 | 成功の条件 |
|---|---|---|
| `analyse` | 旧版の導出グラフ上にある解決済み宣言の一致と、引数のない公開操作の出力一致 | 指定した呼び出しの表示結果をすべて保存する |
| `declaration` | 指定した宣言の検査に残す他の関数・法則の本体 | 他の本体を仮定にした文脈で `Approved build` を得る |
| `proofs` | 与えた証明や移行関数の提供 Spec を名前単位で選ぶ | `Change.finish` で両版を含む `Approved allAtOnce` を得る |
| `checkEdits` | 編集後の宣言検査の報告名 | 選んだ検査の成功から、要求した検査すべての成功が従う |

`analyse` は比較記録と全極小案を返す。記録の番号は編集リストの 0 始まりの添字で、
最後に旧版自身を加える。`counterexample rows keep p` は案 keep から p を外せない理由になる
編集を一つ返す。`compare_sound` は比較記録を両版の実行結果に結び付ける。
引数付きの呼び出しも仮定にしたいときは `explore` に明示して、同じ候補を `answers` に渡す。
表示結果の一致は指定した入力での観測であり、全入力に対する関数の同値証明は別途必要になる。
実行や型検査の失敗は出力の不一致に数えない。

`checkEdits` には拒否例も含める。検査名がない場合は成功とは扱わず、同名の報告は全件の
成功を要求する。すべての要求が成功した編集だけを与えると、空集合で十分になる。
無条件の再利用を許す根拠にはならない。通常検証のキャッシュや受理条件は変えていない。

### 無限の交換候補と実行コスト

`finite_basis` は有限個の条件を固定すると、許す交換が無限でも、全候補集合の十分性判定を
再現する有限個の反例が存在することを示す。十分でない部分集合ごとに反例を一つ選ぶ存在証明である。
`transfer` により、目的を破る任意の交換を、少なくとも同じ条件を満たして目的を破る検査例で
代表できると証明すれば、その有限表での十分性を全域に移せる。実行例の個数だけではこの条件を保証できない。

探索結果の `[[]]` は空の案が十分、`[]` は候補内に十分な案がないことを表す。
`supports` は反例を一つも区別できない条件を探索前に省く。残る候補の部分集合の数は最悪で指数的になる。
`contexts` と `proofs` では、定義や提供 Spec を足すと検査に失敗する場合もある。
そのため、一回ずつ削る貪欲法を使わず、成功した真部分集合の有無を調べる。
