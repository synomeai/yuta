# 手がかりを任意にした照合と意味保存

## 最後の文との差

**単体では `SingleWorld.answer`、連結を含む証明書経由では `answerWith` が通った。前回の「最後の文」そのものは未証明。** 単体の最後の文は、`Surface.build all = .ok b` で得た完成した単体の b と `b.world.written all = .ok ms` について、どの `H : Tables` でも `everythingWith H all b = .ok ()` なら、`meant?` の選択と `Meaning.evalAt` の成功から全 K で `At` を得るという文。対象は `Placing.sources ms (wholeOf ms b.world)`。次の表はこの文と今回の直接の入口との差である。

|項目|最後の文|今回の直接の入口と足りない証明|
|---|---|---|
|単体の範囲|単体の完成した build|単体を `b.parts = []` と明記。build 自体は使わず、以下の静的な事実を `SingleWorld ms b.world` として受け取る。連結には下記の別の課題がある|
|核の宣言と穴|入口から得る|追加仮定なし。`kernel.log.tabled.table.1` と `.2.closed`。後者は核の族の署名についての文で、ソースの未完了部分の有無とは別|
|配置と初期代入|build から得る|`ground` が必要。実際の `running` と `bodiesOf` を持つ一つの空の局所環境で `Here`。定義の展開、名前の範囲、構成子と等式の印、各関数のメンバーシップを含む。build からの一般証明は未完|
|名前|`build` までの検査から得る|`names` は `fnNames ms` が refl と大文字の構成子名を避けること。`params` は仮引数が refl を隠さないこと。パーサーの `newName` が予約語を断るが、任意の構文木から始まる build の成功だけではパースの事実を使えない|
|関数表|同上|`keys` は完了した項目のキーと `f.key` の一致。`defined` は本体のある通常の関数の該当実例が `running` にあること。法則の全本体を求めない|
|参照先|同上|`lookup` は `ownerOf` と `baseOf` が指す基底名が `Meaning.body` の選んだモジュール名と宣言名に一致すること。型引数の実例を選ぶ規則と原文の本体・引数の対応はここから証明した|
|手がかり、読みの帰納法|仮定なし|仮定なし。`H` は全称。候補の生成元、型、選ばれる順を仮定しない。`VisitsRead` も `AllTyped` も不要|
|連結|部品ごとの配置|直接の入口では未対応。各部品での比較と、`done` のため全体では `recorded` だけになる宣言を結び、名前の付け替えの前後で項・型の `Ev` を示す必要がある。証明書の入口は複数部品でも通る|

`SingleWorld.answer` で `pieces := [wholePiece ms b.world]`、`srcs := Placing.sources ms (wholeOf ms b.world)` とすると、結論は次のとおり。

```lean
∀ {m x r p ts N val}, meant? pieces m x = some r →
  Meaning.evalAt srcs N m [] (.name p x ts) = some val →
  ∀ K, At b.world.env.kernel.fams.sig (marksOf pieces) srcs K val
    (r.val.1.map.glob r.val.2.key) (r.val.1.map.act r.val.2.ty)
```

`answerWith` は任意の `H : Piece → Hints` で `(certifyWith H l ps srcs).isSome = true`、`meant?` の成功と評価成功だけを要する。この入口には `SingleWorld` も要らない。`everythingWith` と `certifyWith` は別々の入口であり、一方の成功から他方の成功を仮定していない。

## 方針

型付き代入を意味の側で表す。`Made` は使ってよい名前の範囲、`Good` はその名前に値を与える代入。枝の式は `Holds`、局所値と外部名は `El` を満たす。`Says` は成功時の拡張と答え、要求の型、矛盾の3つを同時に運ぶ。旧版の `called` は計算で消える部分項の引数を調べた。現行の `apply` は引数を型の下で読み、`bindPat` は値全体を `settle` する。消える部分項の型を任意の `El` から取り出す必要があるかを先に確かめた。

`research/MeaningRereadProgram.lean` は Program10 の元の h と定数について同じ原文木を実行する。原文は Z。旧手製の世界では核に E と N がないため候補なし、型の合わない候補、意図した候補をすべて拒否。別にパーサーと build で E、N、h、run を作り、元の消える適用を含む h と定数をそれぞれ defs に置いて検査した。両方とも空型の引数の候補と h の呼び出しが通り、S への誤訳を拒否した。手で変えた defs は翻訳器の出力とは主張しない。旧 Program10 の末尾は型のない λ の直接呼び出しであり、拒否だけから保存は言えない。`MeaningRereadHints.lean` と `Tests.LambdaHints` で部分適用、消える引数、型の合わない候補、入れ子、複数実例も実行した。

## 読みの帰納法と比較

```lean
reads (D : Declared s) (full : s.holes = []) (H : Hints) :
  ∀ n, Members s H n
speaks (D : Declared s) (full : s.holes = []) (H : Hints) :
  ∀ n, Speaks s M all home H n
visitsRead (D : Declared s) (full : s.holes = []) (hs : Hints) (n : Nat)
    (H : Here s M L θ v c) (k : IsTy s (One θ) L a) :
  Visit s M L θ v c e a (check hs n e a)
programBodies (D : Declared s) (full : s.holes = []) :
  BodyRule s M all (fun _ _ _ => True)
```

* `reads` の各段で `Says.ok`、`Says.never`、`Says.opened` を同時に証明した。実装の相互再帰は15関数で、パターンを読む2関数は独立な相互帰納 `readPatterns` を使う。`Readers.lambda` は同じ燃料の check から得る。`speaks` は値を返した場合に必要な原文の評価と `At` を運ぶ帰納法。矛盾と要求にそれぞれ別の読みの帰納法を回していない。
* `Visit.done` は返された状態で同じ代入の `Here` と、返された項自身の `Is`、環境の対応 `Sees` と評価成功に対する `At`。`Visit.never` はこの代入では `.never` が起きないこと。`Visit.request` は要求の対象と型が元の名前の範囲にあり、`El s.fams (θ.act u) (θ.act b)` が成り立つこと。燃料の上限を deep に固定していない。
* 核の構文的な代入だけを持つと、照合が使う枝の等式、計算で消えた部分項、全引数での比較を別に扱う必要がある。`Is` はその場の良い代入すべてについてメンバーシップを言い、`Stays`、`Ext` で合成する。実行中に `El` を仮定するのは実際の入力である変数と型付きの値。消えた部分項を取り出して `El` を逆向きに使う段はない。
* `ChecksBody.lambda` は直接読んだ λ なら `directStep`、新しい引数に対する代入と `El.lam` を使う。候補を使う時は `Hints.lambda_sound` の検査結果から名前の範囲、引数ごとの `Below` と全葉の `Covered` を得る。各引数を型に属する任意の閉じた値に置く。`shapesCover` でその代入に合う葉をたどり、そこで読んだ値のメンバーシップを `Comparison.sound` と `Meets.member` で候補に移す。関数では `El.byApplication` がこれを全引数からまとめる。空な定義域でも本体の検査が成功したと仮定しない。要求を外へ渡す場合の名前の範囲は `ChecksBody.old` で解釈と独立に示した。
* 意味の側では `Represents` が直接の λ と検査済み候補の二つの経路を束ねる。引数を一つ渡すごとの計算が `Represents.step`、引数が尽きたときの一致が `Represents.result`。`Here.pick` は宣言と候補の両方について、全場合検査のうち実際の代入に合う成功を返す。`Program.halts` もここで得た枝を使う。`Program.right`、`Program.halts`、`Program.total`、`Program.argument` と `Certify` の値・停止性の利用側まで通した。
* `running` の型保存は既存の `research/MeaningRereadExpansion.lean` を再検査した。`runningTyped : TableOK w w.defs → Entries w → AllTyped w` は元の導出を `expanded` で移す。初期の二条件を全世界で build から得る `FromBuild` は未証明。今回の証明では `Right.fns` が関数のメンバーシップを与え、`Right.defs` は `running` の本体と関数名の `Agree` を与える。必要な本体全体のメンバーシップは `El.even` で移せる。すべての部分項の導出を検査し直す処理は追加していない。

## 入口の違いと実例

`everythingSingle` は単体なら `compareWith H.linked ms b.world` が成功したことを取り出す。`compareEnter` はモジュール、項目、実例を巡る実際の3つのループをたどる。前の反復が成功して後ろを読み飛ばす早期終了がないことも示した。`declaration` は型を全場合検査した後、開始状態を復元し、実際に選んだ本体で `enter` を行う。比較対象は `bodiesOf` に本体があれば大域名、なければ `running` の項。この違いを保って `Prepared.program` が `Program.told` を作る。`SingleWorld.prepared` は法則の変換前の宣言を `bodyMem` と `sourceDecl` で探し、証明が省略されたときだけその実例について `proofB` から `Ends` を得る。

**途中で見つかった条件の反例**。証明書の `viewOf` は名前による比較に使う本体表を空にしている。実際の `compareWith` はこの表を使う。初めの `Here` は表の具体的な本体 t に対して `θ.glob k = θ.act t` を要求していた。`Examples/Words.yuta` の `Words.swap`、`Examples/Laws.yuta` の `Laws.add` などで構文の等しさは偽。配置時の計算による違いで、`even?` は成功する。比較の途中に現れる `weak`、`reveal`、`similarBy` を合同性でたどると `Agree` だけで結論が得られた。誤訳の受理例ではない。

`research/MeaningRereadCheck.lean` は試験専用。通常の `ground?`、`fit?`、`marked?` と、実際の本体表を列挙して `inB`、`even?` で得た証明を組み合わせる。名前・表の条件も有限個の宣言について証明する。`single?` の成功結果には `SingleWorld` の証明が入る。`answer?` はその証明と `everythingWith` の成功から実際の答えに対する全 K での `At` を返す。候補を逆順にして `Tests.LambdaHints.wildcard` の p と q が通り、空列の p は断った。この試験に `certifyWith` の実行は要らない。試験専用の検査は yuta の受理条件に含めていない。

## 変更前と変更後

次の表で同じ引数と結論は省略した。以前から型検査が止まっていたファイルでは、旧ソースに書かれていた文を比較した。

|対象|変更前|変更後と理由|
|---|---|---|
|`Program.right`|`Declared s → s.holes = [] → Program … → views … → Names … → evalAt … = some w → ∀ K, At …`|同じ。手がかりに関する仮定なし|
|`Judgement.VisitsRead`、`answerOfVisits`|任意の再試行で `CheckAt` の構文的な `Reads` を要求し、証明書に加え `VisitsRead` を仮定|元の文は残した。構文的な `VisitsRead` 自体は未証明。別に上記 `visitsRead` と、`VisitsRead` を要求しない `answerWith` を証明。`Reads` と `Reads.sound`、`typeSound` の文は変更していない|
|`readsWith`|`(∀ i, Reads s i → ReadStep s i) → ∀ n, Reads s n`|上記 `reads`。未証明の帰納段を受け取る形を廃止。旧 `Ready`、`ReadyValue` に依存した `Advance`、`ApplyStep`、`ArmStep`、`LambdaStep`、`Realizer`、`CallArguments`、`bindPatReady` などを使う段は、現行の `apply`、`armsOf`、`Hints.lambda` の直接の証明で置換|
|`Here.on`、`Says.at` と `TermIs/ValueIs/TypeIs/VarsIs.at`、`Here.pattern`|結果の `waiting = []` を要求|この前提を削除。`Says.atWithTable` を `Says.extended` に置換。`noneWait`、`emptyPaths`、`CheckedPath.empty`、旧 `steps` は存在しない表や適用経路にだけ必要だった|
|`speaks`、`halts` および各帰納段|`∀ n, Speaks … n`、`∀ n, Halts … n`。各成功で `d.waiting = []`|任意の hs を引数に `∀ n, Speaks … hs n`、`∀ n, Halts … hs n`。表の空性を削除。`ClearLambda`、`speakLambdaWithClear` は登録名を含まない条件に依存するため `Represents` に置換。旧 `lambda (n+1)` の段は `Hints.lambda hs … (check hs n body)` を直接扱う|
|`programBodies`、`entered`、`enterReady`|`BodyRule s M all (Rests s)`、`rest` と `c.waiting = []`|全構文の `BodyRule s M all (fun _ _ _ => True)`、`Entries s M all`、任意の hs による停止性。表の条件を削除|
|`Program.compared` と `compared?`|`check deep … = .ok (r,d)`。前者はさらに `d.waiting = []`|`∃ hs, … check hs deep … = .ok (r,d) …`。実際の読みの証人を返す。全ての候補列で同じ読みが成功するという主張は空列で失敗する例に反する|
|`Fits.names`、`Right.names`|`Bodies θ v.bodies`|`BodyAgreement θ v.bodies`。上記の Words 等が理由。元の完全一致の `Bodies`、`weakSame`、`revealSame`、`similarTells`、`byNameSame` も保持。`Bodies.agrees` で旧前提から新前提が従う|

## 空の match と試験

* 修正前の `fn f(v: Fin(Z)): N { match v { } }` は翻訳が成功しても照合では拒否された。`armsOf` の枝が尽きた時、行が空で見える族なら従来どおり `.never`。行があって値の構成子がまだ決まらず、族が見えるときは `openUp` で対象を開く。添字に合わない枝は既存の `shapes` が除く。具体的な構成子で再度ここに到達すれば拒否する。非公開の族の構成子は列挙しない。従来この箇所には直接成功する経路がなく、以前の空の族の処理は保存した。全入力での受理の単調性の証明はしていない。
* `Tests.EmptyArms` は空の H で Fin(Z) を受理した。Fin(S(Z)) で枝なし、同じ型で FS だけ、Fin(S(S(Z))) で FZ だけの3件を拒否。各例で `build` の拒否と、完全な訳を渡したときの照合の拒否を別々に確かめた。完全な両枝の例は受理。
* `Tests.Certified` に残っていた「無名関数を引数に渡すと証明書が得られない」という旧方式の期待値は、現行の `holds waiting` が `some true` を返したため直した。同じ関数に S(S(Z)) を渡したときの評価結果も検査した。17組（連結3組）、通常の関数105、法則54。原文どおり読んだ法則は2件。構造的な停止性が得られない Laws.map と Deep.fib を成功数に含めていない。生成例8件でも証明書を取得。
* `LEAN_NUM_THREADS=2 lake build Yuta yuta Tests` 成功（571 jobs）。`python3 Tests/one.py` は `one language: passed`。`lake env lean --run Tests/OneReread.lean` は21組、変更を検出1727、効果なし42、見逃し0。
* `lake env lean --run research/MeaningRereadProgram.lean`、`lake env lean --run research/MeaningRereadHints.lean` で前述の例を実行。Third と Eta の結果が変わる入れ替えを拒否。Third の両方 Z の場合は受理。`Tests.LambdaHints` の候補の削除・入れ替え・追加の試験も成功。
* `lake env lean --run research/MeaningRereadCheck.lean` は、枝の複製・複数実例・入れ子のある wildcard、Fin(Z)、flip とその呼び出し、Examples の Words、Laws、Local、Nest、Generic、Deep の9件で `SingleWorld` の証明を構成できた。配置後の本体との比較に構文の等しさで足りなかった項目は35件。いずれも `Agree` を証明できた。これは一般の build からの導出とは区別する。

* `lake env lean --run research/MeaningRereadHintSurvey.lean 750` は通常750件と部品付き750件の全件が build と照合に成功。前回と同じ生成器・範囲で受理の減少は観測されなかった。

## 公理の確認

`LEAN_NUM_THREADS=2 lake env lean research/MeaningRereadAxioms.lean` の出力。

```text
'Surface.Reread.reads' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.speaks' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.visitsRead' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.programBodies' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Program.right' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Program.halts' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Program.total' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Program.argument' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Program.compared' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.answerWith' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.SingleWorld.answer' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.certifyWith' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.certify' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.answer?' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.compared?' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.total?' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.applied?' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 次に必要な文

単体では、次が証明できれば `SingleWorld.answer` の最後の静的仮定を消せる。以下は次の目標で、証明済みの定理ではない。完成の条件はまず未解決の依頼がないこととした。パーサー由来の名前の前提がどこまで build 単独から従うかも未決。

```lean
∀ {all : List Module} {b : Built} {ms : List Module},
  Surface.build all = .ok b → b.parts = [] → b.owed = [] →
  b.world.written all = .ok ms → SingleWorld ms b.world
```

例として Words.swap では、build の表に与えられた本体を配置するときの計算と、名前の展開を配置したときの計算とを結ぶ必要がある。前節の `Check15` ではこれを個別に確かめた。実行入口に再検査を加えずに一般化するには、表の登録時に `running` と `bodiesOf` が同じ意味を保つことを示す必要がある。連結の場合はこの単体の文では足りない。

## 変更ファイル

* `Yuta/Surface/Reread.lean` は空の match と、証明から実行を追うための `declaration`、`bodiesOf` の公開。後二者の計算内容は同じ。核、手がかりの検索、生成、通常の λ と候補の順、構成子の選択は変えていない。
* `Yuta/Surface/` の比較・型付けは `Agreement.lean`、`Cases.lean`、`HintReads.lean`、`Looks.lean`、`Reads.lean`、`Typing.lean`、`Here.lean`。追加は `Below.lean`、`LambdaMember.lean`、`LambdaSays.lean`。
* 同じディレクトリの意味・停止性と入口は `Speaks.lean`、`Speech.lean`、`Spoken.lean`、`Programs.lean`、`Halts.lean`、`Certify.lean`、`CertifiedReading.lean`。追加は `Selected.lean`、`SpokenLambda.lean`、`ComparedEntry.lean`、`SingleWorld.lean`。
* `Tests/Certified.lean`、`Tests/EmptyArms.lean`、`research/MeaningRereadProgram.lean`、`research/MeaningRereadCheck.lean`、`research/MeaningRereadAxioms.lean`、本報告。
