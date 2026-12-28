# 実際の照合から意味保存へ

|最後の文|今回の文と差|
|---|---|
|build と written と任意の H での everythingWith の成功|完成した世界について `Reread.acceptedWith`。build の前提自体が不要。照合の成功に静的な検査を含めた。変更前の照合の成功からこの検査の成功を導いたわけではない。|
|開いた Spec を含む任意の build|この解釈なら差が一つ残る。`Reread.Whole b.world`、すなわち核の全項目に本体があること。前回の「完成した世界」の範囲なら追加仮定なし。`Surface.accept` は開いた Spec も通す。`Closed.preserves` は処理系の完成確認を通った値について追加仮定なし。|
|単体・連結|部品数の前提なし。単体の構成子の印は従来どおり。連結では実際の部品と連結先の印を合わせる。公開名は常に連結先で選ぶ。`SingleWorld`、`certifyWith`、読み直しの帰納法を前提にしない。|
|意味保存|前回と同じく `meant?` と `Meaning.evalAt` の成功から全 K の `At`。停止やパーサー入力と oneName 後との対応はこの文に含めていない。|

**受理と費用**　最終版は Examples 全56組で旧版との出力差0、生成1,500件すべて成功。実行ファイルでの合計時間は約31秒から約282秒に増えた。完成した世界の証明を得るため、重い静的検査を含む形を残した。通常の入口の費用は大きな未解決点である。

## 証明した文

```lean
def Preserves (ms : List Module) (b : Built) : Prop :=
  let src := sourceOf ms b.world
  ∀ {m x r p ts N val}, meant? [wholePiece ms b.world] m x = some r →
    Meaning.evalAt src N m [] (.name p x ts) = some val →
    ∀ K, At b.world.env.kernel.fams.sig (marksOf (pieces (sites ms b {}))) src K val
      (r.val.1.map.glob r.val.2.key) (r.val.1.map.act r.val.2.ty)

theorem acceptedWith (H : Tables) (written : b.world.written all = .ok ms)
    (ok : everythingWith H all b = .ok ()) (whole : Whole b.world) : Preserves ms b

theorem accepted {all : List Module} {b : Built} (ok : accept all = .ok b)
    (whole : Reread.Whole b.world) :
    ∃ ms, b.world.written all = .ok ms ∧ Reread.Preserves ms b

theorem Closed.preserves {prepare : Builder} {all : List Module} (c : Closed prepare all) :
    ∃ b ms, prepare all = .ok b ∧ b.world = c.world ∧
      c.world.written all = .ok ms ∧ Reread.Preserves ms b
```

`sourceOf ms w = Placing.sources ms (wholeOf ms w)`。核の宣言と署名の閉性は `kernel.log.tabled.table` から得る。これは未充足の項目がないこととは異なる。構文解析や変換器の正しさ、手がかりの生成法と型は仮定しない。Lean の核が証明を検査し、既存の yuta の核の正しさの定理を使う。

## 最初に調べた条件

`research/MeaningRereadProbe.lean` は構文解析した関数の名前と仮引数を入れ替えてから build に渡す。旧照合では関数名 refl と F で names が偽、仮引数 refl で params が偽になった。これらは任意の構文木の例である。Box と Queue の連結では keys が偽になった。穴を埋めるための別名がある。defined と lookup はこの調査では反例なし。

`Spec A { data N; fn id(n: N): N { n } }` は実際に構文解析を通り、未払いの課題が空で、照合も成功するが核のモジュールには未充足の項目が残る。完成した代入を要求する従来の context? は失敗する。この観測だけから開いた場合の意味保存の否定は導けない。

## 設計

`answerWith` と同じく部品の配置を使う。証明書の `read?` は本体の比較を再度実行し、照合器の `bodiesOf` を持たない。今回は実行時の `actualView` のまま、`compareEnterAt` から既に成功した比較を取り出す。型と項はどちらも配置後に `Ev` でつなぐ。部品と連結全体を同じ Site で表す。比較対象のモジュールと実例の選択、既読キーを Site に持たせる。候補の検索や個別の構文規則は変更しない。

## 単体の6条件との対応

|以前の条件|採用した条件と理由|
|---|---|
|ground|実際に本体の比較を使う Site で `Base` を検査する。`ground?`、`fit?`、`marked?` と `bodiesOf` の登録した値についての `Agree` から初期 `Here` を組み立てる。全宣言の核の再型検査は行わない。|
|names|各 Site の `fnNames` にある両方の名前について調べる。|
|params|法則を refl で扱う分岐では仮引数に refl がないことと `Ends` を確認する。実際の本体を読んだ場合は引数列を照合し `enter` に渡す。未使用の仮引数の一律の禁止は不要。|
|keys|選んだ比較先で `f'.key = k` を確認する。呼び出し元では別名を許し、値と型の対応を確認する。|
|defined|実際に使う実例について比較先の `running` から本体を得る。|
|lookup|`ownerOf` が指す全実例と `Meaning.body` の組を調べる。比較先のモジュール、本体、引数名に加え、実例の値と型まで対応させる。選択元と比較先で同じ基底名を強制しない。|

6条件の論理積そのものを任意の build から導く案は取らなかった。上の反例がある。代わりに、この表の対応を一つの `Worlds.Valid` にまとめた。

## 連結の境界

最初の検査案は `Tests/one_limits.py` の “what fills a hole and a type of the Library refer to each other” を拒否した。Q の H が I.H で埋まり、I.H と U.P[I.H] は1つの族になる。連結先で U.P[Q.H] の P1 の最初のフィールドに必要な型は、合併した族に sort 2 の第0構成子を添字として渡したものだった。連結先の表にある対応する型にはその添字がない。両部品の `ground?` は成功する。この観測は誤訳受理の証明ではない。

`Program.byExport` は名前を見つけた場所と本体を読んだ場所を分ける。呼び出し元について必要なのは名前の条件と `EntryFor`。内部で呼び出すときは従来の `Program.byEntry` がこれを供給する。外からの名前には `Valid.exported` が供給する。部品で共有モジュールの実例ができたら、その部品でも比較する。上の例では U.len[I.H] がこれに当たる。連結先の比較を省略できる集合は広げていない。全体で recorded だけが成功したキーを比較済み本体として選ぶ経路はない。

## 新旧の入口と費用

|対象|変更前|変更後|
|---|---|---|
|単体|単体、written、照合成功、`SingleWorld ms b.world` から `SingleWorld.answer`|`acceptedSingle` は同じ結論を単体、written、照合成功、`Whole b.world` から得る。旧定理も残した。|
|部品|別に `certifyWith` の成功を要求する `answerWith`|`acceptedWith` は上の文。部品数で場合分けしない。`answerWith` の文も維持した。|
|宣言の帰納|呼び出し元が `views` に属する `Program.byEntry`|元の文はそのまま。原文の名前と比較先の証拠があればよい `Program.byExport` から導いた。|
|比較|`compareEnter` は標準の選択|元の文はそのまま。任意の選択で対象モジュールが含まれ、キーが未読の場合の `compareEnterAt` を追加した。|
|実行|`everythingWith` は比較と連結の確認、試行の比較|型は同じ。部品で新たに具体化した共有モジュールも比較し、完成時には `Worlds.valid?` を実行する。このため、この関数に言及する定理は変更後の成功についての文である。|

初期の測定では旧照合に対し、単体での6条件の試験用構成全体が Lex で 11 ms に対し 5 ms、Indexed で 45 ms に対し 10 ms、Nest で 93 ms に対し 13 ms、Compiler で 12 ms に対し 15 ms。Lean インタプリタの値。実行ファイルでの全配置の一律検査の試作では Parser/Yuta の組が約 2.5 秒から 55 秒、Ring の組が約 0.4 秒から 9 秒、Tool/Wc の組が約 0.7 秒から 224 秒になった。複数回の測定で負荷は異なる。検査を安価と見なすことはできない。

そこで、比較先ごとの `Base` を遅延して一度だけ構成し、同じ表の同じ実例なら反射律で値と型の比較を済ませるようにした。穴を埋める前に一致する本体は `Level.act` と `actAfter` で移送する。比較の相手が別の実例なら、型と値を両方検査する。表を使って原文を再度初めから読む `certifyWith` は呼ばない。型付きの核のセルは `cell?` から得る。型引数や添字などの `opens?` では既存の `typed?` を使う。静的検査は、モジュール、名前と実例の組の探索や展開後の項の検査を含み、宣言数に対し線形とは言えない。

### 最終版の比較

変更前に保存した実行ファイルとビルド後の実行ファイルを `python3 research/scripts/meaning-reread/HintBench.py .lake/p16/before .lake/build/bin/yuta` で比較した。Examples 内の全 .yuta を含む56組。終了状態、標準出力、標準エラーすべてが一致した。55組が成功し、Format/Draft は両方で未完成として拒否された。負荷の異なる他の試験も動いていたため秒数は概算。

|例|旧版 秒|最終版 秒|
|---|---:|---:|
|Codegen/Proof|21.805|57.024|
|Parser/Brackets を使う組|1.823|3.135|
|Parser/Yuta を使う組|2.751|56.614|
|Ring/Proof|0.403|1.900|
|Tool/Wc|0.655|155.192|
|全56組|30.971|281.707|

受理の包含を一般に証明したわけではない。特に、共有モジュールの追加比較と、既存の配置検査が十分な場合を要求する点にはその可能性が残る。古い `everythingWith` だけから新しい検査の成功を導くには、実際に本体を読んだ部品について、build の核の記録から `Worlds.Base` を導き、公開名とそこでの実例との対応を示す必要がある。大きな項が展開されてからの比較を避けるには、各セルでまだ参照が名前や変数の段階で対応を示し、置換でその証拠を移すのが次の課題になる。開いた Spec については、残っている仮定への代入を量化する意味の文が別途必要かどうかも未解決である。

## 検査

`LEAN_NUM_THREADS=2`。Lean と lake の起動は直列にした。

* `lake build Yuta yuta Tests` は 635 ジョブ成功。停止と証明書の定理もビルドに含まれる。
* `python3 Tests/one.py`、`python3 Tests/one_limits.py` は成功。上記の部品の例を含む。
* `lake env lean --run Tests/OneReread.lean` は21組で変更を検出したもの1,727件、結果に影響しないもの42件、見逃し0件。この試験は個別の compare を呼ぶ。
* `lake env lean --run research/MeaningRereadHintSurvey.lean 750` は通常750件と部品付き750件の計1,500件。全件で build と照合に成功。前回の生成器とシード範囲を使用した。
* `git diff --check` は成功。追加で実行した `python3 Tests/layers.py` は `research/AcceptedClaims.lean: no module Yuta.Surface.Proved` で停止した。指定に従い、このファイルは変更していない。
* `lake build research.MeaningRereadCheck` と `lake env lean research/MeaningRereadProbe.lean` は成功。完成した世界で構文木の関数名を refl と F に変えたものは拒否に変わる。使われない仮引数名 refl は引き続き受理する。Box と Queue は keys が偽でも受理する。未充足の Spec の扱いは従来どおり。開いた世界では完成時の静的検査を実行しないため、完成した場合の名前の定理をそのまま使うことはできない。

`#print axioms` の出力から抜粋。

```text
'Surface.Reread.Program.right' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Worlds.valid?' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Worlds.Valid.program' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.programOfEverything' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.acceptedWith' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.acceptedSingle' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.accepted' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Closed.preserves' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## ファイル

* `Yuta/Surface/Reader.lean` に従来の `Reread.lean` の単一の照合、連結の検査と Tables までを移した。新しい `Reread.lean` はそれを使う証明を読み込み、全部品の入口とその定理を置く。循環を避けるため `Agreement.lean` と `Judgement.lean` は Reader を直接読み、`Tests/LambdaHints.lean` は全体の入口を直接読む。
* `Yuta/Surface/Worlds.lean` に比較先と静的な検査、`ComparedEntry.lean` に比較の取り出し、`Declarations.lean` に公開名についての補題。`SingleWorld.lean`、`Approval.lean`、`Closed.lean` に各入口での定理。
* `research/MeaningRereadProbe.lean` と本報告。核、構文ごとの読み、手がかりの選択、`Reads` の規則は変更していない。
