# 連結した部品の検算と費用

|項目|今回の結果|
|---|---|
|最後の文|任意の `H` に対する `Reread.acceptedWith`、`Surface.accepted`、`Closed.preserves` の文と前提を維持した。照合が成功すれば、完成した世界で `Preserves ms b` が成り立つ。|
|時間|旧56組は前回31秒対282秒。今回の交互測定で18.52秒対18.96秒（1.024倍）、Tool/Wc は0.372秒対0.425秒。現行55組は48.03秒対51.31秒（1.068倍）。各組の最大はそれぞれ約1.34倍、約1.27倍。|
|残った前提|`written` と照合の成功、完成後の世界の `Whole`。呼び出しの結果の存在には `acceptedAssembly` の葉の契約と `Assembly` の構成が必要。|
|手がかり|任意の `Tables`。ヒントの生成法と型を仮定しない。旧方式への切り替えはない。|

## 合流

実際の取り込み元は `MERGE_HEAD = a7144df` で、fddeede 後の印字の変更も含む。作業木の衝突を次のように解いた。インデックスは未操作。

* Reread は手がかりと `Worlds` を使う側に、main の原文の確認を `sameSources` として入れた。対応する成功の取り出しを Approval、Closed と研究側にも足した。
* Values は Image、Meaning と main の OneContext.Placed の依存を維持した。Calm はこの枝で削除済みだったので削除を維持した。旧照合への依存は戻していない。
* C3 の入口、環境の所有者、`enter` から得る比較、`told?` への手がかりを現行に合わせた。Indexed の7実例も成功するため全入口の試験を14組156件から15組163件に更新した。research/tests/Computation では無名関数のある例の証明書は成功する。単項関数を引数なしで呼び出す検査は named の段階で引き続き断る。

## 原文が一つであること

`OneSource.patch` は入れていない。通常の構築で同じ名前のモジュールを二つ渡すと `load` が拒否する。より一般の `acceptedWith` には build の仮定も一意性の仮定もない。実際に `Boundary17` では、先に構築した連結済みの世界に原文を二回並べると照合に成功する。結論の対象は `written` が返した列から作る `sourceOf` であり、`Valid.resolve` が `Meaning.body` の実際の検索結果に対して、引数名と本体を照合した先を要求する。原文が一意だとは結論していない。変更された実装しかない場合は main の原文検査で拒否する。元と変更後を混ぜた今回の例も、どちらを先に置いても拒否した。

## 証明の境界

```lean
theorem acceptedWith (H : Tables) (written : b.world.written all = .ok ms)
    (ok : everythingWith H all b = .ok ()) (whole : Whole b.world) : Preserves ms b
theorem accepted {all : List Module} {b : Built} (ok : accept all = .ok b)
    (whole : Reread.Whole b.world) :
    ∃ ms, b.world.written all = .ok ms ∧ Reread.Preserves ms b
```

`Preserves` の対象は `sourceOf ms b.world`。名前の検索が成功し、原文の評価に値があれば、任意の観測深さで対応する核の項に `At` が成り立つ。パーサー、文字列表示、全呼び出しの停止までは主張しない。`Closed.preserves` では完成性を `c.whole` から取る。手がかりの取得箇所、`Reads`、等式の読みは変更していない。

核の記録はその項目の型付けの根拠になる。任意の表面の世界との対応までを記録だけから導く案は成立しない。`Boundary17.logInsufficient` では同じ核のまま `fns := []`、`defs := [(freshName 0,.univ 0)]` とした世界で `Worlds.Base` を否定した。これは自由に作った世界についての反例で、構築されたプログラムの誤受理例ではない。そこで「既に検査した項と、それを指す表面の記録」を分けた。核の記録から型とスコープを取り、表面の記録との対応を検算する。

|対象|処理|根拠と実行時に残る仕事|
|---|---|---|
|宣言本体の核での型付け|証明で消した|`Known.typed` と `Given.grow`、型付き代入を使う。宣言本体の再検査はしない。|
|閉じた項のスコープと付け替え|証明で消した|`Param.typedFixed` と `scopedOfTyped`。閉じたモジュールで `placeFromIs` によって置換の結果を共有する。`shareEntries_eq` は核のデータとの等号。|
|開いた項の定数と変数の範囲|証明で消した|`entryScope` が相互帰納法で `still` と `within` を与える。`fixedSub` が穴の数と各穴の閉性から置換後の閉性を与える。|
|穴を満たす値|安い検査に替えた|`Address` は代入と添字。代入の同一性と添字が同じなら値を展開せず、異なるときは項の等しさを比較する。`withPtrEq` の使用には反射性の証明がある。型の一致は `Param.against` で確認する。|
|開いた宣言の値と型|安い検査に替えた|`placedMember?` が登録時の代入、添字、穴列から値の等号を導く。表面の型は核の項目の型と比較する。記録を利用できない一般の配置では従来の `member?` が必要。|
|`defs` の展開と `Agree`|安い検査に替えた|未展開の本体について一致を確認し、後続の定義についての帰納法と `expandSame`、`expandIn` で展開済みの一致を移す。順序の異なる法則など、これで示せない場合は従来の比較を行う。|
|`running` と実例の探索|安い検査に替えた|`Site.correct` を使う `placement_eq` で再計算を省く。`requests`、`requested` と `reuse?` で実際の検索先をまとめる。`localEntry?` は同じ部品の項と型には反射性を使う。|
|部品間の対応|残した|原文、仮引数、キー、実際に照合したこと、異なる配置の値と型の比較。恒等な穴埋めでは `mapped` が値への作用を省く。法則の結果族には `proofAt_eq` を使う。|
|族、構成子、実例の引数|残した|`ground?` の表と行、`marked?`、`fitAddresses?` の拡大と未知の族、型付き引数の `opens?` など。これらの引数には `typed?` が残る。|

どの省略も元の判定に必要な命題の証明を返す。一般の項の比較は手がかりが合わないときの別の読み方ではない。計算結果を共有する `csimp` は関数の等号を証明して使った。核は取り込み元 main のままで、今回の作業による差分はない。

|既存の文|変更前|変更後|
|---|---|---|
|`acceptedWith`、`accepted`、`Closed.preserves`|前回の文|同一|
|`Terms.globAt` の検索成功側|表の値 `x : Expr` に対して `(t.map o).glob k = x`|表の値 `x : Stored` に対して `(t.map o).glob k = x.term`。失敗側は同一。項のほかに型から得た証拠と参照を保持するため。|
|`values?`、`fit?`|項の列と型付き代入の証拠|同一。内部では `addressSub_eq` によって同じ代入を表す参照列を使う。|

## 未充足の世界の呼び出し

`Closed.preserves` の結論には、任意の呼び出しの答えが存在することは含まれない。C3 の `Clients.lean` に以下を追加した。

* `acceptedAssembly` は任意の完成した世界、任意の H で、`Provided` を満たす名前を葉として `Assembly` が作った任意の呼び出しに、`∃ v z, Trace … call v z ∧ Live … A P v t z` を与える。各葉では契約、原文の名前の評価、核の入口の受理、配置した項と型の対応が要る。各葉の機械での実行は `acceptedWith` と `realize_load` から出し、合成全体には既存の `assemble` を使った。
* `acceptedClient` は開いた原文で名前の評価があれば `Extends.steps` で完成後に移す。完成後の `Client`、その要求を満たす値、引数の `Suits` から `weakest` と `demand_iff` を通して結果の存在、事後条件、全深さの `At` を得る。`Covered.clientAfterLink` は `Covered.exactDemand` から機械の結論も得る。
* Four の `linkedNormal` は `linking` と、この版での `Yuta.Computation.link` を使い、型付きの開いた項の正規形を再利用した結果と完成後の正規形の等号を示す。

`Extends` をすべてのリンクに仮定できるとはしていない。コンパイラが任意の入力から各葉の契約や `Assembly` を自動で得るという定理もない。未充足の Spec のままの実行や、型だけ一致する任意の引数を対象にしていない。

## Research の範囲

元の `research.+` では未追跡の `research/AcceptedClaims.lean` も対象になる。また、この枝で以前削除された `Waiting`、`CallPath`、`ReadVisits`、`ReadFunction` や旧版の `Case.waiting` などに依存する過去の反例・試作が残っていた。これらをそのまま含めた最初のビルドは失敗した。Lake の対象を main の全研究モジュール、現在の C3 と Four を含む各研究ディレクトリ、現行の定義で動く Right の18モジュールに明示した。過去の反例を現在の仕様で成功する別の主張に変更していない。

対象外の過去の Right の52ファイルは以下のとおり（拡張子 .lean）。

Argument4、Beta9、Bind、Bridge5、Calls6、Check、Checked5、Claims、Conversion5、Dependent5、Direct、Empty7、Eta3、Fill、Flip5、Flip7、GapUnsure、Input5、Input9、Kept3、Let11、Member、Nested、Never、Outer、Pair9、Paths5、Probe、Program10、ReachedGap、ReadRecorded、Ready5、Recorded、RecordedSearch、Refl8、Reject11、Replay、Request5、Result、Retry6、Retry9、SameType11、Seeds、Shift11、Stop11、Tree10、Trials、Type10、Unsure、Visit10、Visit8、Waiting3。

## 時間を使っていた場所

調整前に実行ファイルに区間の印を入れ、隣り合う印の間の経過秒を測った。Tool/Wc の全129.49秒のうち、照合本体が0.404秒、`ground?` の展開済み `defs` の値の比較が127.706秒、関数の値と型の確認が0.968秒、`steady?` が0.082秒、未展開の本体の確認が0.044秒、名前と実例の対応が約0.020秒だった。族の表が0.0017秒、`typed?` を呼ぶ実例の検査区間が0.0003秒で、この組の主因は再展開だった。

現行の Parser/Descent と Yuta の組では、最初の改善後も約61秒を要した。連結後の表の構築が約12.5秒かかり、別の測定では `DescentRight.finds` の値を読むだけで約7.6秒かかった。さらに、法則の結果の族を判定するたびに `pieces` から `running` を繰り返していた。置換を先に展開してから全体の変数を書き換える試作は、大きな局所定義をコピーするため遅くなり、採用しなかった。最終版では項の検査済みの参照と、開いた項のスコープの証明を使う。時間計測の印は残していない。

### 交互測定

同じ組で旧、新の順にプロセスを一つずつ起動した。合計は丸め前の秒数、個別の倍率はミリ秒表示からの概算。他の作業の負荷もあるので、将来のすべての入力や試行についての上限ではない。

|対象|旧 秒|今回 秒|倍率|
|---|---:|---:|---:|
|前回の全56組|18.521|18.964|1.024|
|同 Tool/Wc|0.372|0.425|1.14|
|同 Parser/Yuta|1.675|2.110|1.26|
|同 最大倍率 Tool/Grep|0.112|0.150|1.34|
|取り込み元 main の全55組|48.027|51.308|1.068|
|同 Codegen/Proof|12.500|12.694|1.02|
|同 Descent と Brackets|5.965|5.974|1.00|
|同 Descent と Yuta|9.388|10.598|1.13|
|同 Machine と Brackets|7.113|7.201|1.01|
|同 Machine と Yuta|10.719|12.325|1.15|
|同 Tool/Wc|0.385|0.436|1.13|
|同 最大倍率 Tool/Grep|0.122|0.155|1.27|

* 旧56組は前回の `.lake/p16/before` と同一の実行ファイルと、前回の Examples を使った。`HintBench.py OLD NEW 旧版のルート` で再現できる。Queue/Move に限り CLI の `--exchange` と `exchange`、版名の末尾の `'` と `@2` を各版の文法に合わせた。異なる文法のまま同一の文字列を比較したとは言えない。終了状態の差は0、Lexer の1組と旧 Parser の2組の合計3組で main が追加した書き換えの警告が出た。
* 現行の全 Examples は、取り込み元から別にビルドした実行ファイルと `HintBench.py MAIN NEW` で比較した。終了状態・標準出力・標準エラーの差は0。どちらの集合でも Format/Draft のみ両方が未完成として拒否した。

<details>
<summary>現行55組の個別時間</summary>

|組（HintBench の順）|旧 秒|今回 秒|終了値 旧/今回|
|---|---:|---:|---:|
|Compiler|0.032|0.026|0/0|
|Count|0.013|0.012|0/0|
|Deep|0.039|0.042|0/0|
|Desk|0.006|0.006|0/0|
|Generic|0.008|0.008|0/0|
|Guarded|0.006|0.006|0/0|
|Handler|0.006|0.006|0/0|
|History|0.014|0.014|0/0|
|Indexed|0.014|0.015|0/0|
|Large|0.016|0.017|0/0|
|Laws|0.073|0.075|0/0|
|Lex|0.007|0.007|0/0|
|LinearMerge|0.007|0.007|0/0|
|Local|0.008|0.008|0/0|
|Nest|0.143|0.142|0/0|
|Pairs|0.041|0.043|0/0|
|Reach|0.007|0.007|0/0|
|Shelf|0.037|0.038|0/0|
|Switch|0.007|0.006|0/0|
|Traversal|0.008|0.008|0/0|
|Words|0.008|0.008|0/0|
|Bounded/Spec Bounded/Line Bounded/Client Bounded/History|0.091|0.101|0/0|
|Bounded/Spec Bounded/Halves Bounded/Client|0.057|0.063|0/0|
|Bounded/Spec Bounded/Rotation Bounded/Proof Bounded/Client|0.128|0.139|0/0|
|Codegen/Spec Codegen/Direct Codegen/Proof|12.500|12.694|0/0|
|Copy/World Copy/Copy Copy/Work Copy/Safe Copy/Make Copy/Limits|0.059|0.064|0/0|
|Data/Bits|0.006|0.005|0/0|
|Data/Nat|0.006|0.006|0/0|
|Data/List|0.007|0.007|0/0|
|Data/Tree|0.007|0.007|0/0|
|Data/Spine|0.006|0.006|0/0|
|Format/Spec Format/Draft|0.008|0.007|1/1|
|Frame/Spec Frame/Routed|0.017|0.018|0/0|
|Lexer/Spec Lexer/Direct Lexer/Proof|0.440|0.451|0/0|
|Policy/Spec Policy/High|0.012|0.012|0/0|
|Policy/Spec Policy/Low|0.011|0.012|0/0|
|Queue/Spec Queue/Tagged Queue/Client|0.008|0.009|0/0|
|--exchange Queue/Spec Queue/Chain -- Queue/Spec Queue/Tagged -- Queue/Move|0.019|0.024|0/0|
|Sort/Spec Sort/Direct Sort/Order|0.049|0.054|0/0|
|Box/Spec Box/Twice Box/Client|0.010|0.011|0/0|
|Frame/Spec Frame/Direct|0.013|0.013|0/0|
|Queue/Spec Queue/Chain Queue/Client|0.008|0.008|0/0|
|Machine/Spec Machine/Counter|0.009|0.011|0/0|
|Policy/Spec Policy/Recent|0.012|0.013|0/0|
|Sort/Spec Sort/Direct|0.010|0.010|0/0|
|Format/Spec Format/Direct|0.009|0.010|0/0|
|Format/Spec Format/Rebuild|0.009|0.010|0/0|
|Loans/Spec Loans/Shelf Loans/Promises Loans/Client|0.107|0.119|0/0|
|Loans/Spec Loans/Slips Loans/Promises Loans/Client|0.215|0.230|0/0|
|Parser/Grammar Parser/Action Parser/Sets Parser/Lookahead Parser/Spec Parser/Brackets Parser/Descent Parser/DescentProof|5.965|5.974|0/0|
|Parser/Grammar Parser/Action Parser/Sets Parser/Lookahead Parser/Spec Parser/Yuta Parser/YutaSets Parser/Syntax Parser/YutaAction Parser/Descent Parser/DescentProof|9.388|10.598|0/0|
|Parser/Grammar Parser/Action Parser/Sets Parser/Lookahead Parser/Spec Parser/Brackets Parser/Machine Parser/MachineProof|7.113|7.201|0/0|
|Parser/Grammar Parser/Action Parser/Sets Parser/Lookahead Parser/Spec Parser/Yuta Parser/YutaSets Parser/Syntax Parser/YutaAction Parser/Machine Parser/MachineProof|10.719|12.325|0/0|
|Word/Word Word/Bytes Tool/Talk Tool/System Tool/Grep|0.122|0.155|0/0|
|Word/Word Word/Bytes Tool/Talk Tool/System Count/Count Tool/Decimal Tool/Wc|0.385|0.436|0/0|

</details>

<details>
<summary>旧56組の個別時間</summary>

|組（HintBench の順）|旧 秒|今回 秒|終了値 旧/今回|
|---|---:|---:|---:|
|Compiler|0.016|0.017|0/0|
|Count|0.011|0.012|0/0|
|Deep|0.041|0.044|0/0|
|Desk|0.007|0.007|0/0|
|Generic|0.009|0.009|0/0|
|Guarded|0.007|0.007|0/0|
|Handler|0.007|0.008|0/0|
|History|0.014|0.015|0/0|
|Indexed|0.015|0.015|0/0|
|Large|0.017|0.017|0/0|
|Laws|0.075|0.076|0/0|
|Lex|0.008|0.007|0/0|
|LinearMerge|0.007|0.007|0/0|
|Local|0.008|0.009|0/0|
|Nest|0.143|0.143|0/0|
|Pairs|0.041|0.042|0/0|
|Reach|0.007|0.007|0/0|
|Switch|0.007|0.006|0/0|
|Traversal|0.008|0.008|0/0|
|Words|0.008|0.008|0/0|
|Bounded/Spec Bounded/Line Bounded/Client Bounded/History|0.090|0.102|0/0|
|Bounded/Spec Bounded/Halves Bounded/Client|0.059|0.063|0/0|
|Bounded/Spec Bounded/Rotation Bounded/Proof Bounded/Client|0.137|0.139|0/0|
|Codegen/Spec Codegen/Direct Codegen/Proof|12.918|12.744|0/0|
|Copy/World Copy/Copy Copy/Work Copy/Safe Copy/Make Copy/Limits|0.057|0.064|0/0|
|Data/Bits|0.006|0.006|0/0|
|Data/Nat|0.006|0.007|0/0|
|Data/List|0.007|0.007|0/0|
|Data/Tree|0.007|0.007|0/0|
|Data/Spine|0.006|0.006|0/0|
|Format/Spec Format/Draft|0.008|0.008|1/1|
|Frame/Spec Frame/Routed|0.017|0.018|0/0|
|Lending/Spec Lending/Promise Lending/Slips|0.099|0.100|0/0|
|Lending/Spec Lending/Promise Lending/Slots|0.059|0.062|0/0|
|Lexer/Spec Lexer/Direct Lexer/Proof|0.474|0.445|0/0|
|Parser/Grammar Parser/Brackets Parser/Spec Parser/Direct Parser/Proof|1.156|1.191|0/0|
|Parser/Grammar Parser/Yuta Parser/Spec Parser/Direct Parser/Proof|1.675|2.110|0/0|
|Policy/Spec Policy/High|0.012|0.012|0/0|
|Policy/Spec Policy/Low|0.011|0.012|0/0|
|Queue/Spec Queue/Tagged Queue/Client|0.008|0.009|0/0|
|--exchange Queue/Spec Queue/Chain -- Queue/Spec Queue/Tagged -- Queue/Move|0.018|0.024|0/0|
|Ring/Spec Ring/Rotation Ring/Proof|0.242|0.256|0/0|
|Sort/Spec Sort/Direct Sort/Order|0.050|0.054|0/0|
|Box/Spec Box/Twice Box/Client|0.011|0.011|0/0|
|Frame/Spec Frame/Direct|0.012|0.013|0/0|
|Queue/Spec Queue/Chain Queue/Client|0.008|0.008|0/0|
|Machine/Spec Machine/Counter|0.009|0.011|0/0|
|Policy/Spec Policy/Recent|0.012|0.013|0/0|
|Lending/Shelf|0.037|0.039|0/0|
|Sort/Spec Sort/Direct|0.010|0.010|0/0|
|Format/Spec Format/Direct|0.009|0.010|0/0|
|Format/Spec Format/Rebuild|0.009|0.011|0/0|
|Loans/Spec Loans/Shelf Loans/Promises Loans/Client|0.108|0.119|0/0|
|Loans/Spec Loans/Slips Loans/Promises Loans/Client|0.234|0.230|0/0|
|Word/Word Word/Bytes Tool/Talk Tool/System Tool/Grep|0.112|0.150|0/0|
|Word/Word Word/Bytes Tool/Talk Tool/System Count/Count Tool/Decimal Tool/Wc|0.372|0.425|0/0|

</details>

## 受理の包含

`Tests/one_limits.py` の正例と拒否例、さらに関数名・引数名の `refl` と `F` の4通り、共有 Library の `P[H]` と穴を埋めた `H` が互いを参照し `len` に別の実例を Impl、利用側、両方で追加する6通りを比較した。`python3 research/scripts/meaning-reread/Inclusion17.py MAIN` で全406件、受理の減少0、増加0。一般の包含定理は証明していない。

パーサーはこの4つの予約名の例を拒否する。構文木を直接与える `Probe16` では、関数名の2通りは照合が拒否し、定数関数の仮引数の2通りは成功した。名前の一律の制限を新たに追加していない。

## 確認

Lean の実行は順番に行い、`LEAN_NUM_THREADS=2` を設定した。

|コマンド|結果|
|---|---|
|`lake build Yuta yuta Tests one-link`|成功、648ジョブ|
|`lake build Research`|上記の対象で成功、955ジョブ。C3 の全入口は17組中15組、163キー。Deep の fib は計画外、Pairs は全入口の証明書が得られない。|
|`python3 Tests/one.py`|成功|
|`python3 Tests/one_limits.py`|成功|
|`lake env lean --run Tests/OneReread.lean`|21組、変更検出1,796、効果なし43、見逃し0|
|`lake env lean --run research/MeaningRereadHintSurvey.lean 750`|単体750件と部品あり750件、全件で構築と照合に成功|
|`python3 research/scripts/meaning-reread/Inclusion17.py MAIN`|406件、増減なし|
|`python3 research/scripts/meaning-reread/HintBench.py MAIN NEW`、旧版ルート指定の比較|上記の55組と56組、どちらも成功|

`#print axioms` の結果は `acceptedWith`、`Surface.accepted`、`Closed.preserves`、`acceptedAssembly`、`acceptedClient`、`Covered.clientAfterLink`、`linkedNormal`、`entryScope`、`shareEntries_eq`、`placedMember?`、`fitAddresses?`、`logInsufficient` が `[propext, Classical.choice, Quot.sound]`。`addressSub_eq` は `[Quot.sound]`。

## 変更箇所

* Yuta/Surface 内の Reread、Values、Calm（削除を維持）、Approval、Closed、Certificate、Parts、SingleWorld、Worlds、PlacedEntries（追加）。
* lakefile.toml、research/MeaningAcceptance.lean、research 内の Clients、Contracts、Coverage、Original、Tests/Progress、progress.md、research/PrinciplesDeriveLink.lean、research/MeaningComputationTests.lean。
* research 内の MeaningRereadBoundary.lean、Inclusion17.py、HintBench.py、MeaningRereadProbe.lean、MeaningRereadRunning.lean、MeaningRereadThirdGap.lean、および本報告。

作業木の衝突記号は除いた。`git add`、コミット、インデックスの更新はしていないため、Git の未解決表示は残る。
