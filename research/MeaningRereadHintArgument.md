# 手がかりを引数に取る照合

## 目標と現在地

**最後の文は未証明。main に入れる条件はまだ満たしていない。** 次が単体プログラムで目指す文。Surface.Reread の内側で、完成したプログラムを対象とする。部品を連結するときは全体を一つの部品とする `wholeOf` を各部品の配置に替える。

```lean
∀ (H : Tables) (all : List Module) (b : Built) (full : List Module),
  Surface.build all = .ok b →
  b.world.written all = .ok full →
  everythingWith H all b = .ok () →
  let ps := wholeOf full b.world
  let pieces := ps.map Placing.piece
  let srcs := Placing.sources full ps
  ∀ {m x r p ts N w}, meant? pieces m x = some r →
    Meaning.evalAt srcs N m [] (.name p x ts) = some w →
    ∀ K, At b.world.env.kernel.fams.sig (marksOf pieces) srcs K w
      (r.val.1.map.glob r.val.2.key) (r.val.1.map.act r.val.2.ty)
```

これは仕様案。完成、穴なし、対象の宣言を選べることが必要。未完成の `Built` まで含めた上記の含意は主張しない。原文は `oneName` と法則の処理の後。今回 Lean で通した `answerOfVisits` の入口は `certifyWith H` で、さらに `VisitsRead` を仮定する。証明書検査の成功を `everythingWith` の成功だけから得ていない。両入口とも手がかりを引数に取り、内容・出所に仮定を置かない。

|区分|前提と取得箇所|
|---|---|
|ア|照合成功、候補の局所代入後の核での型検査、全葉の比較。通常の λ では直接の読みが成功する。名前の選択と評価成功は上の文の入力。|
|ア（証明書を使う場合）|`certifyWith H` が検査する閉じた配置、宣言の対応、名前・構成子・等式の印、部品間の対応。`Declared` と `holes = []` もここから取り出した。|
|イ|核のログから `Declared`、宣言を push した時点での項の型。成功した push からの導出は Typed11.pushed。この補題は以前の研究用ファイルにある。今回の本体に、push 後の `running` の全項の導出は移していない。|
|ウ|実際に展開する `running w` の全項がその宣言の型を持つこと。部分適用で使う引数の導出、局所文脈と枝の解釈が一時核の代入と整合すること。後二者は入力を検査した上で読みの帰納法と代入補題で導く必要がある。|

**受理比較**　削除前に同じ統合済みソースから旧版と試作の実行ファイルを作った。Examples の全95ファイルを含む56組で終了値・標準出力・標準エラーの差0。55組成功、未完成の Format/Draft は両方拒否。通常と部品付きの生成各750件は両方で全件 build・受理。one.py と one_limits.py（受理191、拒否180）も両方成功。意図して変えた Shift の `guarded(refl)` と別の証人を付けた世界は拒否から受理に変わり、双方とも原文と核が Z。受理の単調性の一般証明はない。

**削除**　照合の `Waiting`、`Case.waiting`、`later`、`sameWaiting`、`Case.keep`、`stuckOn`、登録名を追う処理、切り替えを削除。由来・再試行の表・展開・保留した代表に依存した旧モジュール `Beta`、`Waiting`、`Registration`、`Origins`、`Retries`、`Fundamental`、`ReadClosures`、`ReadFunction`、`ReadObservation`、`ReadLambda`、`ReadHead`、`ReadArguments`、`ReadVisits` と旧 `Calm`、`CallPath`、局所構文に限定した `Derivation` を削除。`Program.localRight` も旧経路とともに外した。未移行の旧証明には、消した定義への参照が残る。翻訳器の未解決の穴を表す `.waiting` は別の機能。

**残る文**　中心は `VisitsRead s M`。読みの相互帰納（正常終了、矛盾、要求）、入力の型が実行中に保たれること、手がかり検査に使う一時核からの型の移送、実際の入口への接続が残る。無名関数の成功、宣言の比較、検査済みの証明書からの接続は条件付きで閉じた。`Program.right` は未証明。旧 Program10 は型の前提を検討する理由で、今回の実装でも同じ反例になるとは確認していない。

**ビルド**　新経路と実行系の指定ビルドは成功（462 jobs）。`lake build Yuta yuta Tests` は旧 `Yuta/Surface/Typing.lean` で失敗。詳細は末尾。

## 取り込み

衝突印をファイルごとに読んで解消した。git は使っていない。

* Compared、Programs、Speaks は HEAD を基準。Reread も HEAD の試作を基準に、main の比較用引数の局所化を維持した。再帰の結果は `equal.holds` の内側で決まる。
* Syntax は HEAD の全域な自由名計算を main の `Syn ν` と `Param.name` に合わせた。Halts、Structural、Versions、Tests/SurfaceNames、Tests/one.py、research/Right/EtaGap は main の名前解決・実行 API を採った。自動統合された `Refusal` を維持。
* docs/hypotheses.md は main の行を基準に両側の項目を残した。同じ番号は重複させず、48 は同じ節の直前の行、51・52 は共通、53 は更新された記述、55〜62 は main の項目。ほかの docs は触れていない。

## 実行と証明の境界

`Tables.ofBuilt` が全体・各部品・試行の候補列を入口で集める。単体の `compare` は `compareWith w.hints` に、証明書の `certify` は `certifyWith (fun p => p.world.hints)` に渡す。表が足りなければ空列を渡す。読みの途中で World の表は引かない。`Hints.checked` が候補を集める唯一の箇所。実例名、位置、原文の一致は探索の絞り込みにだけ使う。構成子は従来の規則で選ぶ。`Reads` に候補を追加していない。

`direct` で項が得られればそのまま返す。外側に属する要求は外へ伝える。引数自身の分岐か矛盾を処理するには候補が必要。空の枝集合でも型検査を省かない。候補ごとに本体を読み直すと、その中の別の候補の検査を繰り返す。そこで `under` と `leaves` が本体を候補に依存せずに読み、各葉の引数、目標、値、その枝の状態を保存する。各候補を同じ開始状態で代入・検査し、全葉に対して `equalAt` を実行する。候補自体が同じだったり、同じ位置に候補が複数あっても良い。候補数に対して葉の保存分のメモリが増えることはない。分岐自体が増える場合は葉の数に比例する保存が必要。

## 候補を取り違える場合と時間

* `Tests/LambdaHints.lean` の `wildcard` は同じ `f[A]` を `N` と `B` に実例化する。`i : N` の `_` が S と T に写される。枝の `Pack(i,a)` の添字と目標の `Box[A](i)` は現在の i で読み、x と y でも分岐する。各実例の候補は9個。同じ原文位置のものを一つに制限するとどちらの実例でも拒否。片方の実例を取り去っても拒否。全列を逆順にしても成功した。枝の等式で i が特化する例であり、任意の依存する動機を扱えるという証明ではない。
* `Tests.LambdaHints` のもう一つのプログラムは Z と S を入れ替える関数。同じ型の恒等関数だけに替えると `everythingWith` と `certifyWith` で拒否。空列も拒否。不正な候補の後に正しい候補を残すと両方成功。`Hints.retry` は `test h v c = .error (.wrong m)` なら `choose test h (k::ks) v c = choose test k ks v c` と証明した。次の候補では環境、枝の等式、番号を含む v と c がそのまま使われる。成功についても `instantiate_sound`、`verify_sound`、`lambda_sound` が終了状態と開始状態の一致を与える。
* `research/MeaningRereadHints.lean` で部分適用、枝、組、消える値、型の推定、複数実例と試行、法則、入れ子、再帰、連結、探索の成功を再確認。違う関数、型違い、捕捉の逆順、範囲外の変数、予約名、隠れた型違いの引数を拒否。Third と Eta で答えが変わる入れ替えも拒否し、両方を書き替えた場合も拒否した。Third の Z と Z は受理。Shift の同じ答えを返す別の証人は受理し、その誤用（S と Z）は拒否。`guarded(refl)` は本来の手がかりで通り、generic の候補への置換では引き続き拒否する。試した範囲で違う答えの訳の受理は見つかっていない。

`lake env lean --run research/MeaningRereadDepth.lean`。各深さで、正解一つと、常に Z を返す候補をその前に置いた場合を比較。単位は μs。翻訳を除く一回の照合。旧試作と最終測定で機械の負荷が違うので、同じ列の増え方と同じ版での比を見る。

|深さ|旧試作 1|旧試作 2|今回 1|今回 2|
|---:|---:|---:|---:|---:|
|1|938|1099|1558|1204|
|2|2042|4340|2232|4335|
|3|14057|8616|3147|6143|
|4|13447|58517|4902|7600|
|5|14646|79350|7051|14397|
|6|25401|257118|12191|22484|
|7|36260|657317|12754|30018|
|8|52208|1210585|20946|42195|

深さ8の比は約23倍から約2倍になった。`choose` に入る前に全葉があり、`verify` は内側の読みを呼ばない。候補の数だけ再帰していた経路はない。分岐の数、比較する項の大きさ、直接の読みが途中で止まるまでの費用は別途かかる。実行全体の多項式上界は証明していない。

## 型と証明の範囲

`HintScope.lean` の `Hints.prepare_live`が捕捉を現在の値に置き換えた項の範囲を保証する。`Hints.typed_sound` の結論 `HasType d t a` は次の核の導出。

```lean
_root_.Param.Types d.fams.sig d.module.scope.ctx
  (d.module.scope.at_ (d.entry t)) (d.module.scope.at_ (d.entry a))
```

`instantiate_sound` の `TypedAt` は同じ一時核で、候補に書かれた型と、枝で計算した期待型の両方にこの導出を返す。`same_sound` は各葉の `Comparison`、`verify_sound` は全葉の成功を返す。`checked_sound` から先は、選んだ位置や所有者を使わない。`under_cover` と `leaves_cover` で毎回の読みから `Covered` を復元する。直接読めたときとの選言が `lambda_sound`。

`VisitsBody.lambda` は `Declared`、穴なし、`Here`、真の枝の等式、refl の名前条件、目標の `IsTy`、子の `VisitsBody` と `LiveBody` の下で、任意の H について次を示す。

```lean
Hints.lambda H p ps body a readBody base first = .ok ((r,b),d) →
  d = first ∧ b = a ∧ In L 0 r ∧
  Reads (language s M base θ) Φ (inputs θ base.vars) (.lam p ps body) (θ.act r) (θ.act a)
```

`LiveBody` は、局所名が範囲にあるとき子の読みの結果もその範囲にあるという文。空の定義域では引数のメンバーシップを仮定できないため、これを解釈と独立に要する。`VisitsBody.direct` は直接の読み、`VisitsBody.steps` は候補を使う読みを処理する。新しい束縛の下でグローバルな宣言の意味が変わらないことを `language_ext` で証明した。`Steps` の3条件を子の `CheckAt` から得る。引数を閉じる箇所は `belowReads` と `directReads`。候補の正しさを与える仮定はない。ここで得たのは成功時の原文の導出で、λ 自体の外への要求や型のメンバーシップまでではない。`Reads.fn`、`Reads.sound` と `typeSound` の規則には H を足していない。

### 残る帰納法と入口

```lean
def VisitsRead (s : Sig) (M : Marks) : Prop :=
  ∀ (H : Hints) (e : Syn), VisitsBody s M e (check H deep e)

-- 証明済み
extractsOfVisits (D : Declared s) (full : s.holes = []) (read : VisitsRead s M) :
  ExtractsNamed s M (fun _ _ _ => True)
```

1. `Compared.lean` の `CheckAt` が正常終了、矛盾、要求をまとめる。成功なら解釈の拡張と `Reads`、never なら `¬ TrueAt Φ`、要求なら `TypedRequest` が必要。各燃料でこれと `LiveBody` を一緒に供給する相互帰納が未完。`keep H n` が全ての読みで成功時に元の名前・等式を保つことは証明済み。これだけでは値がどの型に属するかは出ない。
2. 現在の `VisitsRead` は十分条件。任意の `Here` と `AtRetry` に広げてあり、実行で得た型の根拠をまだ持たない。ここを無条件に証明できるとは見ていない。特に `running` が使う値と、関数を適用するときの引数の導出が必要。実行で確認できる入力に限定し、その証拠を `Program.told` から `enter`、各枝、子の実行に渡す。候補の型は `TypedAt` を使い、一時核で追加した外部名と解釈の対応から `El s.fams (θ.act t) (θ.act g)` を得る必要がある。型の根拠全体を H についての仮定に置かない。
3. `sameBodyError` は `equalAt` から外へ要求が出ないことを使い、要求・矛盾を本体に戻す。成功なら `equalAtSame` と `Same.ofMeets`。`fromVisits`、`extractsOfVisits`、`ExtractsNamed.bodies`、`entriesOfBodies`、`Program.rightFromBodies` がこの後をつなぐ。`rightOfVisits` と `answerOfVisits` は `∀ H : Piece → Hints` で `certifyWith H` の成功と `VisitsRead` を仮定。後者は `meant?` の実際の戻り値を使う。最終的には冒頭の入口で必要な検査の成功を導き、帰納法の仮定を外す。旧 `Program.right` をこの条件付きの文に置き換えていない。

### ウを毎回の検査に変える場合

`compareWith` が `running w` を作る時点と証明書の `placing` 後の検査で、各 (名前, 項) の宣言を見つけ、`Hints.typed w.env.kernel t e.binding.ty` を要求する案。`Ground.defs` の範囲や、名前に対応する値の計算上の一致だけからはこの導出は出ない。未挿入。宣言を新たに検査する代わりに、元の導出から `running` への移送を証明できれば費用は要らない。局所の引数は核の適用の導出の反転と代入、枝では `shapesCover` で与えた値による解釈と追加した仮定の対応が必要。この部分を毎回検査する案なら `apply` の引数と `enter` の局所値を `Hints.context` に置いて検査することになるが、枝の等式を仮定する変換があるので、単なる再検査の受理への影響と費用は未確認。

`research/MeaningRereadTiming.lean` で全体、部品、試行の `running` の再検査を計測した。単位は μs。対象の全項が通った。

|入力|項数|照合|再検査のみ|
|---|---:|---:|---:|
|Lex|3|28448|5459|
|Indexed|26|84140|55809|
|Nest|126|194638|281718|
|Compiler|5|26861|5530|
|Box 3部品|30|52022|8223|

合計は照合386 ms、追加357 msほど。インタプリタでの目安で、毎回の再検査には無視できない費用がある。

## 文の対照

同じ変更をする引数はまとめた。左の旧経路を仮定にした証明は新しい定理の証明に数えていない。

|対象|変更前|変更後|
|---|---|---|
|読みの実行を含む文| `check n e a`、`term n e want`、`enter p name …`、`sameBody p name …` | `check H n e a`、`term H n e want`、`enter H p name …`、`sameBody H p name …`。相互再帰のほかの関数も同じ。旧 `lambda n p ps body g` は `Hints.lambda H p ps body g (check H n body)` |
|名前の範囲と状態| `Plain` は fresh、part、wait を除く。`Later` は待ち表の保存を含む | fresh と part を除く。既存名、番号の単調性、等式、部品、族、新しい名前の由来を保存 |
|要求と被覆| `.open_ u b ws`、表を引き継いだ枝の `Covered` | `.open_ u b`、再試行先は `{z with next := c.next}`。`everywhereCovers` の外形は同じ |
|比較| `sameBodyError` が wrong または `comparisonStart` の失敗を返す | wrong または `check H deep body a` の失敗を返す。比較用の要求は `equal.holds` 内で終わる |
|状態の保存| `keep : ∀ n, Keep n`、待ち関数の呼び出しを含む | `keep (H : Hints) : ∀ n, Keep H n`。普通の λ と検査した λ はどちらも開始状態を返す |
|宣言を読んだ証拠| `Read` は `enter … = .ok r` と無名関数を制限する条件 | `∃ hs …, … ∧ enter hs … = .ok r`。入口で H を与え、成功後に列を隠す |
|`Program.here`| `c.waiting = [] ∧ v.vars = [] ∧ Here …` | `v.vars = [] ∧ Here …` |
|`Program.told` の通常の本体| `enter … = .ok r` と本体の各読みの `Rests` | `∃ hs …, Here … ∧ enter hs … = .ok r`。refl の分岐を維持。`Program.join` もこの `Read` を使う |
|宣言の帰納| `BodyRule s M all (Rests s) → Entries …` | `BodyRule s M all (fun _ _ _ => True) → Entries …`。各実行は任意の hs。開始・終了表への条件を外した |
|`fromVisits`| `AtRetry` に表の履歴があり、失敗時は `DeadEnd` と表付きの要求 | `AtRetry` は真の Φ と拡張した解釈での `Here`。矛盾は `¬ TrueAt Φ`、要求は `TypedRequest`。元の等式は `Here.good.facts`、外側の Φ は別に運ぶ |
|`VisitsRead`| `first.waiting = []`、`Rests`、履歴、`Covered` の下で `CheckedVisit Semantic …` | `∀ H e, VisitsBody s M e (check H deep e)`。結論は `CheckAt`。対象を広げた十分条件で、未証明 |
|旧 `compared` と新経路| 空表で終わる枝と `Meets` を選ぶ | `extractsOfVisits` は3条件から枝全体の `Reads` を作る。旧 `Program.compared` の存在命題そのものは再証明していない |
|`rightOfVisits`| `Declared → holes = [] → VisitsRead → Program → … → At …` | `∀ H, (certifyWith H l ps srcs).isSome = true → VisitsRead … → Joined … → Names … → evalAt … = some w → ∀ K, At …`。宣言、穴、Program は証明書から得る |
|`Program.right`| `Declared → holes = [] → Program → views … → Names … → evalAt … = some w → ∀ K, At …` | 文自体は据え置き、旧証明は通らない。新経路で通ったのは別名の条件付き定理のみ |

## 公理と実行結果

指定ビルドでの `#print axioms` 出力の抜粋。

```text
'Surface.Reread.Program.join' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.certifyWith' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Judgement.typeSound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Judgement.Reads.sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Hints.prepare_live' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Hints.typed_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Hints.instantiate_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Hints.same_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Hints.verify_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Hints.retry' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Hints.checked_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Hints.lambda_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Judgement.extractsOfVisits' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Judgement.VisitsBody.lambda' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.keep' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.answerOfVisits' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.rightOfVisits' depends on axioms: [propext, Classical.choice, Quot.sound]
```

* `lake build Tests.SourceProof.CertifiedReading Yuta.Surface.Keeps Yuta.Surface.Checked Yuta.Surface.Coverage Tests.SourceProof.ReadPatterns Tests.LambdaHints yuta Tests.OneReread` 成功。新しい証明、候補の回帰試験、実行ファイルの区切り。
* `lake build Yuta yuta Tests` 失敗。直接の失敗は `Yuta/Surface/Typing.lean` だけ。15行目の旧 `Unrestricted` 以降、旧 `Ready`、H なしの読み、`waiting`、`reached`、`outside` などの参照が残る。依存順に `Yuta/Surface/Here.lean`、`Speaks.lean`、`Speech.lean`、`Spoken.lean`、`Programs.lean`、`Halts.lean`、`Certify.lean`、`Tests/Certified.lean` が検査まで進めない。停止性や証明書の利用側をビルド対象から外していない。`Program.right` とそれに依存する定理の公理は未確認。
* `python3 Tests/one.py` 成功。`lake env lean --run Tests/OneReread.lean` 成功、21組、検出1727、影響なし42、見逃し0。`one_limits.py` でも旧版、切替前の試作、整理後の三つで受理191、拒否180。
* `MeaningRereadHintSurvey.lean 750` は生成に失敗した入力を件数に入れず、各750に達しなければ失敗する。削除前と整理後に全件成功。`HintBench.py` の Examples 全体では旧版と削除前の試作が31.0秒と28.1秒、別の測定で旧版と整理後が59.4秒と40.0秒。いずれも差0組。負荷差が大きく、高速化率は結論にしない。

## ファイル

* 取り込みの12ファイルは上の「取り込み」に記載。核の変更なし。
* `Yuta/Surface/` の実行と証明の変更は `Reread`、`Agreement`、`Cases`、`Values`、`Meets`、`Inputs`、`Facts`、`Says`、`Looks`、`Calls`、`Checked`、`Keeps`、`Reads`、`Here`、`Branch`、`Compared`、`Paths`、`Judgement`、`Preservation`、`Capture`、`Coverage`、`ReadPatterns`、`HintScope`、`HintSound`、`HintCover`、`HintReads`、`LambdaVisit`、`Extraction`、`FromRuns`、`Declarations`、`Parts`、`Certificate`、`CertifiedReading`、`Certify`。証明書の構築と検査を `Certificate` に分け、後続の利用側を `Certify` に残した。削除は冒頭に列挙。
* `Tests/LambdaHints.lean`、`research/` の `MeaningRereadDepth.lean`、`MeaningRereadTiming.lean`、`MeaningRereadHintSurvey.lean`、`MeaningRereadHints.lean`、`MeaningRereadThirdGap.lean`、`HintBench.py` と本報告。過去の研究用反例全体の API 移行はしていない。
