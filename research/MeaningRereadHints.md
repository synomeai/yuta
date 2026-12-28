# fn の訳を手がかりにする試作

**見込み**　試作を残す価値がある。核と `Program.right` の文は変更していない。既定の `useLambdaHints` は false に戻した。通常の λ を組み立てられるときは今までの読み方を使い、引数を開く必要が生じたときだけ手がかりを使う。

**受理の変化**　通常の翻訳結果を使った場合、確認した増加は Shift11 の special と同じ形の `guarded(refl)` 1件。旧方式で通って試作で落ちるものは最終試験の範囲で0件。全入力での包含は未証明。手で訳と候補を組み替えた場合には、別に1件の増加と候補破損による拒否がある。

**誤訳の受理**　試した範囲では0件。異なる手がかりが全て拒否されるわけではない。同じ振る舞いをする別の項を通す例は下記。

**残る証明**　局所の核の文脈への移し替え、候補の型、各引数での本体の比較、全構文の読みの基本補題、全場合からの導出、実際の入口の型付けと意味への接続。今回は証明を追加していない。全体ビルドは終了値1。直接の停止箇所は `Keeps.lean:112`、`Typing.lean:863`。

## 候補の対応

位置だけを世界をまたいで共有すると、同じ宣言を異なる型で使う場合と試行用の未知の型で使う場合に候補が混ざる。木に項を一つ書いても、特殊化のたびに木を複製するか、結局は候補を複数持つ必要がある。そこで試作では各 World が翻訳時の候補を持つ。読み直しの状態 Case には候補を登録しない。

* Terms.checked が λ を検査し終わった所で、実例のキー、位置、引数列、本体、外側の変数番号に対応する原文の名前、項、期待型を保存する。型・添字に入っても Scope.still で所有者を残す。試行中の候補はその世界に属する。
* 読む側はキーと位置で絞り、短縮記法を展開した構文も照合する。同じ場所の候補が複数あれば、項の検査と本体との比較を通るものを探す。候補を選ぶ規則から意味の一致は推論しない。実際の原文をもう一度読む。
* 原文の局所名を現在の View.vars から引き直し、枝の等式の下で settle して de Bruijn 順に代入する。参照されないスロットに値は不要。参照先がない場合は拒否する。自由な番号の範囲と、持ち込まれた予約名も調べる。
* 部品はその世界で読み、Take.linkTerm では所属する宣言の候補も Renaming で移す。項と型には同じ写像を使う。既に比較した宣言は従来どおり recorded と joined を通る。穴埋めは fillHoles が印字後に再構文解析してから翻訳するので、探索途中の位置を引き継ぐ必要がない。

順序だけを変えて、呼び出し側から先に型を決める案では、例えば `let f: N -> N = fn(x) { match x { Z => S; S => Z; } }` は既に型が決まっている。必要なのは未知の x を主語とする除去項で、期待型を知っても得られない。これを照合器で合成する場合は、依存する動機と枝の抽象化もそこで実装することになる。

## 型と本体の検査

最終項の部分項であることには頼れない。let の右辺を使わないときや、特殊化、部品の付け替え、計算後に消えるときにも照合はその式を読む。さらに差し替えた候補は元の宣言の部分項とは限らない。

Hints.context は必要な新しい定数とその型の依存先を集め、古い順に一時的な Kernel に外部の添字として足す。Hints.typed は Typed11.checkEntry と同じ OneContext.walk、sorted、Param.against で項と型を検査する。候補の型とその場所の期待型の両方を調べる。資源使用の検査は実際の宣言の核検査が受け持つ。手がかり自体は実行しない。

Hints.direct が本体を読めれば通常の λ として返す。外側の変数への要求は外へ返す。引数を開く場合などは、候補の型を検査し、引数全体を新しい定数にして、everywhere の各場合で check の結果と候補の適用を比べる。残りが関数型ならさらに引数を入れる。leaveBinder を出た後で返すのは代入した候補。再試行の間に候補を書き換えず、later は呼ばない。旧方式との比較用に待ち表のコード自体は残した。

## 実例と差し替え

`research/MeaningRereadHints.lean` は同じファイル名で parse し、build した世界の候補だけ、訳だけ、両方を差し替える。項のみを変える場合は、元の位置と原文による検索を通った後の結果を調べた。

| 入力 | 観察 |
| --- | --- |
| partial、branch、pair、nested match | 引数が一部だけの λ、内側の λ、構築子になった外側の変数、組の中、二重の分岐で新旧とも通る |
| inferred、instances | 後の引数から型を決める例と、同じ位置の M.f[M.N]、M.f[M.B] が通る。試行側だけ候補を消すと M.f[M.f.A] で拒否 |
| erased | 使わない let 右辺。核の計算結果は恒等関数。候補を消すと拒否 |
| law、部品、探索 | 法則の式にある λ と、Format の証明を含む例が通る。Spec A、Impl I、Client の2部品で、Client.f の候補の型に I.X、項に I.give が現れることまで確認した。分岐内の ?hole の探索結果1件を再翻訳して新旧で受理 |
| 反転関数を恒等関数へ変更 | 型は通るが引数ごとの結果で拒否。訳も一緒に恒等関数にしても拒否。二つの捕捉名の反転も本体の比較で拒否 |
| 値 Z、空型 E からの関数、型だけ N、項と型を Z と N | N → N の位置で核の型検査が拒否。計算で消える `(λ_. test) (dead Z)` も拒否。範囲外の番号と $0 は代入前に拒否 |
| E → N の位置に定数関数 | E の引数がないので本体比較だけでは違いは出ない。この例は最後の宣言との比較で拒否 |
| 自分自身の宣言名 | 元の正しい宣言に展開されるため受理。候補から始まる新しい再帰定義は作らない |
| Shift の generic(ident) と special() | 使わない guard の引数では両方向とも受理。各 y で Z と S を返す振る舞いは同じ。等式の引数に refl を与えると区別される |
| ThirdGap | 原文の結果が S(Z) で訳が Z の2版を拒否。どちらも Z の版は受理。原文の候補を残しても同じ。外側の候補も常に Z を返す関数に変えると本体比較で拒否 |
| EtaGap | 原文 S、訳 Z の取り違えを拒否。元の候補を残すと最後の比較で拒否。位置と原文を残して候補の項と訳だけを同時に取り替えても本体比較で拒否 |

Shift の `fn(y,w) { match y { Z => Z; S => S; } }` を使った `guarded(refl)` は、元から翻訳時に `the two sides differ`。照合に到達しない。一方で `fn(y) { match y { Z => fn(w) { Z }; S => fn(w) { S }; } }` なら翻訳に成功する。これが旧方式で `refl between different values` になったもの。試作は通り、原文と核がともに Z を返した。候補を generic(ident) にすると照合時に再び拒否する。関数の各引数での対応を、型の添字の計算上の等しさに格上げしていない。

### 通常の翻訳を通さずに候補を渡した場合の差分

* 旧拒否 → 試作受理はもう1件。上の generic 形の原文に対し、**special 形を翻訳した世界**を用意し、generic 形の元の位置・本体に special の項を付けた。照合は `guarded(refl)` を受理した。原文と核はともに Z。原文の最終結果を S に替えると拒否。通常の build がこの原文からその世界を作ったわけではない。照合成功から「翻訳器自身が選んだ項と同じ」という一意性は言えない。
* 旧受理 → 試作拒否は、正しい世界に対して候補だけを壊した場合。試行側の候補の削除、捕捉の反転、恒等関数、値 Z、空型からの関数、自由変数、予約名、消える不適切な適用、型だけ変更、型と項を同時変更、空型上の別の関数、全候補削除の12試験。また scopes の10例は各々、最終世界の候補だけを全削除すると拒否した。旧方式は候補を参照しない。
* 訳も一緒に変更して答えが異なる場合に新たに通ったものはない。差し替え試験の成功は健全性の証明ではない。

### 試作中の取りこぼし

* 全ての λ に候補を使う初版は LinearMerge の merge(r) を表す再帰結果に原文の変数名がなく拒否した。通常の λ 規則を先に使うことで解消した。さらに、自身の引数を分岐させる recursive の例では同じ問題が残った。直接の再帰結果が変数で、残りの引数が末尾に並ぶ場合に、候補だけを `f(r)` の形にする。核の宣言は変えず、候補は改めて検査する。
* `C(_) => fn(x) { match x { Z => l; S => E; } }` では、l の値を組み立てるフィールドに名前がない。変数番号だけを保存する版は拒否した。見えている l 全体を一つの捕捉として代入すると通る。上記2例とも回帰試験に残した。任意の相互再帰・深い再帰の内部変数も必ず書き戻せるという証明はない。
* Tool/Wc は毎回全ての名前を展開する比較では実用にならず、途中で中断した。既存の openedAt と byName を候補の比較にも先に使った。名前で決まらない場合にだけ全展開する。

## 証明の境界

以下は必要な文の概略であり、証明済みの定理ではない。

1. `Hints.typed d t a = true → Typed11.HasType d t a`。一時文脈の各新定数を、もとの入力の対応する型の閉じた値で置き換えてもメンバーシップが保たれること。局所の名前と型、枝の等式、世界から核への写像の整合がここで要る。
2. `Hints.same n a t u` の成功から、解釈後の `Same D Φ A T U`。比較のために入れた引数だけを局所化する。`Hints.under` は任意の引数ごとに本体の読みを取り出し、`Reads.compare` と `Reads.fn` で `Reads D Φ Γ (.lam p ps body) T A` を作る。候補を得た経路はこの規則に入れない。
3. 型付きの環境で読みの各関数を相互帰納する。成功なら `Reads`、`Types`、`Args` 等と返り値の型、停止なら `TypedRequest` または `DeadEnd`。新方式で開始した空の表が全ての経路で空であることも必要。分岐は `Cover`、`Reads.split`、`Reads.impossible`、型変換は `Equal` と `Reads.conv` を使う。
4. 完全な実行からの `ExtractsNamed`、`BodyRule`、`Program.rightFromBodies` への接続。Judgement の規則、`Reads.sound` と `typeSound` の文はそのまま使う。新方式に一本化した後は待つ定数に関する Origin、Trail、Expansion、Deferred、Case.keep、sameWaiting、stuckOn の証明が不要になる。分岐の被覆、局所変数の導入、引数列の型付けは引き続き必要。
5. 候補の再検査だけで `running w` 全体の型は出ない。Typed11.AllTyped 相当の事実は宣言の展開にも必要。Expansion11.FromBuild はこれを得る十分条件の一つで、証明済みの fromBuild はその仮定付き。別案は実行時の全項を証明書で再検査して certified を使うこと。どちらも今回の試作では行わない。Program の抽象的な前提から自動的に実世界の整合性が出るとは言えない。Program10 の人工の世界に対する問題は残る。

## 次に証明する文の形

下は略記。T、A、Γ はその枝の写像で移した項、型、入力。TypedFrame はまだ定義していない。Here に加え、実際の核の文脈と解釈の対応、局所と実行時の定義の型、比較対象の型、新方式の選択、空の待ち表をまとめる。候補が正しいという前提は置かない。

```lean
Hints.typed d t a = true → Typed11.HasType d t a

TypedFrame s M L θ v c Φ → Hints.instantiate h g v c = .ok (t,d) →
  d = c ∧ Member (language s M v θ) Φ (θ.act t) (θ.act g)

TypedFrame s M L θ v c Φ → Hints.same n a t u v c = .ok (true,d) →
  Same (language s M v θ) Φ (θ.act a) (θ.act t) (θ.act u)

TypedFrame s M L θ v c Φ → Hints.verify (check n b) ps g h v c = .ok (t,d) →
  Reads (language s M v θ) Φ (inputs θ v.vars) (.lam p ps b) (θ.act t) (θ.act g)

TypedFrame s M L θ v c Φ → IsTy s (One θ) L a →
  (∀ x f, Names v x f → (x == "refl") = false) →
  CheckedVisit Reads s M L θ v c Φ e a

TypedFrame s M L θ v c Φ → IsTy s (One θ) L a → In L 0 t →
  (∀ x f, Names v x f → (x == "refl") = false) →
  everywhere 256 (sameBody p name e a t) v c = .ok y →
  Reads (language s M v θ) Φ (inputs θ v.vars) e (θ.act t) (θ.act a)
```

各文には共通の `Declared s`、`s.holes = []`、名前の範囲、入力型と型の整合、関係する項がその型に属する条件が要る。verify では本体を再帰的に読めるという帰納仮定も使う。比較の両側の型は再帰の途中で保つ。最後に build、連結、照合成功からこの開始条件を得て、宣言の enter に戻す。ここを仮定のままにして従来の Program.right が出るとは主張しない。Refl8 の名前の条件は従来どおり Sees.knows から要る。Pair9 のような組で束縛するのは実際に採用した項の成分で、後から任意の代表に置き換えない。Input9 の恣意的な局所は型付きの開始条件の問題として残る。

## 試験と時間

`LEAN_NUM_THREADS=1`。変更前の yuta 実行ファイルをこの複製の .lake 内に保存し、試作の `useLambdaHints` を true としてビルドしたものと比較した。計時は経過秒で、同じ機械上での概算。

| 試験 | 結果 |
| --- | --- |
| `python3 Tests/one.py` | 両方 passed。変更前16.04秒、試作14.93秒 |
| `python3 research/scripts/meaning-reread/HintBench.py 変更前の実行ファイル 試作の実行ファイル` | Examples 直下の全ファイルと複数ファイルの組、計33組。全て成功、標準出力・標準エラーも差0。再計測3回の合計時間の中央値は旧1.34秒、試作1.35秒。初回1.32秒、1.69秒で、最初の Compiler 単体が0.016秒、0.360秒 |
| `lake env lean --run Tests/OneReread.lean` | 試作で21組、変更検出1727、結果不変42、見逃し0 |
| `lake env lean --run research/MeaningRereadHintSurvey.lean 400` | SourceSearch.program と parts、種0〜399を各400件。各400件が build 成功、各400件が新旧とも受理、差0 |
| `lake env lean --run research/MeaningRereadHints.lean` | 上の個別例と差し替え。終了値0。探索は1件。既定を戻した後にも再実行 |
| `lake build yuta Tests.SourceSearch Tests.OneReread` | 成功 |
| `lake build Yuta yuta Tests` | 失敗。下記2ファイルが直接の停止箇所 |

既定のままでも MeaningRereadHints.lean と MeaningRereadHintSurvey.lean は `Reread.everything ms b (hints := true)` と false を明示して比較できる。CLI と OneReread の試作側の再現時だけ Reread.lean の `useLambdaHints` を true にしてビルドする。既定を false にしても候補を記録する費用は残るので、変更前の時間には変更前の実行ファイルを使った。

## 既存の証明への影響

* `Keeps.lean:112` の keepTerm。新しい Hints.lambda、従来の lambda、期待型がない場合の wrong に分かれ、既存の自動化では閉じない。
* `Typing.lean:863` の readTerm。従来の h.lambda の結論と、hintKey で分岐する term の型が合わない。
* これらより先の全ファイルを再検査できたわけではない。定義を展開する Origins.trackTerm、Spoken.speakTerm、Halts の λ 分岐も見直し対象。前回の Compared.lean の2目標は未修正で、今回はそこまでビルドが進んでいない。既定を戻しても View が任意の証明では新分岐が残る。

変更は Yuta/Surface の World.lean、Terms.lean、Take.lean、Reread.lean と、research の MeaningRereadHints.lean、MeaningRereadHintSurvey.lean、HintBench.py、本報告。核、定理ファイル、既存試験を編集していない。
