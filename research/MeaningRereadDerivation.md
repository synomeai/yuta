# 原文の導出とその意味

## 証明した文、残る文、ビルド

**閉じた文**（名前空間は `Surface.Reread.Judgement`）

```lean
Reads.sound (h : Reads D Φ Γ e t a) : Result D all home Φ Γ e t a
typeSound (h : Types D Φ Γ e a) (ok : TrueAt Φ) : Ty D.sig.fams a
Reads.move (r : Reads D Φ Γ e t a) (on : On Γ Δ e) : Reads D Φ Δ e t a
Steps.extract (step : Steps D Γ e t a x v I) (init : I c Φ)
  (ok : everywhere n x v c = .ok r) : Reads D Φ Γ e t a
Extracts.bodies (h : Extracts s M fragment) : BodyRule s M all fragment
```

第2段は全規則で証明した。第1段で証明したのは、各停止理由に対する条件を仮定した
`Steps.extract` と、その条件の一部を取り出す `returned`、`openedCover`、`reuse`。
**残る文**は次の通り。

```lean
(D : Declared s) → s.holes = [] → Extracts s M (Rests s)
programBodies (D : Declared s) (full : s.holes = []) : BodyRule s M all (Rests s)
```

`Program.right` までの証明は未完。上の第1の文が得られれば、第2の文は
`Extracts.bodies`、その先は既存の `Program.rightFromBodies` でつながる。
既存の定理の文と前提、核、照合器、受理条件は変更していない。

**ビルド**は `lake build Yuta.Surface.Capture` が成功（300 jobs）。
`lake build Yuta yuta Tests` は失敗した。既存の `Yuta/Surface/Compared.lean` に
次の2目標が残る。新しい証明を仮定なしで代入できる所まで進んでいない。

```text
28:2   ⊢ ws = []
31:2   ⊢ ValueIs s (fun x => x = η) M v e a (check deep body a)
```

**止めた理由**は、任意の表からの抽出と、任意の構文木での閉包の再利用に具体的な反例があるため。
下の2例はそれぞれ、初期表が空という条件と、成功した読みの後にも表が空という条件の片方を外している。
両方を仮定する `programBodies` の真偽は、この結果からは決まらない。

## 閉包の比較で見つかった例

`Empty7.lean` で `Reread.everything` に渡す構文木を直接作った。
`let make : N → N → N = fn(x) { fn(y) { match y { Z => x; S => Z; } } }` の後で、
`match make(Z)(Z) { Z => make(S)(Z); S => Z; }` を読む。x の束縛と参照の両方を
空文字にした場合、等式名を省略した match がその名前を隠すと `Syn.free` は判断する。
`Reread.term` と `Meaning.evalAt` はその場合は何も束縛しない。
同じ内側の関数が、最初の呼出しで捕捉した Z を二度目の S の代わりに使う。

| 捕捉名 | refs | 原文の評価 | 核 Z | 核 S |
|---|---|---|---|---|
| x | Z, x, S, Z | S | 拒否 | 受理 |
| 空文字 | Z, S, Z | S | 受理 | 拒否 |

`Parse.lex` の空文字は末尾の印で word が偽なので `ident` は通らない。この例の範囲は
構文木を直接受け取る API である。Lean の例では注釈の代わりに型の分かった恒等関数
wrap に渡して同じ型を与えた。これにより TRef の不透明な比較を使わずに済む。
`Empty7.noDerivation` は無条件で、`accepted` と `noExtraction` は
`Missing := (inner "").refs ["y"] = ["Z","S","Z"]` の下で証明した。
`Syn.free` は partial なのでこの等式だけを実行で検査する。`notRests` も無条件に通る。
従って例は任意の成功からの抽出を妨げるが、Rests 付きの文や Program.right の反例にはならない。

### 使用名の条件と実行の差

`Capture.lean` の `Uses k false b` は値の位置で外側の k を参照しうることを表す。
型の位置は `Uses k true b` とし、組のラベル、関数の仮引数、let のパターン、
match の選ばれたパターンと等式名が隠す名前を分けた。`Reads.move` は六つの判断の相互帰納法で、
外側の名前が両方にないか、両方にあり値と型がそれぞれ Ev で等しい場合に導出を移す。
`reuse` が必要とする範囲は次の通り。

```lean
def Covers (ps : List Surface.Param) (b : Syn) :=
  ∀ k, k ∉ ps.map Meaning.paramName → Uses k false b → k ∈ b.refs (ps.map nameOf)
```

`TrueAt Φ → Reread.Fits θ v c`、`sameWaiting p ps b g w v c = .ok (true,d)`、
`Covers ps b` の下で、次の含意を証明した。同じ枝の下で登録時と現在の環境を比較する。
`sameWaitingAgrees` から本体と引数列の同一性、要求型・使用する値・その型の一致を取り出す。

```lean
Reads D Φ (inputs θ w.view.vars) (.lam p w.params w.body) t (θ.act w.type) →
Reads D Φ (inputs θ v.vars) (.lam p ps b) t (θ.act g)
```

`Empty7.readsEmpty` は実際に Z の枝で空文字の変数を参照することを示す。
`missingCapture` は Missing の下で Covers を否定し、`reused` は同じ条件で
`sameWaiting` の成功を示す。`different` は無条件で、同じ Z を適用した二つの
`called` がそれぞれ Z と S を返し、両者が Ev で等しくないことを証明する。
`noExtraction` が否定したのは `Extracts s marks (fun _ _ _ => True)`。
手を入れるなら `Syntax.lean` の cases で等式名を追加するのを `e ≠ ""` の場合だけにするのが
この例への最小の修正候補。今回は適用していない。仮にこの修正を行っても、一般の Covers を
核で証明するには `Syn.free` についての展開補題を得られる定義が必要になる。

### 初期表を任意にした場合

`Empty7.arbitrary` では、反転関数を登録した表を最初から渡し、その名前を定数関数
`constZ` として解釈する。局所変数 x の核の項はその名前を Z に適用したもの。
実行は登録された本体を開いて S と比較し成功する。入力の解釈では x は Z である。
`Here`、`Rests`、`IsTy`、`In` と `everywhere` の成功がそろっても、この入力に
S を対応させる導出はない。この文には Missing も、空文字の識別子も使っていない。
これは任意の表と任意の型の合う解釈を組み合わせた場合の例である。
実行から表を引き継ぐ際には、その登録を作った本体の導出を一緒に渡す必要がある。

## 規則を決めた時点での照合

`Judgement.lean` に全構文の判断を先に定義した。`Reads D Φ Γ e t A` は、入力を与えた後の
核の項を使う。`D` は宣言の実例、構築子名、核のシグネチャを与える。
`Γ` は原文の名前と核の値・型の列、`Φ` はこの入力での等式の列である。
関数の規則では引数を一つずつ捕捉環境に加え、残りの原文に対する導出を要求する。
引数に任意の閉じたメンバーを代入するので、束縛のために実行器が作る名前を必要としない。
`Split` の選択肢は等式列の集合であり、順序はない。`impossible` は等式列からの矛盾を要求する。

以下は意味保存の証明に入る前に代表的な原文を規則に当てはめた結果。全テストの導出の機械的抽出ではない。

| 例 | 必要な規則、注意点 |
|---|---|
| OneReread の Box/Client.flip | 引数 b を `var` で読み、No は `Arm.hit`、Yes は `Arm.skip` の後に `hit`。右辺は引数列が空の `ctor`。 |
| Lex.ack、Indexed.zip | 再帰は `declared` と `Args`。添字の等式を `Equal.fact`、`Equal.inst` と `conv` に渡す。 |
| Local.lower、Local.either、Nest.steps | 閉包の本体は引数ごとに `fn` を開く。構築子の中の関数は `Fields`。高階の実引数に使う核の代表項について `Member` が必要。 |
| Count.both、Local.pred、Indexed.bottom | 組と rewrite は `pair`、`rewrite`、`conv`。absurd と空の match の枝は `impossible`。矛盾はその枝で別途示す。 |
| Bridge5.noBridge | `Γ` から u を取ればよい。大域名の表に u があるという条件を置かない。 |
| Conversion5.notPreserved | 入力 u = Z の枝で `firstTy u` と N を同一視する。生の核の文脈における型変換は要求しない。 |
| Flip5.derivedFalse | 誤った定数関数の代表項では、引数 Z で本体が返す S との対応を示せない。型と値で異なる代表項を使う経路はない。 |
| Retry6 | `h` の引数には反転関数の代表項を使う。ワイルドカードの let の後、tag の二つの等式の下で反対の構築子を得る。検査で残った未使用の登録は導出に書かない。 |

`Types.same` は共通の A の両辺とそのメンバーシップを取り、照合の向きを記録しない。
型の実例と等式族には形成の条件を持たせた。型の導出は原文の評価を保つために必要な情報への射影であり、型名の解決や一意性そのものを検証する仕様ではない。

## 第2段の意味

`Result D all home Φ Γ e t a` を展開すると次の文になる。

```lean
∀ {N K ρ w}, TrueAt Φ →
  Globals D all home (K + cost N) → Values D all (K + cost N) ρ Γ →
  Meaning.evalAt all N home ρ e = some w → At D.sig D.marks all K w t a
```

`Globals` は宣言名を評価した場合の対応、`Values` は入力環境の各変数の対応で、
既存の `Sees` からそれぞれ得られる。`Pattern.sound` と `Arm.sound` は
不一致を含めて評価器のパターン選択を保存する。`Results.fn` は部分適用では残りの仮引数を持つ
閉包を返し、最後の引数ではその環境で本体を読む。`typeSound` が型の形成と変換を扱う。
依存する型への代入と枝の等式からの変換はともに `Equal.sound` を使う。
関数を実引数ごとに比較する `Same.each` は結果の比較だけに使う。

閉じた引数の `Shut` と `El` を必要とする箇所を `Member` にまとめた。実引数、
等式の両辺、添字、組のパターンの第1成分が該当する。最後の条件は組の証明を分解する場合にも
第2成分の型を得るために使う。これらは導出の前提であり、照合器から自動的に得られた条件ではない。

## 第1段に残る作業

`everywhereCovers` は燃料について帰納し、成功した実行を返値、矛盾、要求に分ける。
`Steps.extract` はその木について帰納し、各枝を `compare`、`impossible`、
`split` に移す。表を捨てる前のケースと入力を表す等式列の対応を I とする。
`Steps` の各フィールドを実際の `sameBody` で満たす必要がある。

- 成功時は `returned` が `check` と `equalAt` を分ける。結果 r が `Unused d r`
  と `In L 0 r` を満たし、r への導出があれば、既存の `Unused.comparison` と
  `Comparison.sound` で比較先への導出が得られる。空の表からの成功では
  `Rests.done` から `Unused.empty` が出る。再試行後や、待つ関数が結果に直接出る場合の
  本体の展開と型の証明が残る。
- `.never` で終わる場合は `I c Φ → sameBody p name e a t v c = .error (.never ws) →
  ¬ TrueAt Φ` が必要。実引数や添字のメンバーシップが要る。
- `openedCover` は、分岐対象が型のメンバーなら、`Case.keep` の前後で表が違っても
  `planOfShapes` と `shapesCover` で合う枝を得る。実際の要求から対象の型を取り出し、
  I を再試行に渡す証明が残る。表が空だと仮定するだけでは `Retry6` の経路を扱えない。

従来の `Local`、`BodySyntax`、`Applied` は実行からの抽出を含む。新しい結果だけから
それらを導ける段階にないため残した。`Compared.lean` は `Program.compared` などが
要求する具体的な実行結果も返す。`At` だけからこの結果を復元することはできない。

## 検証とファイル

- `lake env lean research/Right/Flip7.lean` は成功。Box/Client の2構築子の模型で
  `accepted` と `reading` を別々に証明した。`preserves` は `reading.sound` で
  全ての K に対して At を示した。元のファイルからの自動抽出は行っていない。
- `lake env lean --run research/Right/Empty7.lean` は成功。上表の4通りと
  Missing の実行結果、wrap を使う比較の成功を検査した。
- `lake env lean --run Tests/OneReread.lean` は21組、変更を検出1727件、影響なし42件、
  見逃し0件。`MeaningRereadThirdGap.lean` は swapped が順に拒否、拒否、受理で own は全て受理。
  `MeaningRereadEtaGap.lean` は swapped を拒否、own を受理した。
- 変更したファイルは `Yuta/Surface/` の `Judgement.lean`、`Preservation.lean`、
  `Extraction.lean`、`Capture.lean`、`research/` の `Flip7.lean`、
  `Empty7.lean`、この `MeaningRereadDerivation.md`。

`#print axioms` の出力は以下の通り。

```text
'Surface.Reread.Judgement.Equal.sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Judgement.Same.sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Judgement.Pattern.sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Judgement.Arm.sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Judgement.typeSound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Judgement.Reads.sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Judgement.Steps.extract' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Judgement.Extracts.bodies' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Judgement.returned' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Judgement.openedCover' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Judgement.Reads.move' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.Judgement.reuse' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Flip7.accepted' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Flip7.reading' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Flip7.preserves' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Empty7.missingCapture' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Empty7.reused' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Empty7.different' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Empty7.accepted' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Empty7.notRests' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Empty7.noDerivation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Empty7.noExtraction' depends on axioms: [propext, Classical.choice, Quot.sound]
'Right.Empty7.arbitrary' depends on axioms: [propext, Classical.choice, Quot.sound]
```
