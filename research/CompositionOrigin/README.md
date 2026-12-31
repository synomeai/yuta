# 代入・合成・観測の共通部分

[Kernel6 の設計](../../Yuta/Kernel6/architecture.md) に対する研究。現行核と Kernel6 の実装には変更を加えていない。Lean で証明した命題の範囲を以下に記す。研究史上の新規性は主張しない。

```sh
lake build research.KernelFoundations research.CompositionOrigin.Audit
lake env lean -DwarningAsError=true research/CompositionOrigin/Audit.lean
python3 Tests/layers.py
```

[Audit.lean](Audit.lean) はこの実験と参照する一般定理の公理依存を表示する。標準の propext、Quot.sound、Classical.choice 以外は使っていない。

## 共通する数学

ある操作 R が入力 a を出力 b につなぐとする。b には返り値と資源状態の組を入れてよい。「次に S を行う」は中間の b を存在量化する関係合成。「最後に Q を満たせる」は R に続けて、成功という一つの結果だけを返すテスト Q をつなぐ合成になる。

    (R ; S)(a,c)  ⇔  ∃ b. R(a,b) ∧ S(b,c)
    pre R Q a     ⇔  ∃ b. R(a,b) ∧ Q(b)
    pre (R ; S) Q  =  pre R (pre S Q)

純粋な関数 f では pre (graph f) Q = Q ∘ f。これにより、構文上の代入を実行する関数にも、評価済みの値を環境に積む実行関係にも同じ合成則を適用できる。両者の意味の一致は別途必要で、[OpenCore の letGap](../OpenCore/Experiment.lean) が無条件の一致を反証する。

[Relation.lean](Relation.lean) の left、representation、recover は逆方向を扱う。任意の結果述語が使えれば、単集合 {b} をテストすることで R(a,b) が分かる。さらにある述語変換 F がこの形で表せる必要十分条件は空を含む任意の和集合を保つこと。これは存在的な pre の特徴付けであり、全ての安全性判定に適用できるわけではない。

[Safety.lean](Safety.lean) では image R P ⊆ Q と P ⊆ box R Q の同値を証明した。box は全ての出力で Q が成立することを要求する。R を固定した外部資源との合成関係にすると、image が分離積、box が分離含意になる（spatial、wand）。つまり資源条件の合成と、ある条件を満たすのに必要な残りの条件を、同じ関係の両方向から読める。ただし、どの資源を合成可能とするかは入力に残る。

[Context.lean](Context.lean) では型や処理段階ごとに対象の集合を変えられる。許された操作を列としてつなげ、最終テストを手前に引き戻す。全経路・全テストについて x の成功が y の成功を含意するとき x を y で置換できる。この関係は原始テストと操作を保存する最大の関係（stable、greatest）。双方向にすると観測同値。recover により、観測の引き戻しがすべて同じ操作は、出力も観測同値になる。各引数を固定した一穴操作が許されれば、二引数の同時置換が従う（twoSlots）。依存型で片側の置換が他方の型を変える場合は型の移送が必要。

## 六つの検証

### 1　型と資源の条件は独立に判定できるか

[JointRows.lean](../JointRows.lean) の `independent_iff` と [Resources.lean](Resources.lean) の反例 `Contract.needIndex`。値と状態の許容関係 R(v,h) が A(v) ∧ B(h) に分解できる必要十分条件は、許された二組 (v,h),(w,k) の組み替え (v,k) も許されること。参照が指すセルを持つという条件では破れる。[Information.lean](../Information.lean) の `profile_iff` を R に適用すると、値の要約 tag で残りの条件を指定できるのは、同じ tag の全値が許す状態集合が等しいときに限る。型に資源条件を添える候補を比較する基準になる。依存型の構文や宇宙の導出までは扱わない。

### 2　操作から空間合成を復元できるか

Space.ambiguity の状態は 0,1,2。2までの加算と、空としか合成できない排他的な和は、ともに単位・交換・部分結合・結果の一意性・消去律・正性を満たす。「非零なら読めて状態を変えない」は両方で局所的。何回読んでも 1 と 1 を合わせられるか分からない。

一方、自然数で a を取り出した残りが全ての閾値テストで b と一致すれば、元は正確に a+b（splitByTests）。取り出しが減算である仮定に空間的な情報が入っている。閾値を1までに絞ると復元できない（incomplete）。一般の join が step だけから決まるという結論は得られない。

### 3　保存量を遷移から発見できるか

Pool は空き、到達可能、失われたスロットの三成分。確保・解放・最後のハンドル喪失だけを許す。universal は任意の値域について、全遷移で値が変わらない関数が必ず総容量の関数になることを証明する。加法性は仮定しない。exactReach は到達可能性が「総容量が等しく、喪失数が減らない」と同値であることを示す。証明は一旦すべての生きたセルを戻し、必要な数だけ失い、再確保する。漏れを禁止するには初期・終了時の喪失数などを別途制約する。セルの同一性や断片化はこのモデルにはない。[既存の普遍加法的不変量](../ResourceOrigin/UniversalConservation.lean) とは対象と仮定が違う。

### 4　いつ消去できるか

[Vector.lean](Vector.lean) は [DependentClients](../DependentClients.lean) の文脈を一般枠に入れ、代入の両引数の置換を twoSlots から証明する。上限1の合否だけなら cost の 0,1,超過で十分。消去後も再検査すると二成分の六分類になる。ghost x と x 二回を連結した項は消去前3回、消去後2回でどちらも超過。任意予算での残量まで保存するには厳密な回数一致が必要（erase、gap、residual）。

効果のある未使用式では、全状態述語を観測できるとき、結果を捨てた実行関係が恒等なら消去できる。失敗を明示した全称的な部分正当性でも、全条件で同値となる必要十分条件は失敗がなく成功関係が恒等であること（deleteExact）。片方向の保存には deleteSafe を使う。発散だけなら有限結果が空、違反なら none を含む。両者を区別しない成功関係だけでは不十分（hiddenFault、mayGap）。任意の発散を検出する定理ではない。

### 5　返り値が資源を共有するとき何を伝えるか

[OpenCore](../OpenCore/Experiment.lean) の escape と rejectsEscape は、何度でも作れる解放関数を独立に二つ使えるとは限らない例。[Capture.lean](Capture.lean) は公開された減算閉包群に対する任意の有限呼び出し列を扱う。実際の Call 導出に対し、必要十分な情報は各ハンドルの残量と、残量が正の間の別名関係（exactProfile、contextual）。残量0とセル不在は区別できない。アドレス比較や補充を許すとこの結論はそのまま使えない。

識別には i を反復し、使い切った後に j を一度試せばよい。各残量が高々 N なら長さ N+1 までで十分、N>0 では最悪時に必要（bounded、sharp）。下限の証人は残量 N を共有する二つの参照と、各自 N を持つ二つの参照。これは各テスト列の長さでありテストの総本数ではない。親から子への任意の移転や借用期限を含む完全な高階論理は未証明。

### 6　利用者の操作だけで観測まで決まるか

Terminal.notForced では二ビットの値に対し操作は同一で、最後に読めるビットを変えると同値が変わる。選ぶ必要があるのは少なくとも終端の判定と許される文脈。そこから新しいテストが既存の置換関係を狭めるかは必要十分条件で判定できる（redundant_iff）。basis は情報を増やさない正の性質をテストの共通部分の和として表す。notSingle は単一のプログラムによる表現可能性との違いを示す。

## 合流実験

[Joint.lean](Joint.lean) ではベクトルの各参照を OpenCore の減算に構造的に翻訳する。引数のセルを a、捕捉セルを p とし、最後に p を一回使う。両方のセルが存在するとき、要求量 d の呼び出しが通る条件は次の通り。

| 配置 | 成功条件 |
|---|---|
| a と p が別 | a に d 以上、p に1以上 |
| 同一 | 共有セルに d+1 以上 |

joint は同じ代入について型添字、純粋な出力と長さ、消去後のアクセス列の成功条件をつなぐ。値の計算は Dependent、アクセス列は OpenCore の評価であり、単一の依存型実行機上での完全なシミュレーションではない。

観測は呼び出し全体の成否。消去前後を独立にテストする。両セルの予算上限 K が正で、別配置も試せる場合は各回数を K+1 で飽和させれば正確。常に共有なら K で飽和させれば正確（capped、shifted）。K=1 では前者が六分類、後者は未使用・消去側だけ使用・実行にも使用の三分類（six、three、realized）。これは引数の需要の分類であって Grant の個数ではない。上限を外せば完全な回数一致が必要（erasureExact）。

## 文献との接点

- [Monads Need Not Be Endofunctors](https://lmcs.episciences.org/928) は型付き構文の代入を相対モナドとして扱う背景。Vector は既存の代入を一穴操作として受け取る。Substitution は束縛を含む項の作用を組み立てる。束縛構文そのものの自由性は未証明。
- [Dijkstra Monads for All](https://arxiv.org/abs/1903.01237) の計算と仕様の関係、[A Framework for Dependent Types and Effects](https://arxiv.org/abs/1512.08009) の依存型と効果の区別が関係する。
- [A Categorical Approach to Syntactic Monoids](https://lmcs.episciences.org/4505) は文脈が誘導する商の背景。[Resource convertibility and ordered commutative monoids](https://arxiv.org/abs/1504.03661) は変換の向きを保持する資源理論の背景。
- [Footprints in Local Reasoning](https://arxiv.org/abs/0903.1032) と [Proof Pearl: Magic Wand as Frame](https://arxiv.org/abs/1909.08789) は局所性と分離含意の関連文献。

## 更新された構築計画の段階3・5・6

[Distribution.lean](Distribution.lean) は [数学的基盤の第6節](../../Yuta/Kernel6/foundations.md#composition) で区別された四つの問いを扱う。

1. **全出力数の検査**　恒等・逐次・並列の閉性を満たし、しかも入力0から出力を増やせない規則でも、任意の k に対し、出力 k+1 個まで全入力で個数保存と同じ答えを返し、1→k+2 を初めて許す規則を構成できる（late、noBound）。有限個の例から生成規則を確定できない。
2. **判定を共有する条件**　任意の反復判定 R に対し「W(1,n) と n=1 または R が全 n で同値」となる必要十分条件は、破棄・複製が各々 R と一致し、W の入力1の行がその二操作と恒等から生成した行と一致すること（unify）。一般の W の全行の一致までは不要。openCriterion はこれを現行の Funded と接続し、周囲の需要 v を残している。[既存の openGap](../ResourceOrigin/CompositionBalance.lean) はその省略が不正な例。
3. **固定と選び直し**　現行の関数型を固定したときは n=1 または k=many（fixed）。TermOK で一回呼べるラムダについて、選び直せば許されるが固定した once では許されない必要十分条件は、n≠1 かつ全回数の捕捉予算を賄えること（gap）。型の構造判定の比較であり、物理的な複製の実装保証は含まない。idle は0回呼ぶことと出力0個の判定を分ける。
4. **収支**　開始残量 x から固定の Flow を任意有限回つなげる必要十分条件は need ≤ x かつ need ≤ give（Time.allCalls）。初期量が need で give ≤ need のときに限って比較するなら、自己合成で収支が変わらないことと同値（balanced）。1を受け取り2を返す場合は反復できても冪等ではない（productive）。呼び出しごとに収支や別名関係が変わるモデルには自動で拡張できない。

## 代入の構成と合成の限界

[Substitution.lean](Substitution.lean) の build は現行の Expr を、同時代入環境から式を返す関数へ構造的に翻訳する。変数は環境の射影、定数は入力を無視する関数。二つの子には同じ構文環境を渡し、結果に構成子を適用する（distribute）。束縛の下では under が新しい変数を固定して以前の環境の各像を弱化する。これを省くと自由変数が捕まる（capture）。

correct と instantiate は既存の run およびリスト代入との一致、beta は実際の一段簡約を示す。fusion と relational は代入を環境の変換と関係合成で表し、pull は観測の引き戻しへ移す。unique はこの環境変換を固定したときの一意性。構文環境を共有する対角写像は、実行時の線形資源の複製を許可しない。グラフの関係合成だけから変数・構成子・弱化を導く主張でもない。

[Laws.lean](Laws.lean) は二段階の計算を任意有限個並べたとき、資源を途中で融通すると初期必要量と最終返却量がともに min(不足合計, 余剰合計) だけ減ることを示す（gap、exactFrame）。conservativeGap では全量を返す借用でも差が生じる。allInputs は一変数ベクトル言語で、任意の引数の参照回数を代入前後で保つ必要十分条件が消去前と消去後ともに一回であることを示す。coarsest は現行の変換可能性を満たし、指定された観測を代入文脈で保つ最大の関係を与える。admittedCost は同じ型で受理され変換可能でも使用量が異なる例である。

## 弱化と環境拡張

[Substitution.lean](Substitution.lean) は式と式の列をたどる共通の walk / batch を一度定義する。環境は自然数から X への関数。変数の像を式にする read、新しい変数 z、以前の像を新しい文脈に送る w が入力になる。束縛の下では環境 s を pair z (w ∘ s) に変える。

| 用途 | X | read | z | w |
|---|---|---|---|---|
| 改名 | Nat | Expr.var | 0 | Nat.succ |
| 代入 | Expr | id | Expr.var 0 | rename Nat.succ |

まず改名を構成し、古い変数を一つずつずらす改名で弱化を得る。その弱化を使って同じ走査から代入を作る。構成の段階で既存の run・lift・up は呼ばない。walkRun 以降で既存の操作と照合する。二つ束縛する split の本体では under を二度使う。これは一つの再帰定義を共有するという意味であり、実行時間や走査回数の改善は主張しない。

[Extension.lean](Extension.lean) で新しい変数を忘れる射影を forget とする。build t s を t[s] と書く。

- **弱化の一意性**（uniqueWeak）　すべての x と s で u[pair x s] = t[s] が成り立つことと、u が t の弱化であることは同値。逆向きは新変数と forget を組み合わせた恒等環境だけで判定できる。
- **環境拡張の一意性**（extensionIff、uniqueExtension）　新変数を固定し、以前の各像を弱化するという二つの射影条件で拡張が決まる。後者はすべての項で弱化と代入が可換になる条件にも置き換えられる。
- **合成**（extendId、extendComp、pairComp）　拡張は恒等と合成を保つ。逆にこの二法則だけでは環境を変更しない操作も通る（identityFails）。先頭・末尾の条件を片方だけ残しても決まらない（missingHead、missingTail）。
- **依存型**（typedPair、typedRoute、typedExtension）　拡張文脈への代入は、元の環境と、その環境で型を置き換えた新しい項に分解できる。型付き合成と変数規則から束縛下への拡張を再構成する。型の移送には既存の [TypingSubstitution.lean](../../Yuta/Kernel/TypingSubstitution.lean) の substitution、Maps.comp、[ContextMap.lean](../../Yuta/Kernel/ContextMap.lean) の ContextMap.cons_iff、Ren.shift などを再利用する。型付き代入定理の独立な再証明ではない。

射影の選択には「先頭を新変数にし、残りを後続番号で列挙する」という文脈の構造が必要である。関係の逐次合成だけでこの構造まで決まるとは仮定しない。
