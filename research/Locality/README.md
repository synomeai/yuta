# 境界を通した局所性

出発点は [CompositionOrigin の成立関係](../CompositionOrigin/Incidence.lean) の
`le R x y := ∀ c, R x c → R y c`。境界は「誰が何を試せるか」を表す。
状態更新では x と y が前後の状態、実装交換では旧実装と新実装になる。
この順序だけでは境界の選択には答えられない。そこで具体的なテストを先に固定し、
その順序を別の操作的条件で必要十分に特徴付けた。

## どんな仮定を使ったか

- [Core](Core.lean) の `interpolate`。A を満たす供給者の全ての許容交換が B を満たすことと、
  A から証明でき B を保証する交換に安定な中間仕様 I が存在することは同値。
  I は A の上方閉包で取れる。論理式として有限に書ける保証はない。
  `link` は利用側の単調性があれば供給側と利用側を独立に更新できることを示す。
  `oneWay` では常に通るテストに加え、新しい境界だけが Bool を区別できる。
  個々の成功を前向きに送れても、元の同値な二実装を区別し得る。
- [Heap](Heap.lean) の `characterize`。全ての有効な外部権利と、それが指す各セルの世代・値を
  テストすると、順序は外部の有効性とセルの完全保存に一致する。
  `steps` は既存の [逐次ヒープ](../../Yuta/Ownership/Ownership.lean) でこれを検証する。
  `mustOwn` は任意の許容更新について、更新前に生きていて前後で違うセルの権利が
  更新前に局所側にあることを示す。途中で書いて元に戻す操作は前後比較では見えない。
- [Read](Read.lean) の `readIff`、`duality` と `writeIff`。有効な分割と生きたセルを固定する。
  局所側の全セルが同じ任意の二ヒープでそのセルの値が一致すること、対応する権利を持つこと、
  任意の値への書き込みが全外部テストを保存することは同値。
  必要性には外部セルの値だけを変えた別の有効なヒープを構成した。十分性には store が存在する。
  排他性と全域分割は Join の仮定。共有読取、借用、並行干渉をここから推論しない。
- [Core](Core.lean) の `exactFrame` と `frameRule`。決定的な部分実行で、
  小さい状態の成功結果に外部を足したものが大きい状態での結果に置換可能であること、
  同じ値と正確な残量を返すこと、任意の事後条件を外部付きに持ち上げられることは同値。
  加算の結合律や可換律は不要。小さい状態での失敗については制約しない。
- [Substitution](Substitution.lean) の `back`。共有付き代入の後のテスト (環境 d, 予算 k, 事後条件 Q)
  を、元の本体のテスト (f d, k から前置要求を引いた残量, 前置要求が払えること ∧ Q) に引き戻せる。
  自然数の切り捨て減算では支払条件が不可欠。本体は型なしでもよい。
  `reuse` は型付き旧本体の予算証明から、交換後の本体を代入した実行が任意の追加予算を
  そのまま返し、依存型に対応する値と正確な残量を返すことを導く。
  [Link の構文、型付き代入と評価](../CoGeneration/Shared.lean) を使用する。
  新本体の構文的な型付けや、束縛の生成規則自体の復元は主張しない。
- [Resolution](Resolution.lean) の `resolution`。成功した全入力で値とポート別消費量が一致することが
  予算テストでの置換の必要十分条件。旧実装の消費量ちょうどを与え残量ゼロを要求すると必要性が出る。
  `producer` は同じ環境写像の二つの Link に対し、全本体で交換可能な条件を前置消費量の一致に縮約する。
  必要性の判定には定数 0 を返す本体だけで足りる。`both` は本体と供給側の同時交換。
- [Modules](Modules.lean) は既存の [検査器](../ProjectInterface.lean) と
  [生成物の証明](../InterfaceReuse.lean) への適用。新環境の監査成功と SameInterface があれば
  検査成功が保存される。生成物まで選択して残す項には追加で展開結果の一致を仮定する。
  既存の currentSound からもこの十分条件が出る。任意の ABI や未知の相互再帰モジュールの検証は対象外。

## 反例から見た境界の選び方

| 観測するもの | ここを見落とす | Lean |
| --- | --- | --- |
| 権利の有効性 | 外部の値だけを書き換える | silentCorruption |
| 外部のセル全体 | 全て私有のヒープで世代を 1 から 0 に戻す。実際の Trace では到達不能 | rollback |
| 実行前後のヒープ | 状態を変えず外部の値を返す | leak |
| 値と全予算に対する残量 | 要求列 [0,1] と [1,0] は同じ消費量 | orderInvisible |

したがって Kernel6 で観測を一種類に固定すると、履歴や順序を後から復元できない。
状態更新の保存と、二入力を比較する情報流の条件を別々に検証し、世代の単調性や
要求列が必要な利用者には対応するテストを公開するのが妥当。

## 先行研究との対応

- [Calcagno, O’Hearn, Yang](https://lsv.ens-paris-saclay.fr/~demri/Calcagnoetal07.pdf)
  の安全性の単調性とフレーム性が出発点。ここでは Option の成功に限定し、単点事後条件で逆向きも示した。
  [Raza, Gardner](https://lmcs.episciences.org/1118) は footprint と最小安全状態が一致する条件を分析する。
  今回の最小予算の議論が依存するのは、要求列が予算と独立に決まり消費が加法的であること。
- [Iris](https://iris-project.org/pdfs/2017-esop-iris3-final.pdf) の frame-preserving update は
  任意の両立する外部を量化する。今回の Valid が記録するのは権利と有効世代までなので、
  値の保存には対応する観測を加えた。[RustBelt](https://iris-project.org/pdfs/2021-rustbelt-cacm-final.pdf)
  のようなライブラリの安全性には型の意味と抽象化境界ごとの検証責務も必要になる。
- [Relational Parametricity and Separation Logic](https://arxiv.org/abs/0805.0783) と
  [A Relational Program Logic with Data Abstraction and Dynamic Framing](https://arxiv.org/abs/1910.14560)
  は表現を隠した交換を関係で扱う。ここでは同じ権利配分の二入力を比較した。
  [Abstract Effects and Proof-Relevant Logical Relations](https://arxiv.org/abs/1212.5692)
  が扱う将来世界への拡張の証拠は、今回の固定分割の readIff の範囲を超える。
- [Allais ほか](https://arxiv.org/abs/2001.11001) の束縛構文と意味論、
  [Wood, Atkey](https://arxiv.org/abs/2005.02247) の資源付き代入、
  [Relative induction principles](https://arxiv.org/abs/2102.11649) の gluing は、
  束縛下での解釈とその保存証明を組み立てる手段。今回は具体的な Link に対し予算付き実験を引き戻した。
- [Structured versus Decorated Cospans](https://arxiv.org/abs/2101.09363) は開いた系の接合を記述する。
  接合の存在と観測の保存は区別した。[開いたモジュールの検証付きコンパイル](https://arxiv.org/abs/2302.12990)
  では外部との相互作用を含む精緻化を扱う。Modules の結論は選択した検査と生成ブロックの再利用まで。

## 検証

`lake build research.Locality.Audit` で全ファイルをビルドし、
[Audit](Audit.lean) で主要定理の公理依存を表示する。
