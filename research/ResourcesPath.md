# 資源は何から出るか

**処理系・CLI・受理集合の変更なし。** 基準は 75d43d72 の核と UK-H69 の記録 eac4d646。実験は archive/UK-H70。先行研究を再実行できるよう、実験タグには UK-H69 が使った Closure、PublicSame、ContextExchange をそのまま含めた。

## 結論

**資源量を既知の数として与える必要はない。** 変数への経路が消去後も残るかを区別し、局所的にどの配線を許すかを指定すると、許可を保つ最も粗い同値関係から加算・乗算と使用判断を構成できる。現行の核の項と宣言列で、これが元の判断の成立をちょうど保存することを証明した。

**どの配線を許すかは置換の法則から一意には決まらない。** 破棄・複製・消去・コピー可能性に関する方針を全て消せるという強い仮説は反証された。何を観測したいかにより必要な区別も変わる。

| 問い | 結果 | 主な証拠 |
|---|---|---|
| 展開済みの式と型から受理を復元できるか | 同じ環境でも不可 | [ResourcesPathWitness.lean](ResourcesPathWitness.lean) の noDecision |
| 恒等と置換の閉性から once が決まるか | 破棄と複製の許否に四通りの組合せ | [ResourcesPathChoices.lean](ResourcesPathChoices.lean) の closed, independent, omitted |
| 合流・置換を繰り返した後も全ポートの許可を答えられる最小の商 | 五類 | [ResourcesPathRoutes.lean](ResourcesPathRoutes.lean) の minimal、[ResourcesPathStructural.lean](ResourcesPathStructural.lean) の contextual |
| 実行側に一経路だけ残るかも答える場合 | 六類。現行 D と対応 | [ResourcesPathSix.lean](ResourcesPathSix.lean) の refined, ontoD |
| 実際の項の使用判断・宣言列に五類で足りるか | 使用量の存在と許可には足りる | [ResourcesPathEquivalence.lean](ResourcesPathEquivalence.lean) の usage, term, entry, moduleOK |
| 五類から元の六需要を常に読み戻せるか | 不可。同じ合法な環境に全六需要の例がある | Real.allSix、[ResourcesPathTests.lean](ResourcesPathTests.lean) の kernelGap |
| 使用許可からコピー印を復元できるか | index と copied が同じ許可、異なる印 | mark |
| 再帰のある分岐で使う量を局所条件から決められるか | その条件を保存する最小の分類 | [ResourcesPathBalance.lean](ResourcesPathBalance.lean) の leastBalance、[ResourcesPathArms.lean](ResourcesPathArms.lean) の branch |

## 1　反例から残した情報

旧 UK-H67 の Separation では、引数を使わない関数に同じ変数を渡し、引数モードだけを変える。置いた後の式と型が一致する。index なら成立し、once なら不成立。noDecision はこの差から、その式と型だけを見る判定が存在しないことを示す。

さらに、消去のない一変数の置換で使用経路が n 本と m 本なら、合成は n×m 本。恒等は 1 本。0 本を許すかと 2 本以上を許すかを独立に変えても、全四通りで恒等と合成の閉性が成立する。両方を禁じると正確に 1 本になる。片方だけを禁じる二方針も数学的には可能だが、現行の引数モードには該当しない。これは全ての構文規則を変更しても健全という主張ではない。

先行する [yuta の研究成果と数学的前提の棚卸し](PrinciplesPremises.md) に、許可だけなら五類、実行側の違いも保存すれば六類という観察がある。今回追加したのは、経路からの構成、再帰分岐と捕捉を含む現行の宣言的判断全体との双方向の証明、定義の依存検査である。

## 2　何を原始的に置いたか

1. 同じ変数に達する経路を有限列に集める。各経路には消去後に残るかを表す一ビットを付ける。型の添字だけは経路を作らない。消去される値に使うときは消える経路を作る。
2. 並べるときは列を連結する。穴を埋めるときは各経路に引数の経路をつなぎ、両方が残る場合だけ新しい経路が残る。Tree の構文的な置換とこの演算の一致が substitution。
3. 許可は UK-H67 の Least で局所規則 Rule を閉じたもの。未使用専用、一回専用、破棄と複製を許す場合を区別する。一回専用と自由な場合には、消去の可否も指定する。自由な実行用ポートは消去される経路も許す。ここに言語固有の方針が入る。
4. この許可を将来の連結・置換の下で区別できない経路列をまとめる。初めに数や需要の型を仮定していない。Paths.lean は yuta を import せず、Structural.lean が使う先行結果は抽象的な最小閉包のみ。

| 変数への経路 | 分類 | 許可するポートの表記 |
|---|---|---|
| なし | empty | index, copied, ghost, reuse |
| 消える一本だけ | hidden | erase, ghost, reuse |
| 残る一本だけ | visible | once, reuse |
| 複数、全て消える | hiddenMany | ghost, reuse |
| 複数、一本以上残る | other | reuse |

全ての行で答えが異なるため五類をさらに潰せない。逆に append と subst はこの五類で閉じるので、表の全ての答えが一致する二つをこの文脈で区別することはできない。minimal の下界は、符号だけから全ポートに正答する方式に対するもの。任意の検査器のメモリ下界ではない。

[ResourcesPathObservation.lean](ResourcesPathObservation.lean) では UK-H66 の Same に経路の観測を入れ、同じ五類になることを証明した。UK-H69 の二引数クライアントについても、生の経路列と五類の間の双方向の交換を構成した。代表元への復元が保存するのは許可で、元の列の順序や長さは戻らない。

[ResourcesPathSimultaneous.lean](ResourcesPathSimultaneous.lean) は多変数の小さな構文で同時置換を扱う。置換先の変数を一つ決め、各引数からそこへ達する経路の分類を先に計算できる。x と y が個別に一回でも、同じ z へ写すと二回になる。全 yuta 構文について無条件の置換を認めたわけではない。

## 3　なぜ五と六の両方が現れるか

[ResourcesPathSix.lean](ResourcesPathSix.lean) の measure は残る辺に (1,1)、消える辺に (1,0) を対応させ、論理・実行それぞれで 0、1、複数に飽和させる。連結と穴埋めを現行の加算・乗算へ写す。六つの値は全て経路列で実現する。

残る一本と消える一本を合わせた場合は (複数,1)、残る二本は (複数,複数)。どちらも other であり、どの通常の許可テストも区別しない。「残る経路が正確に一本か」を足すと、この二つも区別できる。これは経路列の観測である。静的課金は契約上の見積もりや枝の不一致も含み、実行時のメモリ読取り回数には一般に一致しない。

**需要とモードは別の集合である。** 六モードには同一の使用許可を持つ index と copied がある。コピー印は保持する。once の制約は、実行用経路を一本だけ認める局所規則として残る。五分類への射影でこの制約は弱まらない。

## 4　課金と再帰分岐

分類 s に別の経路を足して t になるとき s ≤ t とする。ポート自身が許し、許す全ての使用をこの順序で覆う上限は一意である。maximum、[ResourcesPathCut.lean](ResourcesPathCut.lean) の forcedCut により、UK-H67 の線形性・境界条件を課したときの引数課金 a・v + u を五類の範囲で導いた。線形性だけでは a は決まらず、五類では元の六需要の上限も一意には復元できない。

枝では各候補が主張するゼロまたは一回という条件が、各枝を一段展開しても保たれるかを調べる。ゼロなら再帰先への寄与はゼロ。一回なら枝自身と再帰ポートの寄与を合わせて一回であることが必要。leastBalance は全枝に対して条件が保たれる最小の分類が spend だと示す。branch は任意の枝列・任意の変数で現行 spent の射影と一致することを示す。枝ごとの単純な最大値は未使用の枝を見落とし、単純加算は排他的な二つの一回使用を重複とみなす。

## 5　核への接続と循環の検査

[ResourcesPathJudgment.lean](ResourcesPathJudgment.lean) は構文、スコープ、型、コピー可能性、再帰先の指定を保持し、項・引数列・枝列の使用判断を五分類で定義する。[ResourcesPathProjection.lean](ResourcesPathProjection.lean) の比較定理と相互帰納法で次を証明した。

- Route の各導出に元の Admit の導出が存在し、その使用量を射影すると元の分類に一致する。逆も成立する。
- Valid は、ある使用量で TermOK が成立すること、また UK-H67 の最小閉包で最終判断が成立することと同値。
- Entry は ItemOK と同値。宣言列全体で Module は Built と同値。捕捉と再利用の条件も対象に含む。

[ResourcesPathBoundary.lean](ResourcesPathBoundary.lean) は Valid と Module の定義・型・帰納型の構成子を依存先までたどる。現行の Q、Grade、D、Fits、weight、使用量演算、予算、Admit、TermOK、Built、Surface と M1 などが混入すると失敗する。比較証明は当然ながら両側を参照する。対照として既存の演算や判断を渡したときに検出する試験もある。

ここでの一致は宣言的な成立に関するもの。現行の探索順、上限、診断、実行機械、全リンクでの交換、抽出されたコードの等価性は対象外。五分類だけで元の使用量を返す API を一律に置き換える根拠にはならない。

## 6　再現

archive/UK-H70 のルートで実行する。

```sh
lake build yuta Tests.SpecBoundary research.ResourcesPathTests
for f in research/ResourcesPath*.lean; do lake env lean -DwarningAsError=true "$f" || exit 1; done
python3 research/scripts/resources-path/search.py
python3 research/scripts/resources-path/cli.py
python3 research/scripts/exchange-context/cli.py
python3 Tests/layers.py
```

[search.py](scripts/resources-path/search.py) は長さ 0〜6 の経路列の全 16,129 組で連結と置換をテストし、枝の使用・再帰寄与を各六通りとして長さ 0〜3 の 47,989 列を調べる。[cli.py](scripts/resources-path/cli.py) は五種の引数指定と六種の欄配置の直積 30 件を現行 CLI で照合する。有限範囲を超える部分は Lean 定理で扱った。テスト対象の 38 定理に sorryAx はない。
