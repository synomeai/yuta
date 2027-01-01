# 生成規則と成立・観測

[Family](Family.lean) の木を [Incidence](../CompositionOrigin/Incidence.lean) の対象、局所的な注釈の検査を成立関係として読む。現行の Yuta.Kernel を使わず、[Kernel](Kernel.lean) のベクトル言語で検証した。以下のコマンドはリポジトリ直下から実行する。

```sh
lake build research.CoGeneration.Audit research.CoGeneration.Boundary
for m in Observation Replace Boundary; do
  lake env lean -DwarningAsError=true research/CoGeneration/$m.lean || exit 1
done
python3 Tests/layers.py
```

## 任意の生成規則

[Observation](Observation.lean) の inductionOf は述語を満たす木の部分代数への写像を作り、それを元の木へ射影する。始性からこの射影の合成は恒等写像になる。これは Prop 値の構造帰納。基礎となる Tree と initial の構成には Lean の帰納型を使う。

- fixed と least により、木の存在する添字は「規則を一つ選び、各位置の要求が成立する」という述語変換の最小不動点になる。multiplicity では一つの位置と二つの位置が同じ添字を要求する。真偽は一致するが、位置ごとに異なるトークンを割り当てると必要数が異なる。
- 局所則 L は親の注釈と各位置の注釈の関係を指定する。holds L t r は木 t に対する Check の証拠が予算等の注釈 r で存在すること。possible はこの関係の存在量化を total L の生成可能性と同定する。親は子の内部を直接検査できない。
- complete は同じ添字の木を置き換える。単独での成功の包含と、穴を複数回含み得る全構成子文脈での成功の包含は同値。添字に式も含む Kernel.S では、これは同じ式の導出同士の比較に限られる。異なる式については下記の passes を使う。
- fixed と localIff では任意個の存在証明をまとめる際に Classical.choice を使う。各穴で Check の証拠を変換する関数があれば transport は外側の分配をそのまま再利用し、witnessed は公理に依存しない。

## 同一のベクトル規則での代入と実行

[Replace](Replace.lean) で generated は、受理した式に対する walk が Kernel.S の始代数からの解釈と一致することを示す。変数の読み方、新変数、従来の像の持ち上げは入力。まず改名で弱化を作り、それを同じ走査に渡して同時代入を得る。identity と fusion は未受理の式にも成り立つ。

Typed g d s は g の各変数を、d で同じ長さを持つ式に写す。eval は自由変数ごとに値と一出現あたりの費用を受け取り、bind の本体には評価済みの値を費用ゼロで渡す。evalSub で開いたまま代入を合成する。agrees で生成木の値・課金と照合し、fundamental で次の三点を同時に得る。

1. 代入後の式には同じ長さ添字と計算した費用で導出があり、出力長も一致する。
2. 局所的な予算配分を持つ木が存在することと、必要量が初期予算以下であることが同値。
3. [Execution](Execution.lean) の run が予測した値を返し、残量に任意の事後条件が成立し、追加予算も残すことは、予算が足りて予測した値と残量が事後条件を満たすことと同値。

ok は任意の値・費用表を許す。passes は型付き代入、型付きストア、予算、期待する値と残量で run を検査する。operational と soundObs が両者を結ぶ。clientPulls は検査を型付き代入の合成で引き戻す。contract は検査の任意の共通部分で表された契約の逆像も閉じていることを示す。

## 限界と反例

[Boundary](Boundary.lean) で次の違いを検証した。

| 定理 | 区別 |
|---|---|
| capture | 旧変数の弱化を省くと、同じ長さと課金でも返すビットが変わる |
| price、inlineIff | bind は一度だけ課金。展開は出現数倍。全ての抽象入力で値と残量が一致する条件は使用が一回か、左辺が常に無償 |
| shareGap、openGap | 一回の評価と二回の評価は予算1で異なる。自由変数を無償とすると見えない需要もある |
| lengthGap | 長さ0の変数と、それを一度評価して空を返す式は全型付き検査で一致する。抽象入力は長さ1を渡せるため区別する |
| budgetOrder、budgetClosure | 単調な自然数課金と上限検査では置換順序は費用の逆順。空でない集合の双直交閉包はその上方閉包 |
| Fork.gap | 葉が三色の一つだけに反応し、親が二色のどちらかを選べると、各点の置換を保っても閉契約の逆像は閉じない |

長さは自然数の添字で、項に依存する任意の型族や宇宙は実装していない。資源は push の加算費用。ヒープの別名や所有権移転、再帰による発散、任意の実行機の完全抽象性は結論に含まない。

## 依存型・資源・共有の同時生成

```sh
lake build research.CoGeneration.JointAudit
for m in Simultaneous Decode Shared Usage Examples JointAudit; do
  lake env lean -DwarningAsError=true research/CoGeneration/$m.lean || exit 1
done
```

[JointAudit](JointAudit.lean) は以下の断片をまとめてビルドし、公理依存を表示する。型付き導出を与えずに実行する8件の検査も含む。

### 何を入力したか

[Simultaneous](Simultaneous.lean) は帰納帰納・帰納再帰の小さな例を、意味を添字に持つ相互帰納族で表現する。あらかじめ World（環境の型と生ストアへの読み出し）、Code（自然数と長さ付きビット列）、El、Raw、要求を記録するリストを与える。文脈の拡張には依存和を用いる。これらに対して次の四つの**導出**を同時に生成する。

| 判断 | 添字と役割 |
|---|---|
| Con g | 生成できる環境と読み出し |
| Ty g a | その環境で生成できる型族。数を生成する項からベクトル型を形成できる |
| Tm g x a v r | 生の式 x、結果型族 a、その節 v、実行時要求列 r を結ぶ |
| Plan g x r | 自然数項の値を要求回数とし、要求を連結できる。spend で項の生成に戻る |

型の添字として項を参照するだけではその項を実行しない。bind は左辺を一度評価して右辺に渡す。これは選択した評価規約。Ty.wk と Ty.inst は型形成規則に含めず、項の弱化と bind から構成した。Tm.typeOf は全項に対して型形成の証拠を回収する。Ty.inst は新しい型族を構成し、任意の生の型式を書き換える関数は仮定しない。

Tm.sound と Plan.sound は独立に書いた run と一致する。unique は同じ World と式で観測される型コード・結果・要求列の一意性。導出自体の一意性を意味しない。sameDemands は項と計画が実現する要求列の範囲が等しいことを示す。ゼロ回要求でも回数を計算する項は評価することが鍵。rawGap では実行できても形成不能な式を示す。

execute は run が記録した要求を資源番号ごとに数え、最後に一括判定する。fundamental は値と型コード、残量に対する任意の事後条件、追加予算の保存を結ぶ。消費専用であり、実行途中の回収・失敗のタイミングや実ヒープへの対応は扱わない。

### 宇宙の小モデル

[Decode](Decode.lean) は Describes X の導出と意味 X を組にして U を作る。依存和・依存関数は最初のコードを解釈して得た型の各要素で、次のコードを選べる。sigmaBeta、piBeta は定義的な計算則、uniqueElim はこれらを含む五つの方程式を満たす依存消去の一意性。eliminate は Lean の再帰原理による証明用の noncomputable 定義。describe と closedType は生成された文脈と項の意味をこの宇宙へ移す。U は Type 1 にあり Type を返す。対象言語の Code に Π や自己解釈する宇宙を追加したわけではない。一般の帰納帰納・帰納再帰スキーマの構成や無矛盾性も主張しない。

### 共有付き接続と使用量

[Shared](Shared.lean) の Link はスコープのある let と環境の射影からなる非循環の接続。family、subst、plan は型・項・要求の変換。compose の証拠は合成した接続の生構文が入れ子の接続と一致することを保証する。associativity は plug の結果の等式。pull は結果と要求列の検査を引き戻し、contracts は閉契約の保存、paid は予算分配の必要十分条件を示す。任意の循環グラフや一般の捕獲回避インライン展開は含まない。

[Usage](Usage.lean) はリスト連結と各出現への挿入を原始操作とする。単一資源について長さで観測すると、両操作に対応する演算は自然数の加算・乗算に一意に決まる。出現の有無だけなら論理和・論理積になる。複数資源では全予算による同値は並べ替えと一致し、全ての加法的な単価による検査でも同じ同値になる。noScalar は二つの独立な資源の置換順序を自然数の大小だけで反映できないことを示す。自然数への符号化そのものを否定するものではない。

[Examples](Examples.lean) の環境は n : Nat, xs : Vec n。生成元は資源0を一単位使って長さを渡し、後続が資源1を n 単位使って Vec n を返す。exactRun は全 n、全入力ベクトル、全予算で成立。dag は次にこのベクトルの長さを二度読んでも要求が増えないことを示す。different は生成元の再評価、noConstant は入力非依存の予算条件、typeGap は型からの課金復元、erasedIndex は型と実行での参照の差を検証する。
