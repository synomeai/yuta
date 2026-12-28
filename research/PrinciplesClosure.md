# 型・資源・計算は一つの原理から出るか

75d43d72 の [yuta の規則と観測をどこまで削れるか](PrinciplesRules.md) に対する研究。**処理系、CLI、受理集合への変更はない。** C3j と Same の実用判定はこの束の対象外。

## 答え

三種類の判断を生み出す原理として、**局所規則による最小閉包**を採用できる。規則を一段だけ適用する作用を F とし、成立する事実を次のように定める。

    μF = ⋂ { P | F(P) ⊆ P }

計算・型・資源のいずれにも、これ以外の再帰的な成立条件を設けず、現在の関係をすべて復元した。さらに計算結果の組み立て、型変換、関数適用時の使用量の一部は、より単純な操作から導出できた。

ただし F に入れる局所的な選択は残る。たとえば同じ型の対の要素を、どの順番で本文に渡すか。どちらの順番でも置換と可換になり、型も使用量も同じで結果だけが異なる閉じた例がある。最小閉包を指定しても、接続順を指定しなければ yuta の意味は決まらない。

| 仮説 | 結果 | 根拠 |
|---|---|---|
| 一つの最小閉包で10種類の関係を同時に再構成できる | 成立 | exactAll、kernelStep、acceptance |
| 一見すると循環する規則群でも、成立する全事実に有限の導出がある | 今回の全規則で成立 | finiteExact、finiteClosed |
| 同じ規則の固定点ならどれでもよい | 反証 | twoModels、badTerm |
| 三つの根の計算は同じ同時置換で扱える | 接続先と引数順を与えれば成立 | armSplice、connectStep、natural |
| 型変換には共通簡約先を直接使う変換規則が必要 | 反証 | transport、convert |
| 引数への課金式は任意に決める必要がある | 線形性と境界条件の下で一意 | Cut.extension、Cut.forced、Cut.visible |
| 計算済みの項とその型から資源の使用量を取り戻せる | 反証 | Separation.noBill |
| 型・使用量と置換との可換性から対の接続順が決まる | 反証 | Order.legal、commutes、orderMatters |

## 1　何を入力し、何を導出したか

[PrinciplesClosurePrinciple.lean](PrinciplesClosurePrinciple.lean) は yuta を import しない。単調な F について最小閉包が固定点になり、帰納法が成り立つことを証明した。さらに、単調な規則群 G を追加しても結果が変わらない必要十分条件は G(μF) ⊆ μF である（redundant）。今後の補助規則の追加・削除をこの基準で検査できる。

[PrinciplesClosureLanguage.lean](PrinciplesClosureLanguage.lean) の Fact は問い合わせの型を十通りに区別する。一段、到達、合流可能性、型判断、引数列、型側の枝、使用量、引数列の使用量、枝の使用量、最終的な項の判断である。[PrinciplesClosureLayer.lean](PrinciplesClosureLayer.lean) の各規則は、仮の事実集合 P に問い合わせて一段分の結果を作る。Layer 自身を再帰呼び出ししない。

[generate.py](scripts/principles-closure/generate.py) は UK-H66 の Schema.lean の形成規則を読み、局所的な節へ移す。全40節。型判断と使用判断の前提を P に向ける。コピー可否では、型や到達先を P に問い合わせ、複製印・構文の検査を別途行う。使用上限、捕捉制約、宣言参照、束縛構造、分岐と再帰引数の規約は与えている。したがって40節のすべてが最小だという主張はしない。

[PrinciplesClosureAgreement.lean](PrinciplesClosureAgreement.lean) は両方向を別々に示す。既存の判断を集めた集合が閉じるため、最小閉包は余分な判断を含まない。逆向きは既存の有限導出に関する帰納法で、各事実が最小閉包に入ることを示す。補助判断も含み、特定のテスト項への限定はない。一段の参照先は UK-H66 の Step で、kernelStep は現行 Red まで同値をつなぐ。

[PrinciplesClosureBoundary.lean](PrinciplesClosureBoundary.lean) は Holds の定義から依存する定数をたどる。帰納型の構成子もたどり、旧来の Red、Star、Join、Types、Admit、TermOK 等、Surface と M1 の参照を拒否する。禁止対象を実際に検出できることも負の対照で確認する。既存仕様のデータ型や局所条件は利用する。比較用の証明だけは検証対象となる既存の判断を参照する。

## 2　なぜ最小である必要があるか

[PrinciplesClosureStages.lean](PrinciplesClosureStages.lean) と [PrinciplesClosureFinite.lean](PrinciplesClosureFinite.lean) で空集合から始める数学的な近似列を定義した。

    P₀ = ∅
    Pₙ₊₁ = F(Pₙ)
    Holds(f) ↔ ∃n, f ∈ Pₙ

単調性だけでは最後の等式は保証されない。各節について前提の証拠が有限段に集まることを証明した。特に Fill には全称量化があるが、検査する添字のリストは有限で、各添字の参照先は高々一つ。各証拠の段数の最大を取れる。段数は導出の高さを測る補題にのみ現れる。計算燃料、探索の再試行、受理時に要求する証明書の欄は導入しない。

[PrinciplesClosureCycles.lean](PrinciplesClosureCycles.lean) は同じ F の最大固定点も構成する。任意の型候補 A を恒等関数で包めば A に一段で戻る。包んだ型の判断を次の仮定として際限なく先送りできるため、最大固定点は任意の型判断を許してしまう。空の環境で U₀ : U₀ が型判断だけでなく、使用量ゼロ・予算を含む最終判断としても入る。最小固定点ではこの事実に到達する有限段は存在しない。ここで示したのは別の固定点を採用した場合の反例で、現行処理系の誤受理ではない。

## 3　規則の中身まで統合できた部分

### 計算

[PrinciplesClosurePorts.lean](PrinciplesClosurePorts.lean) で導入形と除去形が出会ったときの本文と引数列だけを宣言する。これらに対して値を作る規則は一つである。

    Connect(t, body, xs)
    ────────────────────────────────────
    t → subst(reverse(xs), body)

| 接続 | 本文 | 引数列 |
|---|---|---|
| 関数 | λ の本文 | 引数一つ |
| 対 | 分解の本文 | 左、右の順 |
| 構築子 | 選んだ枝を n 個の新しい変数へ適用した開いた式 | 各フィールドと、指定された再帰結果 |

[PrinciplesClosureSplice.lean](PrinciplesClosureSplice.lean) では枝の自由変数を n だけ持ち上げてから新しい変数へ適用する。そこへ引数列を同時置換すると現行の枝適用と一致する。また外側からの置換の前後で同じ結果になる。枝番号、再帰経路、引数順までこの等式が選ぶわけではない。

### 型

一般の変換規則 Ty.conv を一段の前向き・後ろ向きの二つの移送に置き換えた。共通の簡約先まで双方の型を移すと、元の変換規則が定理になる。関数や対の型を照合する際には、到達関係から導いた共通簡約先を引き続き使う。変換の反射性だけで同じ前提を再要求する節は不要になった。

### 資源

[PrinciplesClosureCut.lean](PrinciplesClosureCut.lean) で引数の使用量ベクトルを v、束縛位置への要求を a、外側の使用量を u とする。局所一回は v、外側はそのまま、和とスカラー倍を保存するという条件から、引数の利用を外側に移す演算は一意になる。

    F(a,u) = a · v + u

理由は (a,u) = a · (1,0) + (0,u)。既存の使用量代数で存在と一意性を証明した。visible は実際に見える λ 適用について、型・利用判断・予算の全部を含む必要十分条件でこの式を使えることを示す。どのモードの重みを係数 a に使うか、Fits が何を許すかは引き続き仕様の入力である。全構成子の資源規則を線形性だけから復元したわけではない。

## 4　これ以上、何が消せないか

[PrinciplesClosureSeparation.lean](PrinciplesClosureSeparation.lean) で、再利用可能な変数 y を一つ置き、引数を使わず U₀ を返す関数に y を渡す。引数のモードだけを替える。三例とも同じ U₀ へ一段簡約する。

| モード | 最終判断 | y への課金 |
|---|---|---|
| index | 成立 | ゼロ |
| reuse | 成立 | 多数回の重み |
| linear | 不成立 | 関数の本文が引数を使わないため |

前二例について導ける使用量がそれぞれ一意で違うことを示した。定義を展開した後の項とその型だけから、正しい使用量をすべて復元する関数は存在しない。これは元の式とモードを持つ計算を否定しない。

[PrinciplesClosureOrder.lean](PrinciplesClosureOrder.lean) では U₀ と Π (_ : U₀), U₀ を対にして分解する。両方とも U₁ 型で閉じており、使用量はゼロ。引数を入れ替える配線と元の配線は共に外側からの置換と可換で、どちらの出力も同じ型・予算で受理されるが、二つの出力に共通簡約先はない。現行 yuta の配線で得られる一歩も証明した。逆配線が依存対一般で型保存するという主張ではない。

ここから分かるのは、採用した原理と観測だけでは局所規則の選択が一意にならないということ。より強い普遍性条件が存在しないことまでは示していない。

## 5　再現と移植

```sh
python3 research/scripts/principles-closure/generate.py
git diff --exit-code -- research
lake build research.PrinciplesClosureTests Tests.SpecBoundary
for f in research/PrinciplesClosure*.lean; do
  lake env lean -DwarningAsError=true "$f" || exit 1
done
python3 Tests/layers.py
```

追加した14個の Lean ファイルは警告をエラーにして検査した。PrinciplesClosureTests.lean の主要26件の公理出力は propext、Classical.choice、Quot.sound の範囲だった。

核の変更時は、先に UK-H66 の構文・規則の生成物を更新してから、この生成器を実行する。PrinciplesClosurePrinciple.lean の最小閉包・帰納法・補助規則の保守性は構文に依存しない。生成器は UK-H66 のスキーマの記法に依存する。除去規則の変更時は Ports と Splice の接続、Fact の引数、生成器の比較証明、Boundary の検査対象を再確認する。節の数や名称が変わる場合は再生成時の検査も見直す。別ブランチの同時除去や名前変更にはまだ移植していない。
