import Yuta.Ownership_ResourceOrigin_UniversalConservation
import Yuta.Kernel_CoGeneration_Usage
import Yuta.Kernel_StructuralOrigin_Arity
import Yuta.Kernel_CompositionOrigin_FutureGrants
import Yuta.Kernel_CompositionOrigin_Joint
import Yuta.Ownership_Copyable_GrantBasis
import Yuta.Kernel_AliasIndependence
import Yuta.Ownership_ResourceOrigin_FrameObservation
import Yuta.Ownership_ResourceOrigin_HistoryAlgebra
import Yuta.Ownership_AuthorityCore
import Yuta.Ownership_AutoRegion_StaticRelease
import Yuta.Ownership_AutoRegion_CertifiedMinimum
import Yuta.Ownership_Memory_Acceptance

/-!
# 数学的基盤の索引　使用量・使用権・所有権とメモリ安全性

**メモリ安全性の判定（§14）。** 入口が `d.accepts` に通り、全宣言に本体があれば
（`Whole`）、`Surface.Kernel.memory` が実行器の所有権の遷移と最大セル数を保証する。
参照用に生成されたどのプログラムもスタック機械の `Fault` に至らない
（`Surface.Kernel.referenceMemory`）。証明の要点は、初期状態で `Sound` が成り立ち、
一歩進んでも残りのステップ数について保たれ、失敗状態では成り立たないこと。

**使用量と使用権の導出。**「この使い方を、この契約のもとで賄えるか」という
一つの問いを両側から読む。

* 使用量（`D`）を調べるなら、§2 の出現、§3 の観測、§5 の `usage` の順に進む。
* 使用権（`Grant`）を調べるなら、§4 の基本契約、§5 の `rights`、§6 の `decode` を辿る。
* 検査器の `Fits`、`Budget`、引数の使用量計算との対応は §7 にある。
* 名前を一度使っても、その値を返すと呼び出し側がまだ読める。何を保護するために
  別名や所有権を追うのかは §8–10、解放の必要十分条件は §11 にある。
* 必要な権利を使用量からどこまで決められるかは §12、静的な解放計画は §13。
* 検査を通ったプログラムで何が保証されるかは §14 の `Yuta.Memory.safe` から読める。

各節で何を仮定するかを明記した。異なるモデルを比較する箇所では、対応を示す
定理を併記する。節の順序は一つの証明の依存順ではない。
各 `#check` の名前から定義に移動できる。型の一覧は `lake env lean Yuta/Foundations.lean`。
-/

/-! ## 1. 状態をいつ「資源の量」で表せるか

空間的に状態を合わせる関係と、基本遷移を与える。合成に対して加法的で、
遷移で変わらない全ての量が何を区別できるかを `complete` が特徴付ける。
保存量が一致しても、片方からもう片方へ遷移できるとは限らない（`loss`）。
-/
#check Yuta.UniversalConservation.System
#check Yuta.UniversalConservation.Law
#check Yuta.UniversalConservation.universalProperty
#check Yuta.UniversalConservation.complete
#check Yuta.UniversalConservation.loss

/-! ここで追加の仮定を置く。空から一種類の単位の追加で全状態を生成でき、
追加は単射で空を作らない。このとき個数が一意に決まり、個数の和から合成も一意に決まる。
収支 `Flow` は最初に必要な量と最後に返す量を記録する。逐次実行と並列の分配を分ける。 -/
#check Yuta.ResourceAlgebra.Tokens
#check Yuta.ResourceAlgebra.Tokens.coordinate
#check Yuta.ResourceAlgebra.Tokens.join_unique
#check Yuta.ResourceAlgebra.Tokens.Rules.joined
#check Yuta.ResourceBalance.Flow
#check Yuta.ResourceAlgebra.readExchange
#check Yuta.ResourceAlgebra.timeFlow
#check Yuta.ResourceAlgebra.spaceFlow

/-! ## 2. 使用を足し、代入で掛けるのはなぜか

出現の列を連結する。一つ一つの出現を別の列で置き換える。この二操作を
長さで観測するなら演算は加算・乗算に一意に決まる。有無だけなら論理和・論理積で足りる。
複数資源の全予算で合否が同じことは、出現列が並べ替えで一致することと同値。
-/
#check CoGeneration.Usage.forced
#check CoGeneration.Usage.coarse
#check CoGeneration.Usage.budgets
#check CoGeneration.Usage.matrix

/-! 一方、どの回数を許すかは別の問い。恒等と一か所への代入で閉じるという
条件だけでは「ちょうど一回」には決まらない。例えば「高々一回」も閉じる。 -/
#check Yuta.Arity.Closed
#check Yuta.Arity.classify
#check Yuta.Arity.criterion

/-! ## 3. いつ六種類の使用量が必要になるか

需要を足したり自然数倍したりする利用者が、予算に収まるかを試す。
試せる予算が有界なときに限り、全ての答えを有限の情報で保存できる。
消去前と実行時を別々に試し、上限をともに 1 とすると、各回数は 0、1、2 以上に分かれる。
実行時の回数は消去前を超えないので、残る組は (0,0)、(1,0)、(1,1)、(2,0)、(2,1)、(2,2)。
両方に合格したかだけを問う検査を集めても、この区別は復元できない（`noMenu`）。
-/
#check YutaUsage.D
#check Yuta.ResourceClients.finiteIff
#check Yuta.ResourceClients.Erasure.Separate
#check Yuta.ResourceClients.Erasure.separateExact
#check Yuta.ResourceClients.Erasure.six
#check Yuta.ResourceClients.Erasure.minimal
#check Yuta.ResourceClients.Erasure.noMenu

/-! 長さ付きベクトルの実験では、消去後のコードが同じでも、消去前に二度参照した項と
未使用の項がある。`grade_iff` はこの実験の観測同値と現行の `D` の値の一致を結ぶ。 -/
#check Yuta.ResourceClients.Dependent.targetOnly
#check Yuta.ResourceClients.Dependent.operational
#check Yuta.ResourceClients.Dependent.lowerBound
#check CompositionOrigin.Future.Demo.grade_iff
#check CompositionOrigin.Future.Demo.exactCosts

/-! 反例として、引数を使った後に捕捉セルを一度使う関数を考える。
各セルの予算上限が 1 で別々のセルも試せるなら六分類。必ず同じセルを使うなら
一回分は捕捉側が使う。引数は未使用・消去前だけ使用・実行時にも使用の三分類で足りる。 -/
#check CompositionOrigin.Joint.six
#check CompositionOrigin.Joint.three
#check CompositionOrigin.Joint.realized

/-! ## 4. どんな使用権を基本契約として用意すればよいか

論理と実行の二つの収支、型引数のコピー証拠の個数を与える。各収支は資源を増やさず、
実行側の必要量・返却量はそれぞれ論理側以下とする。空の契約と、合法な二つの
非空契約に分割できない契約を集める。この集合が空間合成で全ての合法な契約を生成する。
-/
#check Yuta.ContractBasis.Stock
#check Yuta.ContractBasis.Legal
#check Yuta.ContractBasis.Basic
#check Yuta.ContractBasis.basic
#check Yuta.ContractBasis.generate
#check Yuta.ContractBasis.census
#check Yuta.GrantBasis.spans_iff
#check Yuta.GrantBasis.minimum

/-! 七つのうち「証拠を持たない六つ」と「空を無償で使えるときに必要な六つ」は違う。
前者は証拠だけの契約を除き、後者は空を除く。逐次合成の閉包は無限にもなる。 -/
#check Yuta.GrantBasis.free_unit
#check Yuta.GrantBasis.six
#check Yuta.ContractBasis.unbounded

/-! ## 5. 同じ検査から使用量と使用権を読み分ける

使用履歴は各出現が実行時に残るかを並べたもの。`test` は全出現を論理側で、
残る出現だけを実行側で賄えるかを判定する。入力に `Grant` は使わない。

* 履歴を比べる。証拠なしの全基本契約で合否が一致することと、使用量が等しいことは同値。
  この同値は連結と代入で保たれる。
* 基本契約を比べる。全履歴で合否が一致することと、証拠を除いた収支が等しいことは同値。
  従って、使用回数だけから型引数のコピー条件は復元できない。
-/
#check Yuta.Origin.Paths
#check Yuta.Origin.measure
#check Yuta.ResourceSemantics.test
#check Yuta.ResourceSemantics.Same
#check Yuta.ResourceSemantics.usage
#check Yuta.ResourceSemantics.compositional
#check Yuta.Origin.appendD
#check Yuta.Origin.plugD
#check Yuta.ResourceSemantics.rights
#check Yuta.ResourceSemantics.noQuantityRule

/-! ## 6. なぜ現行の Grant は七種類か

数量で区別できない `index` と `copied` を、型引数のコピー証拠を使う項で区別できる。
証拠を論理需要ゼロの契約に限る方針を外すと、候補は十二になる。
現行の制約のもとでは、基本契約と `Grant` の変換が双方向に元へ戻る。
-/
#check YutaUsage.Grant
#check CompositionOrigin.Future.Contract.opposite
#check CompositionOrigin.Future.Contract.full
#check Yuta.ResourceSemantics.profiles
#check Yuta.ResourceSemantics.profileCount
#check Yuta.ContractBasis.representable
#check Yuta.ContractBasis.encode
#check Yuta.GrantBasis.decode
#check Yuta.GrantBasis.decode_encode
#check Yuta.GrantBasis.encode_decode
#check Yuta.GrantBasis.seven

/-! ## 7. 検査器はこの情報をどう使うか

一つの束縛では `Fits`、各束縛を独立に検査する文脈では `Budget` が履歴の検査に一致する。
逆に全ての `Fits` に答える表現は異なる使用量を潰せない。`mixed` を判定対象から
外した場合に限り、ここでの五分類で足りる。
-/
#check YutaUsage.Fits
#check Yuta.ResourceSemantics.kernelTest
#check Yuta.Typing.Budget
#check Yuta.ContractBasis.reconstructed
#check Yuta.Origin.faithful
#check Yuta.Origin.five_iff

/-! 引数の使用量に掛ける係数は、許された最大の履歴と同じ振る舞いをする必要がある。
最後に現行の引数計算、下限、コピー条件との対応を確認する。 -/
#check Yuta.GrantBasis.maximum_iff
#check Yuta.GrantBasis.billing_iff
#check Yuta.GrantBasis.argument
#check Yuta.GrantBasis.least_iff
#check Yuta.GrantBasis.copy_rules

#print axioms Yuta.ResourceSemantics.usage
#print axioms Yuta.ResourceSemantics.rights
#print axioms Yuta.GrantBasis.minimum
#print axioms Yuta.ContractBasis.reconstructed

/-! ## 8. 将来の操作が失敗しないために何を覚えるか

型や所有権の注釈を使わず、確保・読み書き・参照のコピー・解放からなる有限の逐次命令列
を考える。番地の比較、容量制限、値による分岐はない。観測するのは命令列の成否だけ。
二つの名前を別々に読めても、一方を解放して他方を読むと失敗するなら、同じ生きた
セルを指す。このテストで、全ての将来の成否を予測するのに必要な別名関係を復元できる。
-/
#check AliasSafety.Safe
#check AliasSafety.Future
#check AliasSafety.Alias
#check AliasSafety.probe
#check AliasSafety.minimal

/-! **命令列全体の安全性の必要十分条件。** このモデルでは
`Safe s w ↔ Independent s w ∧ Loans s w`（`factor`）。
各名前を単独で追い、読み書き・コピー元の使用・解放の時点で生きているかを調べる。
さらに各解放で、後続が上書き前の値を必要とする名前を別名経由で無効にしないかを調べる。
使われない別名は残ってよい。`exactTrace` は生きた別名関係からの予測との同値、
`executeEmpty` は空の状態からの検査器の健全性と完全性を示す。
§14 の機械には範囲やモードの検査もあり、この同値の対象はここでの五操作に限る。 -/
#check AliasSafety.Independence.Independent
#check AliasSafety.Independence.Loans
#check AliasSafety.Independence.factor
#check AliasSafety.exactTrace
#check AliasSafety.executeEmpty

/-! 保護する名前を選ぶと、解放が可能でその名前を使う全ての将来の成否も変えない条件は、
対象が生きていて保護対象と別名でないこと。他の全ての名前を守れば一意性が必要になる。
一つの安全な続きだけを守るなら、上書きされる前の値を必要とする名前について調べればよい。 -/
#check AliasSafety.LocalFuture
#check AliasSafety.Separate
#check AliasSafety.release
#check AliasSafety.uniqueFree
#check AliasSafety.need
#check AliasSafety.earlyFree
#check AliasSafety.Independence.borrowEnd

/-! 区画ごとに独立に検査したい場合はどうか。コピーを区画内に限り、解放できる区画を
固定すると、解放可能な区画が触れる生きた別名をその区画に全て含むことが必要十分になる。 -/
#check AliasSafety.Independence.Admits
#check AliasSafety.Independence.Closed
#check AliasSafety.Independence.anyLocal

/-! ## 9. 成否だけでは見えない二つの壊れ方

**他の利用者が読む値が変わる。** 生きたセルに書いても命令の成否は変わらない。
任意の書き込みから別の名前で読む値を守るとき、書き手とその読み手の間に排他性が要る。
読み手同士が同じセルを指すことは妨げない。 -/
#check AliasSafety.writeSafe
#check AliasSafety.writeValues
#check AliasSafety.Independence.writerCriterion
#check AliasSafety.Independence.sharedWrite

/-! **到達できないセルが残る。** 安全な列で解放は高々一回。新しく確保したセルを
ちょうど一回解放したことと、最後にそのセルが残らないことは同値。最後の参照を
上書きすれば、どの命令も失敗せずにセルを失える。 -/
#check AliasSafety.Independence.conservation
#check AliasSafety.Independence.affine
#check AliasSafety.Independence.linearIff
#check AliasSafety.Independence.leak
#check AliasSafety.leakInvisible

/-! ## 10. 誰が、どの世代のセルを解放できるか

ここからは権利を明示するモデルを使う。局所と外部の権利が重複せず、合わせると
確保済みの番地とその世代にちょうど一致することを `Valid` とする。同じ権利を
二者に渡せるのは空の場合だけ。権利の移譲は全体を変えない。所有している間に
書き込みを反復できることと、同じ権利で二度解放できることも区別する。 -/
#check Research.Ownership.Rights
#check Research.Ownership.Join
#check Research.Ownership.Valid
#check Research.Ownership.Observation.duplicate
#check Research.Ownership.transfer
#check Research.Ownership.Observation.repeatWrite
#check Research.Ownership.Observation.noRepeatFree

/-! 同じ番地を再利用したときに古い権利が復活してはいけない。世代を自然数で進める
台帳ではこれが保たれる。単一番地で世代タグを照合するモデルでは、全ての古いタグを
拒否できることと、タグ付けが単射であることが同値。二世代で循環する例では破れる。
また、借用でヒープが変わらなくても使用量は変わる。 -/
#check Research.Ownership.reuse
#check Research.Ownership.neverRevived
#check Yuta.HistoryAlgebra.noReplay
#check Yuta.HistoryAlgebra.wrap
#check Yuta.HistoryAlgebra.sameHeapDifferentUse
#check Yuta.HistoryAlgebra.joint

/-! ## 11. 解放してよいことの必要十分条件

初めに台帳と参照グラフが健全で、残す根は存在し、解放する番地は全て確保済みとする。
一つの番地に複数の論理参照を置く場合、そこにある箱を全て消去対象に含める。

1. 外部の権利を変えずに台帳の整合性を保つ ⇔ 対象全ての権利を局所側が持つ。
2. 残す根から全ての経路で読み取り結果を保つ ⇔ その根から消す箱へ到達できない。

`releaseIff` が両方を合わせる。権利を持つ箱でも、返した包みから読めるなら消せない。
逆に読めない箱でも、権利を他者に渡した後は自分で解放できない。
具体例は `Tests/AutoRegion_Authority.lean` の `Examples.independentTests`。
-/
#check Research.Ownership.HoldsAll
#check AutoRegion.Authority.Ledger.retireIff
#check AutoRegion.Authority.Visible
#check AutoRegion.Authority.Same
#check AutoRegion.Authority.Apart
#check AutoRegion.Authority.eraseIff
#check AutoRegion.Authority.robustIff
#check AutoRegion.Authority.Ledger.releaseIff
#check AutoRegion.Authority.Ledger.covered

/-! **到達不能な箱の辺も守る場合。** 残す根と無関係な箱からでも、消す箱への辺が
残ればグラフの健全性は壊れる。上の条件 1 に加え、残す箱から消す箱への直接の辺が
なく、根自体を消さないことが必要十分。辺が同じ深さか浅い側にしか向かない領域では、
ある深さ以上を一括で消せば、辺についての条件が自動で成り立つ。 -/
#check Regions.OK
#check AutoRegion.Authority.Closed
#check AutoRegion.Authority.Ledger.fullReleaseIff
#check AutoRegion.Authority.suffixClosed

/-! ## 12. 一つの物理遷移に必要な最小の権利は何か

`Transition` は同じ世代に残る箱とそこから読める値を保つ。実現済みの遷移について、
両端の台帳を結ぶための必須の初期権利と、途中の区間も保護するための必須の初期権利が
一致する。台帳が両端で配列と対応するとき、初めに有効で最後に失われた番地・世代の組が
ちょうど必要になる。番地を再利用しても古い世代は失われる。 -/
#check AutoRegion.Joint.Transition
#check AutoRegion.Joint.Release.possible
#check AutoRegion.Joint.Release.safe
#check AutoRegion.Joint.Release.safe_iff
#check AutoRegion.Joint.Release.required_iff

/-! 検査済みの項と配置を結ぶのが `issued`。論理側と物理側で線形な位置が実際に使われ、
その位置に番地があり、元の世代が失われる条件まで含む。一回使用という情報だけでは
解放の判定は完結しない。`releaseSplit` は残りの需要を保った解放の十分条件を与える。 -/
#check AutoRegion.Joint.Layout
#check AutoRegion.Joint.Release.issued
#check AutoRegion.Joint.Release.consumption
#check AutoRegion.Joint.releaseSplit
#check AutoRegion.Joint.Released.keep

/-! ## 13. 解放する位置を実行前に決められるか

同じ検査結果を使う実行の集合を固定する。全実行で最小の権利を過不足なく選ぶ位置の
一覧が存在する ⇔ 同じ位置に番地がある場合に、権利が必要な例と不要な例が混在しない。
`select_spec` は両方の例の存在を正しく判定する関数を与えた場合の結論。 -/
#check AutoRegion.Joint.Release.Exact
#check AutoRegion.Joint.Release.Uniform
#check AutoRegion.Joint.Release.static_iff
#check AutoRegion.Joint.Release.select_spec

/-! ## 14. 言語の検査からどのメモリ安全性が言えるか

**消去後のスタック機械。** `Fault` は解放後の読み取り、二重解放、範囲外、
種類の不一致、モード違反を区別する。任意のステップ数に対して実行計画がある
（`Scheduled`）とき、初期状態から一歩ごとに `Sound` が保たれ、失敗状態に入らない。
正常終了時には、残るセルと結果から到達できるセルが一致する。 -/
#check Yuta.Memory.Fault
#check Yuta.Memory.Model.Scheduled
#check Yuta.Memory.Model.Sound
#check Yuta.Memory.Model.preserve
#check Yuta.Memory.Model.invariant
#check Yuta.Memory.Model.safe
#check Yuta.Memory.Model.noLeaks

/-! **検査からの入口。** 宣言表と宣言列が検査済みで全宣言に本体があり、入口が
`TermOK` を満たせば、展開後の項から少なくとも一つのプログラムが生成され、全生成結果で
安全性が成り立つ。これは十分条件。失敗しない任意のコードが型付けできるとは主張しない。
`Surface.Kernel.referenceMemory` は検査関数の受理と `Whole` から同じ保証へ進む入口。 -/
#check Yuta.Admission.Whole
#check Yuta.Memory.AllResults
#check Yuta.Memory.safe
#check Yuta.Memory.noLeaks
#check Yuta.Memory.agrees
#check Surface.Kernel.referenceMemory

/-! **閉包を使う実行経路。** こちらの `fromTerm` は、全宣言に本体があるときの
`TermOK` と、型・使用量が対応する証明付き呼び出しの存在を両方向に結ぶ。
`Correct` は同じ返り値と配列について、値の意味、所有権の遷移、最小の権利を要求する。
`runClosed` の結果の `peak` は宣言の読み込みと領域を返す前の一時セルを含む最大配列長。
これらは各モデルの保証であり、任意のネイティブ実装や並行実行の安全性は含まない。 -/
#check AutoRegion.Joint.Closure.IssuedRun.Correct
#check AutoRegion.Joint.Closure.IssuedRun.Certified
#check AutoRegion.Joint.Closure.IssuedRun.fromTerm
#check Surface.Kernel.memory

#print axioms AliasSafety.minimal
#print axioms AliasSafety.Independence.writerCriterion
#print axioms AutoRegion.Authority.Ledger.releaseIff
#print axioms AutoRegion.Authority.Ledger.fullReleaseIff
#print axioms AutoRegion.Joint.Release.issued
#print axioms AutoRegion.Joint.Release.static_iff
#print axioms Yuta.Memory.safe
#print axioms Surface.Kernel.referenceMemory
#print axioms Surface.Kernel.memory
#print axioms AutoRegion.Joint.Closure.IssuedRun.fromTerm
