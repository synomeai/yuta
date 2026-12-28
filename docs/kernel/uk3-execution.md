# UK3　資源保存、停止性の構文判定と動的VM

## 検査成功から何を導けるか

| Lean の定理 | 入力の条件 | 結論 |
|---|---|---|
| [multiSafety](../../Yuta/Kernel/UK3/ResourceSteps.lean) | Request.check の成功、任意の有限簡約列 Star | 元の型と予算を満たす使用量導出が存在する |
| [certifiedSafety](../../research/ExecutionFirstOrderCertificate.lean) | 入力検査の成功、元の項の certifies が真 | 十分な評価予算で同じ正規形に到達し、型と資源制約を保つ |
| [certifiedExecution](../../research/ExecutionFirstOrderCertificate.lean) | 閉じた入力の検査成功、展開後の項の certifies が真 | 型付き正規形が存在する。一次データとして投影でき、生成に成功するか明示的に対象外となる場合、十分な評価・投影予算で VM の観測値が一致する |
| [Dynamic.safe](../../research/ExecutionFirstOrderDynamic.lean) | コード生成成功、対応する変数環境、命令木の深さ以上の VM 予算 | 実際の YutaRun.eval が成功し、元の項の早期観測に成功した場合は復号結果が一致する |

元の項の簡約と、大域定義を展開した後の計算では資源位置が変わる。multiSafety は同じ環境内の有限簡約列に適用する。大域を使うプログラムには、元の環境で入力の予算を検査してから展開する手順を維持する。

## 資源が減ってよい条件

[Principal.lean](../../Yuta/Kernel/UK3/Principal.lean) の typeUnique は、監査済みの同じ環境・同じ文脈・同じ項に付く二つの型が共通の簡約先を持つと示す。大域名の重複がないことを監査から導く。関数や対の型の成分を比較するときにこの性質を使う。

変数を置換するときは、すべての像の型と、消費される像の使用量を確認する。再利用可能な関数が線形資源を捕捉しない条件を保つため、各位置の検査時需要の上限も引き継ぐ。再帰欄については [armCosts](../../research/CheckerRuleArmCosts.lean) が分岐本体と帰納仮説の費用をまとめる。

検査時と実行時の各成分で、0 と 1 は厳密に一致し、多数回は増加しない。再利用できる引数を捨てる関数の適用では、多数回から 0 に減り得る。定理は元の測定値と矛盾しない使用量導出 Spends の存在を保証する。有限予算による再検査の成功は仮定しない。

## 停止性を自動判定できる範囲

[ExecutionFirstOrderTermination.lean](../../research/ExecutionFirstOrderTermination.lean) の Total は、有限回の簡約で正規形に到達できるという性質である。未検査の項には弱正規化だけを主張する。検査済みの項には checkedStrong と Compute.ends を使い、十分な深さで computeAt が同じ結果を返すことを示す。

`certifies depth t` は次の二経路で正規形への到達性を確認する。depth は構文を調べる深さであり、実行に必要な予算とは独立している。偽の場合は未判定とする。

1. [direct](../../research/ExecutionFirstOrderTotalPrograms.lean) は変数、宇宙、Π、Σ、λ、対、族、構築子、直接の λ 適用、直接の対分解を扱う。directRun は自由変数を任意の弱正規化する項に置換しても正規形に到達することを示す。VM で消す欄も正規化器が訪れる場合は調べる。
2. 外側が帰納型消去なら、対象の有限木と経路の整合性、非再帰欄の direct、各分岐が経路から決まる引数数を受け取ることを調べる。[Method.accepts](../../research/ExecutionFirstOrderTotalArms.lean) により、分岐の注釈と結果を変数、宇宙、Π、Σ、λ、対、族、構築子から作る場合、弱正規化する任意の引数列での正規形への到達を導ける。引数の個数、木の深さ、直接再帰欄の個数、族名は固定していない。

これらは十分条件である。分岐内部で任意の高階関数を呼ぶ場合や別の消去を実行する場合には個別の全域性の根拠が必要になる。この判定とは別に、検査に通った項はどの簡約順序でも止まることを後に証明した(`UK3.checkedStrong`、[強正規化と無矛盾性の証明](uk-normalization.md))。

### 反例

- Negative.noNormal は負の再帰型 D = roll (D → D) を不正な表に直接登録した場合、型が付いても正規形に到達しないと示す。現行の環境監査は D の宣言中に D を格納型から参照した時点で拒否する。
- genInsufficient は、未検査の式では消去欄にループを隠せるため、コード生成成功だけから元の項の停止性を導けないことを示す。両方とも公開の入力検査を通過した反例ではない。

## 動的実行と特殊化の境界

[ExecutionFirstOrderDynamic.lean](../../research/ExecutionFirstOrderDynamic.lean) は生存変数、直接の λ 適用、明示的な Σ 型を持つ対とその直接分解、構築子の入れ子を扱う。変数を slot、適用を app と lam、分解を split に変換する。消去する引数や分解位置には absent を置く。消えた変数の読み出しは生成時に拒否する。safe の証明では開いた環境の変数の対応を一つずつ拡張し、外側の変数や対の左右を取り違えないことを確認する。

[UK3.5f](uk35-integration.md) 以降、動的生成が明示的に対象外を返したときだけ hybrid が [ExecutionFirstOrderMachine.lean](../../research/ExecutionFirstOrderMachine.lean) の特殊化経路を使う。予算不足や内部エラーは hybridError によりそのまま返す。特殊化経路はコンパイル時に computeAt で正規形を求め、データの構造と生存欄を VM 命令に変換する。任意の再帰消去や高階呼び出しそのものを VM 上で実行する保証はない。

[ExecutionFirstOrderExecution.lean](../../research/ExecutionFirstOrderExecution.lean) はソース評価、投影、コード生成、VM の予算を区別する。dynamicResult では命令木の深さ以上の任意の VM 予算で実行が成功し、投影の予算を増やしても同じ観測値を復号できる。hybridResult は生成成功または明示的な対象外を示す Ready と、正規化と投影の結果から両経路を接続する。再生後の型検査成功を前提にしていない。

## 再現

- 既存の作業ディレクトリでは `lake build Research` を実行する。
- [CheckerRuleTests.lean](../../research/CheckerRuleTests.lean) の certifiedPrograms では二分木の再帰消去を特殊化し、直接適用を動的に実行する。経路長不足、構文走査の深さ不足、VM 予算 0 も確認する。
