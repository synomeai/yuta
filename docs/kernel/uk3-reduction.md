# UK3　簡約・大域展開・観測の保存

## 何が入力の検査だけから分かるか

[ClosedEvaluation.lean](../../research/ClosedEvaluation.lean) の `Delta.expandedMulti` が、入力検査、大域定義の展開、多段簡約を接続する。環境 d に対し E を宣言順に本体を展開する操作、d₀ を大域項の表を空にした環境とする。文脈では各束縛子の型に E を作用させる。

$$
\operatorname{check}_d(\Gamma,t,A)=\mathrm{ok}
\quad\land\quad E(t)\to^* u
\quad\Longrightarrow\quad
E(\Gamma)\vdash_{d_0} u:E(A).
$$

展開直後、中間項、結果の再検査成功は仮定しない。結論は宣言的な型付け判断 Judges である。予算付きの検査器で再び受理されるか、使用量検査に通るかは別に扱う。既存の再検査は維持する。

## 1　ι簡約と資源

[EliminationUsage.lean](../../research/EliminationUsage.lean) の `iotaSafety` は、受理された elim が先頭で一段簡約できれば、結果に元の型と予算内の使用量導出 Spends が存在すると示す。各位置で検査時と実行時の両方の需要を比較する。簡約前が 0 または 1 なら一致し、多数なら増加しない。構築子の引数、分岐の外部捕捉、再帰に選んだ欄ごとの帰納仮説の需要を含む。後続の [multiSafety](uk3-execution.md) で任意の文脈内の有限簡約列まで一般化した。

## 2　任意の位置での多段簡約

[Inversion.lean](../../Yuta/Kernel/Inversion.lean) で、型変換を挟んだ関数、依存対、構築子の導出から導入時の情報を復元する。[TypedReduction.lean](../../research/TypedReduction.lean) の `parallelType` は型付け、引数列、分岐列を同時帰納法で扱う。束縛子の型が簡約されたときは恒等置換で文脈を移す。動機が変化したときは同じ経路で分岐の配置を復元する。各構文の他の部分を固定すれば一箇所だけでも簡約できる。

型族の簡約では、`Star.famIndices` が族名の保存と、各添字が対応する添字へ簡約されること（`Stars`）を同時に示す。[Inversion.lean](../../Yuta/Kernel/Inversion.lean) の `Meet` は、対応する各項が共通の簡約先を持つという関係 `Paired Join` の略記である。`Paired.mono` と `StepsOf.join` を使うと、簡約の向きが不要な証明でもこの結果を使える。

`checkedMulti` は入力の検査成功と有限列 Star から元の型を導く。大域名を保ったままでも適用できる。実装の正規化に対する系が `checkedNorm` である。

## 3　型変換と合流性

[Parallel.lean](../../Yuta/Kernel/Parallel.lean) では β、依存対の分解、ι を並行簡約 Par として定義した。経路による再帰引数の挿入を含めて置換との整合性を証明し、一段のダイヤモンド性から有限列の合流性を得た。[Compute.lean](../../Yuta/Kernel/ComputeSoundness.lean) の `Compute.star` は正規化に成功した計算を Star に移す。型の形の照合にも型変換にも、共通の簡約先があることを表す `Join` を使う。反射性、代入による保存、適用の合同はこの関係から従う。

[Normalization.lean](../../Yuta/Kernel/NormalForm.lean) で normal 判定に通った項が並行簡約で変わらないことを証明した。`Replay.unique` は異なる計算予算でも成功した再生結果が一致すると示す。停止性、変換判定の完全性、すべての型の意味論的モデルまでは含まない。

## 4　大域定義の展開

自由変数 #0 を本体に持つ定義をそのまま λ の内側に展開すると #0 が捕獲される。次の順でこの場合を排除する。

1. [ExpansionCommutation.lean](../../research/ExpansionCommutation.lean) で、空の局所文脈で検査された各定義が局所変数の置換で変わらないことを導く。宣言順に展開しても閉性が残り、展開は置換・簡約・型変換と整合する。
2. [FamilyTranslation.lean](../../research/FamilyTranslation.lean) で、帰納族が大域項より前に検査され、添字や欄の型、結果添字が展開で変わらないことを導く。
3. [GlobalSubstitution.lean](../../research/GlobalSubstitution.lean) で、新しい名前を追加しても既存の定義の解釈が変わらないことを使用し、全大域項に対する展開後の型付けを順に構成する。
4. [FamilyTranslation.lean](../../research/FamilyTranslation.lean) で、動機、分岐の帰納仮説、依存対の結果型も含め、全構文の型付け導出を移す。`auditedExpansion` がこれらの前提を環境監査から解消する。

証明から監査手順を参照するため UK2 の registerFamily と Env.rebuild を公開した。通常の入口は declare、declareData、Env.audit のままとする。未解決の外部入力を許す監査にはこの定理を適用しない。

## 5　早期消去と観測

[MachineObservation.lean](../../research/MachineObservation.lean) の `earlyEq` は、強正規化する項 t が正規形 u に到達するなら、ある深さ b 以降で、任意の投影予算 k について以下が成り立つと示す。

$$
\forall n \ge b,\ \forall k,\quad
\operatorname{early}_{d,n,k}(t)=\operatorname{payload}_{d,k}(u).
$$

early は先頭簡約を進め、構築子と依存対では実行時に残る欄だけを再帰的に観測する。対の型の判定と、先頭で進めない一般の部分項では通常の正規化器を使う。観測は一次データの族、タグ、欄の順序と対の構造に限る。VM コード全体の消去、実行時間、割当量の同値は扱わない。消去する欄にも入力時の検査と線形性の義務がある。

`observed` が公開の観測手順と接続する。`Delta.observationCoherent` は共通の簡約先を持つ二項について、両方の評価が成功し投影予算が同じなら、正規形の投影が一致する。十分な深さでの早期観測の一致は replayEq と組み合わせて得ると示す。

逆向きには反例がある。両欄が添字の依存対の内部に恒等関数の二重適用を置く。予算 3 では通常の正規化が枯渇しても早期観測は空の対を返す。予算 8 の通常観測は同じ対を返す。型検査成功を含めて hiddenExample で固定した。

## 再現

リポジトリ直下で `lake build Research` を実行する。[EnvironmentTests.lean](../../research/EnvironmentTests.lean) の belowBinder、nestedDefinitions が束縛子内の二段簡約、二つの大域定義と展開順、異なる予算での再生、自由変数のある定義の拒否を検査する。
