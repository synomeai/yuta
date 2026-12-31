# 検査済みの使用量から物理実行まで

統合の基準は手元の処理系。GitHub main の b2bb5923 から、実行命令を持たない TermOK に対する消費規則を取り込んだ。物理実行では Issued の出力を閉包に具体化する。関数セルは捕捉番地と呼び出せる本体を保持する。番号を解決する物理実行用の表は作らない。閉じた呼び出しでは CLI もこの配列を使う。

## 一つの導出で得られる保証

[CertifiedMinimum.lean](CertifiedMinimum.lean) の `fromTerm` は、すべての宣言に本体がある検査済みモジュールを対象とする。
入力は名前解決後の項と、モジュール内で記述した型に対する `TermOK`。この判断の成立と、同じ使用量を持ち、結果型が変換で一致する発行済みの呼び出しに以下の保証がそろうことが同値になる。

- `Correct` は `runClosed` が返す番地と配列を固定する。その番地が表す値と呼び出し式の関係を `Holds` で記録する。正規形と各深さの観測の一致は `Holds.normal` と `Call.sn` から、正規形の型は `Built.safeAt` から導ける。空ヒープからの所有権の履歴、参照の閉包性、結果を加えたレイアウトが同じ配列で成立する。
- `leastRoots` は呼び出しが直接要求する名前の集合を包含順で比較する。同じ項の任意の使用量導出で実行需要をすべて覆う集合は、実際の `Call.roots` の真の位置を含む。宣言本体がさらに要求する名前は読み込み時に展開される。
- [導出の最小性](../DerivationMinimum.lean) の `issued` から、同じ呼び出しの各名前に必要な破棄・論理的複製・実行時複製の権利を得る。

`certifiedMinimum` は既にある `Call` に直接使える。すべて証明側の結合であり、ローダーや評価器を変更しない。

### 所有権付き実行の結果を直接読む

[CertifiedMinimum.lean](CertifiedMinimum.lean) の `executeOwned c whole` は番地と配列を返す。返り値の型は `{r : Result // Correct c r}`。証明を消去した値は定義上 `runClosed c whole` に等しい。`Correct` の第2引数には返却結果を指定する。従来の `Correct c whole` に対応する主張は `Correct c (runClosed c whole)` であり、`(certifiedMinimum c whole).1` で得られる。

`observeOwned` はこの配列から直接、指定した深さでデータを読み出す。[Machine.viewNode と viewPair](../../Yuta/Surface/Machine.lean) が値と番地の両方で表示するフィールドを選ぶ。`heapView_eq` は表現関係を満たす番地について、深さ不足や関数の表示エラーも含めて値の観測との一致を示す。`observeOwned_safe` は読み出しが成功すれば、そのデータが到達可能な配列にあり、型の付いた正規形の可視部分と一致することを示す。Native の実行を仮定しない。

### 所有権付きの実行入口と CLI の対応

[World.run と World.runWith](../../Yuta/Surface/Link.lean) は入力検査後の環境が閉じていれば [observeOwned](../../Yuta/Ownership/Observation.lean) でヒープを直接読む。未定義の宣言があれば正規化する。失敗時の Native による再試行はない。

[Kernel.runView_safe](../../Yuta/Surface/Witness.lean) の閉じた場合は `observeOwned_safe` を用いる。共通の `World.runUsing_safe` から文字列入力の `World.run_safe` と解析済み入力の `CheckedWorld.runParsed_safe` を導く。成功した表示について核の受理、正規形との対応、型、使用量の予算を示す。[World.RunResult.owned](OwnedRun.lean) はこの結論から、入力検査後の環境が閉じていれば、表示に使ったデータが同じ呼び出しの返却配列から読め、その配列に所有権遷移と解放権の最小性が成り立つことを導く。

[比較テスト](JointInitialTests.lean) の `runWith_of_native` は従来の実行が成功するとき、同じ入力から同じ文字列を返すことを示す。`runView_owned` は観測の成功を保存する関係 `Keeps` を示す。共通の引数検査と表示には `Keeps.bind` を適用する。`nativeAgreement` と `observeOwned_iff` は比較側だけで使う。[生成 C の検査](check.sh) は閉じた呼び出しの物理実行が1回であることと、所有権付きの入口が旧評価器を呼ばないことを調べる。

テストでは `World.run` と `CheckedWorld.runParsed` および両者の安全性定理、`certifiedMinimum` の型と本体の依存をたどり、`directAt` と Native の `execute`、`eval`、`dispatch` が現れないことも調べる。共通の閉包表現は残す。

固定上限での失敗、診断の一致、短絡評価で省ける計算量、Lean ランタイム上の確保・解放の一致は未証明である。

### 物理的な解放権

[ReleaseMinimum.lean](ReleaseMinimum.lean) の `least` は、同じ所有権台帳の始点と終点を結ぶ合法な履歴を比較する。
初期の権利を実行側と外部に分け、実行側に渡す番地と世代の組を包含順で比較する。
外部の権利は変化しないので、初期に有効でセルが変わる番地の権利は必須になる。
逆に、変化しない番地への操作を履歴から除き、交換は必要な側の書き込みだけを残すと、この集合だけで同じ終点に到達できる。

`Correct` では読み込み直後と返却後の台帳を比較する。両端で台帳の値が番地に対応するので、
`issued` により、呼び出しが要求し、物理的にも線形な権利を与えられたスロットのうち、
返却時に元の世代が失われるものがちょうど必要になる。同じ番地を再利用しても旧世代の権利は必要になる。
単一の消費操作なら `consumption` により、発行済みのオペランドと配置から事前に求められる。

### 途中の安全性を保つ最小性

`Correct` は `safeLeast` を使う。元の実行を前半・任意の区間・後半の三つの
`Transition` に分けたとき、区間の両端の配列と台帳をそのままにして、区間の
`Transition` と両端の `Valid` が成立する。外部の権利は固定し、権利の射影を
区間の選択より先に決めるので、隣り合う区間で権利が食い違わない。
`Transition.frame` により外部のセルとそこから読める値も保たれる。

世代は単調に増加する。初めから存在し、最後に同じ世代を持つセルは、どの境界でも
`Transition.keep` により同じ内容を保つ。これらを外部に預け、最初に空いている番地は
途中の確保に使えるように残す。`safe_iff` はこの条件を加えても必須の初期権利が
増えないことを示す。`JointTests.lean` の `safeExits` は既存の値を返す場合と
新しいセルを返す場合の両方で、初期の解放権が空で足りることを確認する。

保証の単位は配列・台帳・参照の整合性が成立する物理遷移の境界。
台帳内部の個々の書き込みや命令順序は変わり得る。元の型付きレイアウトの権利を
そのまま削れるとは限らない。確保回数やピークメモリも比較の対象外。

### 導出だけで解放位置を選べる条件

[StaticRelease.lean](StaticRelease.lean) の `typedPlan` は `runIssued` を対象とする。
型付きの環境、配置、台帳の整合性を仮定すると、十分な評価深さでは、
既存の `destination` に `q.consume` と発行したコードを渡すだけで解放位置を選べる。
選択なしなら最小の初期解放権は空。位置を選んだ場合はその位置のセルの現世代だけが必要になる。
`splitValue` が対象の対を保証し、`swapAt_safe` が世代を更新する。
`grant_iff` により、論理上の選択と物理側の選択の一致には、選んだ位置の許可だけが必要十分。
借用によりその許可が失われる場合、同じ選択をそのまま使う保証はない。

一般には、一つの `Issued` に対して対象とする実行の範囲を `family` で指定する。
`Run` は配置と物理遷移を記録し、特定の評価器で到達できるかは範囲を指定する側が制約する。
`static_iff` は、実行需要のある線形な位置を一つずつ見て、セルがあるときに
解放と保持の両方が起こり得る位置がないことと、固定の位置リストが存在することの同値を示す。
セルがない場合は `gather` が飛ばす。別の位置を使った代用ができないことは
`Fits.privateRoot` から従う。番地と世代まで固定するには、各実行の最小集合自体が一致する必要がある
（`constant_iff`）。

`select_spec` は、各位置で二つの結果が起こり得るかを正確に示す要約を与えれば、
`select` が包含順で最小の固定リストを返すか、存在しないことを判定できると示す。
全プログラムの到達可能性を自動で決める手続きは仮定していない。
`typedPlan` はこの要約を必要とせず、実行時にも判定器を呼ばない。

## 型付け規則から実行関数まで

[SlotCode.lean](../../Yuta/Kernel/SlotCode.lean) の `Generates o d s l t f` は、操作 `o` を使って項 `t` から結果 `f` を生成する関係。代入 `s` と各スロットの生存情報 `l` は型付け規則から得る。この関係だけでは型付けの成功を要求しない。

[CheckedEmission.lean](../../Yuta/Ownership/CheckedEmission.lean) の `interpreter_iff` は空文脈で、`DerivationFold.Certified` を満たす検査器が使用量と関数を返すことと、検査で同じ使用量が成立してその関数が `Generates` を満たすことの同値を示す。検査結果の一致だけでは任意の付加情報の一致を導けない。ここでは同じ `finish` と、操作を固定したときの `Generates.unique` を使う。

[ProofDependencies.lean](ProofDependencies.lean) で生成・一意性・番地変更・組の交換の直接証明から命令の生成や解釈に依存していないことを検査する。`IssuedRun.swap` では任意の入力ヒープと環境で実際の閉包実行が返す番地とヒープを求める。この実装は新しい組を末尾に確保する。解放権のある入口は下の `linkedPhysical` で扱う。

## 型付けから返却後のヒープまで

[Runs.lean](../../Yuta/Kernel/Runs.lean) の `Execution Body` は生成操作とその計算等式を指定する。関数値に入れる本体が変わっても、`HoldsFor` の関数節は捕捉環境と本体の生成根拠を保持する。`allFor` が項と再帰分岐を同時に扱うため、`Code` と閉包で強正規化の帰納法を繰り返さない。`evalRunsOn` は一般の文脈を扱う。使用量で環境を絞る処理は [JointUse.lean](../../Yuta/Ownership/JointUse.lean) の `projectedRuns` にまとめた。`projectFrame` で必要なスロットの対応を保ち、`allFor` に同じ型付け・使用量・生成の証明を渡す。閉じた項では `emptyFrame` を使う。`Direct.preservation` に必要なのは文脈の構成証明 `Built` と実行の証明で、保存済みの命令を持つモジュールは要らない。

| 共通の定理 | 必要な根拠 | 利用箇所 |
| --- | --- | --- |
| `Joint.projectedRuns` | 代入後の型付け、使用量、環境、生成規則 | `RepOn.resume`、`typedEvaluation`、`Logical.runs`、`linkedPhysical` |
| `Joint.accountRange` | 入力、確保後、返却後の配列長の関係 | 参照実行の `realizeOn` と直接実行の `Extension.finish` |
| `Depth.witness` | 空文脈で発行した導出とシグネチャの整合性 | 停止性、深さの境界、所有権保存 |
| `Closure.exact_heap` | 任意の深さでの参照評価の成功 | 返り番地と全セルの一致、`Closure.preservation` |

[JointOwnership.lean](../../Yuta/Ownership/JointOwnership.lean) の `accountRange` は入力長 ≤ 返却後の長さ ≤ 確保後の長さから、区間の取得と末尾返却の二つの履歴を構成する。入力のメモリと権利が整合していれば、入力区間の各世代と権利は保存される。配列長だけではセルの内容や参照の安全性は決まらない。値の表現と閉包性は各実行の証明が担い、既存番地への書き戻しには別途 `Fits.rebuild` を使う。

[JointDepth.lean](../../Yuta/Ownership/JointDepth.lean) の `Depth.Safe.memory` は、保存されたレイアウトから `Depth.Memory` を導く。`Depth.Memory` の前提は値の表現と空状態からの遷移だけである。`Memory.closed` は遷移から閉包性を、`Memory.valid` は空状態の所有権と遷移の履歴から権利の有効性を導く。閉包では `Closure.Safe.memory` がさらに、セルを詰め替えても配列長が変わらず、同じメモリが使えることを示す。直接実行の `IssuedRun.physical` は参照実行との一致を前提にしない。

## 値とヒープの対応

[JointRuns.lean](../../Yuta/Ownership/JointRuns.lean) では、論理値 `WithBody B` と物理セル `BoxOf B` が同じ本体型 `B` を使う。`RepFor valid h v p` はヒープ `h` の番地 `p` が値 `v` を表すことを示す。関数では本体が一致し、`valid` を満たし、捕捉環境が `ManyFor valid` で対応する。使用する変数だけの対応は `RepOnFor` で表す。

| 特殊化 | 本体と条件 | ヒープ遷移 | 追加の保証 |
|---|---|---|---|
| `Rep` と `Many` | `Code`、条件なし | `Grows` | `Available` と結果の番地に対する条件 |
| `Logical.At` と `Logical.Env` | `Fn`、`Generated` | `Extension` | 既存セルの読み出しと閉じた境界 `Cut` の保存 |

`RepFor.rename` は捕捉先を含む番地の付け替えを扱う。恒等写像への特殊化が `RepFor.move`。残す範囲が閉じており、結果の根が範囲内なら、`RepFor.cut` により末尾返却後も対応が保たれる。

`Simulates` は論理評価が成功したとき、入力条件のもとで物理評価も成功し、ヒープ遷移と結果の対応が成立することを表す。`Simulates.bind` は途中のヒープで次の入力条件を回復し、二つの遷移を合成する。`Joint.joint` と `Logical.simulation` がこの定理を使うことを [ProofDependencies.lean](ProofDependencies.lean) で検査する。圧縮閉包を扱う [HeapRelation.lean](HeapRelation.lean) の `Sync` は二つの物理ヒープを比較し、失敗時のエラーの一致も要求するため、別に保持する。

### 関数適用と引数列の共通証明

`HeapModel` は `Simulates` を使うために、関数本体の条件、使用可能な番地、ヒープの遷移、物理計算の結果を読む方法をまとめる。参照側の `referenceModel A` は結果をそのまま読み、閉包側の `Logical.model n` は `test n` と既存の `testBind` を使う。どちらもヒープを拡張する区間では既存のセルを保存する。この性質から必要な部分だけを取り出して `Retains` を供給する。共通の再帰には全セルの保存を要求しない。

- `HeapModel.application` は、引数評価の前後で関数の番地とそこから到達するセルを保存する。関数本体の実行後に同じ関数が残ることは要求しない。
- `HeapModel.Arguments` は各引数が実際に返した番地を累積する。次の引数はその番地列を保護する。通常評価の `argumentsOfPreserves` は既存の拡張証明から義務を満たす。[JointTests.lean](JointTests.lean) では、最初の引数が子を返し、次の引数が親を上書きする例を同じ `mapM` の定理で検証する。
- `HeapModel.pending` は各適用の後で必要になるフィールドを指定する。再帰フィールドは最初の適用で自身を残す。再帰呼び出し中は部分適用した関数と後続フィールドを残す。帰納法の仮定を渡す段階では後続フィールドだけを要求する。`Ready` の `guard` は部分適用時に追加の不変条件を渡す。これらは証明でのみ使う。
- `frameEntry` は、先頭に束縛した待機列の保存を、部分導出の使用量分割から導く。`argumentEntry` はその結果と権利の証明を次の引数に渡す。`fieldEntry` は再帰呼び出し中に部分適用した関数と残るフィールドを保護し、外側のスロットへの書き戻しでは `EntryReceipt` から返り値の出所も導く。通常の `feedSim` は任意の待機列を保存できる既存の評価器向けの特殊化である。

| 共通定理 | 帰納法または場合分けの対象 | 保存する条件 |
|---|---|---|
| `HeapModel.calls` | `applyWith` が読むセル | 関数なら捕捉環境に引数を追加して β 簡約する。空値・組・ノードなら空値を返す |
| `HeapModel.arguments` | `List.mapM.loop` | 各引数の評価後も、既に得た値と番地が同じ順序で対応し、番地が使用可能である |
| `HeapModel.feedReady` | 各フィールドの再帰指定 | 通常の引数に続き、再帰指定があるときだけ帰納法の仮定を渡す。途中の確保を越えて残りの引数と戻り値の由来を追跡する |

`HeapModel.feedSim` は戻り値の由来を結論に要求しない特殊化。`armSupplied` は強い方の `feedReady` を使い、再帰結果がどの入力に由来するかを保持する。`ProofDependencies.lean` では両評価器の証明から共通定理への依存を検査する。

[JointClosure.lean](../../Yuta/Ownership/JointClosure.lean) の `Logical.semantics` は、生成済みの関数を論理的なスロットに適用する証明用の解釈。[ClosureResult.lean](../../Yuta/Ownership/ClosureResult.lean) の `Logical.simulation` は、この解釈が成功すると、同じ関数に対応する物理番地を渡しても結果が対応することを示す。スロットと番地は一対一でなくてよい。`At` は値の表現を、`Accounted` はメモリの世代と解放権の変化を扱う。

- `IssuedRun.physicalIn` は入力の対応 `Env`、入力の全参照がヒープ内に収まることを表す `ClosedHeap`、生成と論理評価の証明を受け取り、実行可能性も結論として返す。入力の全セルと権利を保存し、追加区間だけを取得する。結果と入力を残せる位置で末尾を返却する。
- `IssuedRun.physical` は空ヒープでの検査済みの閉じた項について上の前提を導出する。実行結果はカーネルの正規形と観測が一致し、正規形の型と使用量の予算、返却後の値の表現、ヒープの閉包性を同時に得る。所有権の履歴は確保区間と返却区間の境界から構成する。個々の命令の時刻を記録するものではない。

`Logical.Cut` は、残す区間から返す区間への参照だけを禁止する。入力内の参照順序は問わない。`ProofDependencies.lean` が直接証明から参照評価器への依存を検査し、`check.sh` が生成した C の入口に証明用の評価や再検査が残っていないことを確認する。

## 閉包から直接、既存の番地に書き戻す

[ClosureReuse.lean](ClosureReuse.lean) の `IssuedRun.entrySimulation` は、通常の実行と既存番地への書き戻しを同じ `HeapModel.Rel` で扱う。入力は導出が生成した関数の論理評価と `directEntry` の実際の処理。出力は値の表現 `At` と、実行後のメモリ、権利、世代更新を記録する `EntryReceipt` である。

- `remainingRoots` は後続の使用量 `rest` で使用するスロットの番地を集める。`Retains` はそれらを含む子参照について閉じた集合を取り、その中の元のセルが保存されることを要求する。二段の遷移は保存集合の共通部分で合成する。親だけを残して子を書き換える反例を [JointTests.lean](JointTests.lean) で確認できる。
- `ShellFor` は構築前の子の表現と、関数なら本体の条件をまとめる。`HeapModel.place` は新規確保と上書きの両方で、書き込み後のセルと保存された子から値の表現を導く。書き込み先の位置や確保順序に制限はない。上書きには `Fits.rebuild` による解放権と世代更新の証明が引き続き必要になる。
- `Retains.onUses` から残余環境の対応を一度だけ導く。書き戻しを自動選択する範囲は `pairDestination` が認識する組の再構築のまま。任意の再帰の途中で他の引数を上書きできるとは仮定しない。

### 待機列を型付け文脈として扱う

[ClosureReuse.lean](ClosureReuse.lean) の `Suspended` は、評価済みの値を順に束縛した導出を表す。各項とその型を直前の文脈で検査し、その時点の代入で得た意味と値の対応、物理表現、使用量の条件を記録する。次の束縛は先に導入した変数を参照できる。導出は `Prop` にあり、実行時に型や証明を保存しない。

| 定理 | 既存の規則と結論 |
|---|---|
| `Suspended.known` | `Known.bind` により、外側の検査文脈から延長後の検査文脈の存在を導く。 |
| `Suspended.extend` | `FrameFor.push`、`resultPermits`、`RepOnFor.cons`、`lastNext` を各束縛に適用する。物理側の権限には `inheritMode` を使う。 |
| `Suspended.move` | 待機列の根が `Retains` で保存されれば、同じ型と代入で書き戻し後にも導出が成立する。 |
| `Suspended.pending` | 再帰規則が要求する各待機列には、元の導出から先頭の束縛を零個以上取り除いて得られる文脈が存在する。 |

`frameEntry` は外側の文脈と待機列の導出から拡張後の評価条件を構成し、実行後の待機列の導出も返す。`bindPhysical` は書き戻した結果を一つ束縛する場合にこの拡張規則を使う。各束縛の総使用量はモードに合う必要がある。下記の一回分は後続のための予約である。物理ヒープに対する `Layout` は別途必要である。

`pending` は再帰のどの時点でどの束縛を外すかを表す。`guard` は部分適用した関数について呼び出し側が要求する条件を表す。型付き文脈だけで任意の関数に対するこの条件が成立するとは仮定していない。

### 待機列の保存を使用量から導く

物理環境を `qs ++ ps` とし、待機中の各変数を先頭に一回分ずつ束縛する。外側の使用量を `later` とすると `waiting qs later` は `Yuta.Metatheory.push 1` を束縛の数だけ適用した使用量である。[JointUse.lean](../../Yuta/Ownership/JointUse.lean) の `remainingRoots.waiting_iff` は、任意の番地 p について次の同値を与える。

```lean
remainingRoots (qs ++ ps) (waiting qs later) p ↔ remainingRoots ps later p ∨ p ∈ qs
```

`total = q.cost.den + waiting qs later` のもと、`partitionUse` が `Admit.useSplit` を使い、消費分を取り除いた残余を `rem + waiting qs later` と分解する。`Retains.right` で後者に制限し、上の同値から待機列と外側の両方の保存を得る。番地の重複は許す。解放権の排他性には引き続き `Layout` が必要である。

再帰フィールドでは `qs` に部分適用した関数と残りのフィールドを置く。書き戻し先が `qs.length + i` なら、結果は外側の `ps[i]` に対応する。待機列を先頭に置くこと、使用量の分割、書き戻し先が外側にあることは適用条件である。任意の捕捉環境に対してこれらを自動的に構成する処理は含まない。

### 部分計算の途中での書き戻し

`Start.Piece` は型と使用量を検査した部分導出である。部分ごとに `Issued.budget` を要求すると、前段で消費した線形変数まで後段で使うことになる。`bindPhysical` は全体に一度だけ予算を要求し、次の二つの分割を使う。

1. `total = q.cost.den + later` から前段の入力を取り出す。書き戻し先がスロット i のとき、`TermOK.partitionOfBudget` から `total = δᵢ + rest` を得る。`Last.residual` が i の後続使用を排除し、`Cells.outside` が他の使用済みスロットとセルの子からの別名参照を排除する。`rebuild` がこの条件から `Retains` を証明し、`linkedPart` が残る環境を移送する。
2. `push 1 rest = next.cost.den + future` で結果を新しい線形変数に束縛する。`FrameFor.push` と `lastNext` を使い、後段の実行とその先の `future` の値表現を導く。元の変数は使用量がゼロなので、新しい変数と同じ番地を持っていてもよい。

`bindPhysical` は前段が `pairDestination` で書き戻せる場合の `Action.bind` を扱う。後段は通常実行でも再構築でもよい。関数適用や再帰フィールドの内部に自動で書き戻しを挿入する最適化は対象外。[JointTests.lean](JointTests.lean) の `twoWrites`では、番地 1 を二度使う場合と、番地 1 の結果を残して番地 3 を使う場合を検査する。

[ClosureReuse.lean](ClosureReuse.lean) の `IssuedRun.linkedPhysical` は、開いた検査済みの項について、直接実行の入口 `(directEntry P (.ofIssued q)).runAt ps h` が返す値と所有権の変化を扱う。前提は型付けに対応する論理環境 `FrameFor`、物理的な権限を元の文脈以上に強くしない `Permits`、使用する名前の表現 `Logical.On`、解放権の分配 `Layout` とメモリの裏付け `BackedSize`。任意の入力配列が整合しているとは仮定できない。

[JointUse.lean](../../Yuta/Ownership/JointUse.lean) の `Cells.Layout` が関数本体から見るのは捕捉番地だけ。両実装とも `BoxOf.children` で辺を取り出し、同じ `Fits` を使う。`Logical.At` は値を読めることを示す。別名が二つあっても解放権は増えない。

| 生成時の選択 | 証明すること |
|---|---|
| 通常の閉包 | 既存のセルと権利を保存し、使用量に応じた環境で実行する。追加した区間を結果に合わせて末尾から返却する。 |
| 組の再構築に解放権がある | 消費した組の番地に一回書き、配列長を保つ。同番地の世代を更新し、結果を先頭に追加した文脈で `Layout` が成り立つ。 |

[RuleMemory.lean](../../Yuta/Ownership/RuleMemory.lean) の `Fits.rebuild` は、全体の使用量を `total = δᵢ + (spent + kept)` と分ける。外箱の消費が `δᵢ` に当たる。構築に使う `spent` の権利だけをフレームに移す。外側の計算が使う分も `kept` に含める。分割は証明の引数であり、実行時に使用量を計算しない。`Fits.children` が新しい参照先の生存と後続の排他権との分離を示し、`Fits.reissue` が同じ番地に新しい世代の権利を発行する。

[ClosureEntry.lean](../../Yuta/Ownership/ClosureEntry.lean) の `rebuildAt` は指定したスロットの古いセルを読み、構築が成功したときだけ同じ位置に一回書く。`IssuedRun.rebuild` がこの操作に一般定理を適用する。新しいセルに残る各番地は、元の子か `spent` の入力から得る。消去されたフィールドには番地がない。

| 使用量の分割 | 例 |
|---|---|
| `spent = 0` | `pairInto_safe` は取り出した子だけで組を作る。後続の権利とフレームは外箱の世代更新を除いて変わらない。 |
| `kept = 0` | 構築に残りの入力をすべて使い、外側の継続に必要な使用量を残す。 |
| 両方に使用がある | [IssuedMemoryTests.lean](IssuedMemoryTests.lean) では `Bridge.cut` で共有スロットを分ける。同じ番地 8 を指す二つの名前のうち、一つを構築に使い、もう一つを後続に残す。 |

直接実行では、`split` の対象が変数で、本体が明示的な Σ 型と二つの束縛変数から作る組なら、`pairDestination` がその場で `P.consume` の許可を構築規則に渡す。各フィールドの位置は 0 または 1 で、同じ位置を二度選ぶ場合も元の型検査を通る必要がある。実行時に残らないフィールドは `none` になる。`pairEntry` はこの入口が `pairInto` に簡約することを示す。構築する規則が既知なら、直接 `pairInto` を呼べる。`pairInto_safe` はその結果と、世代の更新、配列長、後続の文脈の保存を示す。この場合は入口の選択も不要になる。`borrowedEntry` は権限がなければ元の閉包実行になることを示す。型の計算が必要な組、外側の変数を含む組、子の計算が必要な組も通常の実行に戻る。

[TailWrite.lean](TailWrite.lean) の `TailDPS.lastWrite` が扱うのは論理ヒープである。`IssuedRun.commit` は `Cells.graph_replace` を使い、準備後のグラフと出力セルが一致する任意の末尾計算について、最後の書き込みが実配列の置換と一致することを示す。書き込み先に対する排他権は別途 `Layout` から得る。ログは証明にだけ現れる。

モジュール用の `link` は旧評価器と配列全体の一致を保証するので、交換だけを選ぶ `comparisonSlot` を使う。ここでは仮の番地による判定が残る。両方の入口で実際の書き込みは同じ `pairInto` を使う。

[ClosureInduction.lean](../../Yuta/Ownership/ClosureInduction.lean) の `branchSources` は選ばれた分岐の戻り元を追跡する。宣言と局所定義の消去式では [ClosureRoute.lean](../../Yuta/Ownership/ClosureRoute.lean) の `Route.advance` が、検査時に生成し `EntryCode.relays` に保持した分岐情報 と実際のタグに基づく継続を [FeedSubstitution.lean](../../Yuta/Ownership/FeedSubstitution.lean) の `Path.choose` および `advancePath` で正当化する。権限の決定に番地比較を使わない。

[MinimalSlots.lean](MinimalSlots.lean) と [CompactCapture.lean](CompactCapture.lean) は、生成に必要なスロットと、閉包が保存する環境を扱う。`correct` は生成された関数の一層の対応、`least` は任意の環境で自由変数の読み取りを保つ位置集合の最小性を示す。これらは独立に検証し、書き込み先を決めるための追加解析には使わない。

共通の生成先の型には `Code` が残る。`ProofDependencies.lean` は、`linkedPhysical` が命令列を組み立てたり解釈したりする関数や、それらとの一致を介した従来の保存証明に依存しないことを検査する。空き番地を探索するアロケータや、すべての構築規則の自動的なインプレース化は含まない。モジュール列の保存証明では参照評価との対応も利用する。

## 保存した導出からの実行

[IssuedRun](../../Yuta/Ownership/IssuedRun.lean) の `prepare` は `Issued.project` で型・使用量・閉包を残す。元の導出との対応は Prop にある。`sameCheck` は射影を変えても受理・型・使用量が一致することを、`resource_preserved` は消費・残余・操作が変わらないことを示す。

[Realize](Realize.lean) の `fromIssued` は保存された導出から安全性と番地の付け替えに対する一様性を得る。命題だけから出発する `constructLive` は導出を再構成する。[Behavior](Behavior.lean) の `realization` は生成される関数の構造的な条件と `Realizes` の対応を示す。`no_black_box` により、閉じた呼び出しの観測だけではこの条件を特徴付けられない。

## 閉包の再帰と参照評価の対応

[JointPlan.lean](../../Yuta/Ownership/JointPlan.lean) は `BoxOf B` に保存する本体の型 `B` に対して、呼び出し、セルの読み書き、分岐選択を定義する。逐次合成の証明は `foldBind`、再帰の停止性は `wellFounded` を共有する。親の評価が深さ `i + 1` で成功すれば、必要な子は深さ `i` で成功する。

[DirectWork.lean](../../Yuta/Ownership/DirectWork.lean) の `Driver.direct` と `Driver.branch` が項と分岐を相互再帰で実行する。`Work` の結論は、親が成功するすべての深さで計画の評価値とワーカーの返り値が一致すること。引数列と再帰フィールドもこの証明を使う。

[JointClosure.lean](../../Yuta/Ownership/JointClosure.lean) の `Worker.stepTerm` は `Fn.apply` で一段の計算を取り出す。関数セルには捕捉した番地と本体が入る。別の検査済みの項に渡すときも関数番号の付け直しは不要である。

`Depth.witness` が成功する深さと所有権保存の証拠を与える。`Closure.exact_heap` はその深さでの参照結果を、格納する本体だけ変換して実際の返り値に結び付ける。`Closure.cutoff` は最小の成功深さより下では参照評価が失敗し、それ以上では常に同じ実行結果に対応することを示す。深さを増やす探索も参照結果の変換も実行しない。

閉じた項は `trimResult` で返却する。外部ヒープを受け取る `Closure.executeIn` は入力長を下限とし、圧縮閉包の実行とキャッシュからの再開でも共有する。項と分岐の再帰は `Driver.direct` と `Driver.branch` だけが担う。

`Erased` は証明用の有界評価器と一段の計算規則を消す。`@[specialize o layer step]` は再帰の固定引数を入口ごとに確定する。`sh research/AutoRegion/check.sh --start` または `--all` で、生成 C の項と分岐の再帰がそれぞれ3引数と5引数であること、継続が追加の値を捕捉しないこと、共通の未特化関数に戻らないことを検査する。これは生成コードの検査であり、実行時間の上限を証明するものではない。

## 文脈とヒープを引き継ぐ閉包実行

[ClosureEntry.lean](../../Yuta/Ownership/ClosureEntry.lean) の `IssuedRun.advance` は現在の項と後続の使用量を足した `Input` から、実行結果を加えた次の `Input` を構成する。`preserveAll` の評価深さは証明の中だけで使う。`certifiedAt` は後続の使用量をゼロとし、結果のモードと使用量を `Fits` の範囲で選べる。`runAt_safe` は結果を線形に受け取る場合の定理である。捕捉番地と文脈の対応は `Input`、実配列と論理ストアの対応は `s = h.map pack` が保証する。

閉包の生成先は `closure` 一つで、モジュールの読み込みや再接続にも同じ生成操作を使う。解放権がある交換だけが元のセルを使う。[JointInitial.lean](../../Yuta/Ownership/JointInitial.lean) の宣言と [JointStart.lean](JointStart.lean) の局所定義は同じ `Route.advance` を使う。保存された型注釈と代入後の型注釈を区別し、権限はモードと選択された返却元から決める。[JointFilling.lean](JointFilling.lean) の `runReused` は導出を再利用し、接続先の初期ヒープを空から構成する。

[ClosureReuse.lean](ClosureReuse.lean) の `linkedPart` は全体の使用量を現在の式と後続の使用量に分け、消費後に残る番地の対応を保存する。`linkedPhysical` は後続分をゼロとした場合である。`bindPhysical` は組の書き戻し先が決まり、結果を一度使う予算と残余を次の式とさらに先の使用量に分割できる場合に、二つの閉包の間の環境・権利・配置と、二段実行後も必要な番地の対応を導出する。さらに、後段の開始時点から終了時点まで `future` の根とその参照先を保存する `Retains` も返す。

[JointInitialSequence.lean](JointInitialSequence.lean) の `executeSequence` は宣言の読み込みで得た権限を局所定義列へ渡す。`sequenceClosed` が空ヒープから結果までの履歴を与える。

## 圧縮閉包からの返却

[HeapRelation.lean](HeapRelation.lean) の `Growth` は既存のセルが変化しないことと、追加区間の構築・返却を記述する。[ReturnConstruction.lean](ReturnConstruction.lean) の `separate` は、入力の安全性、成長の証拠、返り番地が移動可能な入力か新規確保であることから、呼び出し側の権利および残存セルの参照と衝突しないことを示す。この証明は追記と末尾返却を行う経路に限る。

[ResultBind.lean](ResultBind.lean) の `static_agrees` は、引き渡し先が一変数で `Static` を満たすとき、`tryBind` が成功し `bindStatic` と同じ結果を返すことを示す。`Static` の証明は消去される。任意の返り値を無条件に線形移動できるという主張は含まない。

## 結論から必要な前提をたどる

| 結論 | 直接利用する事実 |
|---|---|
| [Closure.certifiedRun](../../Yuta/Ownership/JointClosure.lean) | 空文脈で使用量 u が受理されることと、その使用量を持つ Issued が得られ、閉包実行がその導出の物理結果を返し Safe が成り立つことは同値。 |
| [CheckedEmission.issueBill と checkWith_eq](../../Yuta/Ownership/CheckedEmission.lean) | 空文脈の予算を消去し、同じ型検査の結論から実行関数を作る。 |
| [Closure.exact_heap](../../Yuta/Ownership/JointClosure.lean) | `term_eq` とワーカーの成功時の等式から、返り番地とヒープ全体の一致を導く。 |
| [Closure.success](../../Yuta/Ownership/JointClosure.lean) | 検査成功と、同じ導出から得た実行関数・結果・安全性の存在は同値。 |
| [Closure.referenceAgreement](ReferenceAgreement.lean) | 閉じた TermOK から、手元の物理結果の表現、正規形の観測と参照モデルの到達可能性を得る。参照モデルとのヒープ同型は仮定しない。 |
| [Closure.Safe.memory](../../Yuta/Ownership/JointClosure.lean) | 同じ結果について物理セルの対応と空ヒープからの遷移を得る。開いた項では [Represents.memory](HeapRelation.lean) が呼び出し元のフレームの保存も導く。 |
| [Direct.issue_iff_bill](../../Yuta/Surface/Direct.lean) | 開いた項でも、使用量検査が成功し、かつ文脈の予算内なら同じ使用量の Issued を得る。逆も成立する。型注釈がある場合は issue_complete がこの特殊化になる。 |
| [TermOK.partitionOfBudget](../../Yuta/Kernel/Consumption.lean) | 消費対象と残余使用量の分割、残余の一意性、Action の分解は文脈の予算だけで足りる。TermOK と Issued は同じ補題を適用する。物理番地を解放できるかは別途 Layout が保証する。 |

## 残す実装と削った重複

- CheckedEmission.checkWith は子の二種類の需要を確定して、根の使用量検査に成功したときだけ出力関数を適用する。checkWith_eq は Direct.issue を仕様とした対応を証明する。
- 空ヒープで始まる評価の末尾返却は [JointRuns.lean](../../Yuta/Ownership/JointRuns.lean) の `trimResult` を使う。`trimResult_map` により、セルの表現を変換する前後で返却結果が一致する。外部ヒープを受け取る呼び出しでは入力区間を残すため、入力長と結果の上限の大きい方まで保持する。
- 物理実行の生成先から `.total`、`.memory` を削除した。`Code` の深さ付き参照評価は停止性・保存・反例の仕様として残す。番号付き関数表への変換と深さなしの命令解釈は不要になった。
- この結果は研究経路の物理ヒープモデルに対するもの。CLI 全体の切り替え、任意の外部ヒープの健全性、全割り当ての即時回収、C や Wasm の機械語レベルの安全性を結論に含めない。

## 再検証

リポジトリ直下で `sh research/AutoRegion/check-start.sh` が証明、実行例、生成 C の記号を検査する。通常の回帰テストは `sh research/AutoRegion/check.sh`。参照モデルとの比較は `--reference`、全検証は `--all`。増分検査と再検査は `lake build Tests.Incremental Tests.Recheck`。

[ProofDependencies.lean](ProofDependencies.lean) は `success` と `certifiedRun` の依存公理と、検査・保存証明への依存を検査する。以下で型と証明項の参照先を出力できる。

```sh
YUTA_PROOF_INDEX=1 sh research/AutoRegion/check-start.sh > /tmp/yuta-check.log
awk -F '\t' 'NF==3 && $1 ~ /^AutoRegion\./' /tmp/yuta-check.log | sort -u
```

列は起点、モジュール、定数名。Lean・Std・Init は除外し、生成補題を含む。証明に登場する定数の数を実行コストや独立な定理の数として扱わない。

### 検査の再帰を解釈する

[DerivationFold.lean](../../Yuta/Ownership/DerivationFold.lean) の `fold` は核の `WalkWith.descend` を直接使う。各規則は現在の文脈、式、より小さい式を別の既知の文脈でも検査できる関数を受け取る。棄却も答えに含む。`kernel_eq` は通常の検査との定義上の一致を示す。`forget_eq` は既存の `project_eq` を使って命令を生成しない検査と結ぶ。

- `equation` と `unique` は規則を固定したときの解の存在と一意性を示す。`fusion_iff` は二つの解釈の結果が変換で結ばれる必要十分条件を、実際に再帰が返す子について述べる。これ自体は決定手続きではない。
- `Hom.law` は任意の子で示せる十分条件で、`thenDo` で合成できる。`paired` は二つの結果を組にできることを示す。`annotate` は検査結果と追加情報の組を親へ渡す。同じ問い合わせの実行回数は保証しない。
- `Certified.sound` は各規則で保存した関係を再帰全体で保存する。過去の T7 の関係による融合の議論を、文脈と式で添字付けされた検査に適用した。観測が粗ければ得られる保証もその観測に限られる。
- [CheckedEmission.lean](../../Yuta/Ownership/CheckedEmission.lean) の `emitting` は各継続に渡す検査結果の一致を要求する。`cache_eq` で局所条件を満たす。`issue_eq` と [IssuedRun.lean](../../Yuta/Ownership/IssuedRun.lean) の `sameInterpreter` は、この条件を満たす任意の継続形式の解釈について、発行結果と既存の閉包実行結果の一致を示す。

`Counterexample.same` と `different` では、常にゼロを返す規則と、適用の右の子だけを採用する規則の結果が全入力で一致する。架空の子の答えを 1 にすると規則は区別できる。[DerivationFoldTests.lean](DerivationFoldTests.lean) の `tags` は全く同じ検査結果でも追加情報の一意性が壊れる例である。

この再帰はサイズが小さい任意の式に問い合わせられる。規則が実際に採用した前提だけからなる導出木の初代数性や、一度だけの評価、物理ヒープ操作列の同一性は主張しない。

### 閉じた項の導出木を消去する

[FusedProgram.lean](FusedProgram.lean) の `compile` は空文脈の項を受け取り、既存の `CheckedEmission.checkWith` で各規則の型、二つの需要に対する使用量、生成器を合成する。根の生きた需要が通ると `finish` が生成器を閉包に特殊化する。実行時に保持するのは型、疎な使用量、入口関数である。`Program` の追加条件はすべて Prop で、導出の存在証明を含めて消去される。

- `eraseTree` は [InitialDerivation.lean](InitialDerivation.lean) の初代数性から、子の検査結果が標準の答えであるとき各規則が標準の答えを返す任意の解釈について、導出木の評価結果が一致することを示す。`fused` は各出現の型選択を許す。`noTree` は同じ結果を固定した選択での融合定理にも接続する。
- `reference` は証明専用である。選ばれたペア型の表記が異なると、要求された文脈に一致する子がない場合がある。`lookup` はその場合に核の答えを仕様として使う。実行用の `compile` はこの探索や再検査を呼ばない。
- `notEnough` の例では線形引数を無視するラムダに消去時の導出が存在するが、生きた需要では拒否される。`complete` は使用量と生成関係による必要十分条件を示す。`agrees` はエラーを含む実行結果が `Closure.checkRun` と一致することを示す。
- `finish` は [IssuedRun.lean](../../Yuta/Ownership/IssuedRun.lean) の `physical` から、停止、簡約結果の型、ヒープの閉包性、開始時から最大時と返却時にかけての権利の記録を得る。これは抽象ヒープの保証である。使用量は検査中に求め、実際の確保・縮小は実行時に行う。

構文の再帰は一つである。合成された生成器の適用と実行関数内の再帰は残る。導出木の経路の一回性を、そのまま生成 C の操作回数や棄却時の最小性に拡張する定理は含まない。
