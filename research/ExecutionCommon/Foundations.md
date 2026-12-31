# 文脈・代入・配置の証明地図

ここでいう寿命の終点は、残る全ての計算と呼び出し元の表現を保ったまま、箱を外せる境界。特定の実行で最後にロードした時刻とは区別する。

| 段階 | 使える根拠 | 境界 |
|---|---|---|
| 型付けから実行へ | Fused.compile と Fused.jointOwned が使用量、消去されたプログラム、計算結果、所有権付き実行を結ぶ | この実行経路の Transfer は印を使う |
| 文脈分割 | Conserve.transfer・plusDue・reuseDue と Partition.typed が私有の権利を分ける。reuse の追加負担はゼロ | 共有元を解放してよいという意味にはならない |
| 代入 | Stock と Lifetime.roots が、選択された環境からの到達性と、代入のある成分を経由する Via の存在を同値にする | 使用量だけでは、どの箱が捕捉やフィールドを通して生きるか決まらない |
| 順序 | Schedule.invariant は同一環境の引数の並べ替えを、OwnedOrder は権利の分配を扱う。Weave.fromTyping は独立した局所ストアの交互実行を扱う | 任意の束縛を越える移動は含まない |
| 共通入力 | SharedHeap.typed は共通の入力と各計算の差分を使う。detachIff は共通入力の一行を外した後も Running が成立する必要十分条件 | 各差分の新番地は局所的。結果を一つのヒープに合流する証明は別途必要 |
| 物理的返却 | Live.releaseIff が残る状態の安全を、Uniqueness.freeOne が世代の更新と権利の消滅を保証する | 帳簿が正しくても読み手が残れば返却できない |
| 導入・消去 | CommonIntro の paid_width、Machine.build_step、build_use が幅と二命令の結果を決める | 通常の二命令では導入した行が残る |

## 所有権の方式を選ぶ基準

証明の共通部分は「どの権利が消えたか」「誰がまだ読めるか」「どの番地を更新するか」の三つに分ける。使用量の導出を再利用できる範囲と、具体的な代入値が必要な範囲を混ぜない。

| 残すもの | この経路で得られる保証 | 実行上の制約 |
|---|---|---|
| [Conserve](Conserve.lean)・[Partition](Partition.lean) | 代入に対する権利の保存と分割。reuse に新しい私有権を発行しない | 証明用の関数。解放番地の列を計算しない |
| [Live](Live.lean) | 到達可能な行の整合性。残る状態を壊さず一行を外せる条件 | 標準の retire は型宣言から専有と分かる elim を使う |
| [Transfer](Transfer.lean)・[RegionRun](RegionRun.lean) | 局所操作と spend の対応。RegionRun は各時点で私有行と保持中の権利の一致まで示す | 両者は共有印を使う。Transfer の比較実行は局所操作の後に区間も返す |
| [Boundary](Boundary.lean)・[ContextRun](ContextRun.lean)・[DependencyRun](DependencyRun.lean) | 文脈の上端、さらに依存の下端を利用した一括返却 | runRegions は共有印を使わず、確保時期に基づく区間内の穴を残し得る |
| [SharedRun](SharedRun.lean)・[SharedHeap](SharedHeap.lean) | 共通入力、局所差分、交互実行の途中での返却と再開 | 共通入力と各計算で新たに作る番地を区別する |
| [ContextPlace](ContextPlace.lean)・[PhysicalSub](PhysicalSub.lean) | 直後の消去に渡す外箱の省略、配置写像の下での物理的な読み出しと再利用 | 前者は局所計算。後者は許容される配置と返却の列を前提とする |

### 既存の線形性から得られる共通の解放規則

1. 型検査と消去の対応から得た Paid と Stock に対し、Conserve.transfer と plusDue が引き渡す権利を分ける。reuseDue は追加の私有権が不要なことを示す。
2. Flow.balanceStep は Rule ごとに、消費済みの権利とスタックに残った権利の和を保存する。Live.permitHead は先頭の箱 i を解放すると決めたとき、i がそのステップの spend に含まれる証明を受け取る。Flow の到達性の性質と Live.releaseIff から返却後の安全性が従う。
3. Live.advanceCut はこの局所条件を満たす処理を評価の一ステップに接続する。Live.completeUsing、ContextRun.complete、Weave.liftPath が同じ証明を使う。後続の区間返却は Live.reclaimed で扱う。
4. 物理側では Owner.allocateAt と Owner.releaseAt が世代付きの権利を更新する。後者が要求するのは、削除後に存在する行が「削除対象以外の元の行」と一致すること。整列を使う Uniqueness.freeOne と、任意順の PhysicalSub.giveBack に共通する。読み手の不在は別に証明する。

### 比較用に残す三つの判定

| 判定 | 追加で使う情報 | Live.retire と等しくなる設定 |
|---|---|---|
| [Bare](Bare.lean) | 命令列から推定した共有可能な番号の上界 | 上界不明の none |
| [ShapeCut](ShapeCut.lean) | 命令列から判定した葉と構築の条件 | (false, false) |
| [PortCut](PortCut.lean) | 消去木から推定した関数と対の幅別の共有可能性 | 全欄 true |

各 fallback は設定を固定したときの Cut 関数そのものの等式。実行の成功を前提とせず、スタックやストアを任意に取れる。判定の精度が異なる場合まで同じ行を返すとは限らない。各方式には選択関数と spent の根拠を残し、選択後の処理を Live.headCut、正当性を Live.permitHead、結果と停止性を Live.successUsing と Live.terminatesUsing に集約した。標準の retire は命令を先に判定できる実装を維持し、retire_eq で共通規則と結ぶ。

### 直接導出の限界

共有行には私有の消費権がないので、spend に現れないことだけでは返却を決められない。例えば、同じ共有値を二つの捕捉が参照するとき、一方の使用が終わっても他方から読める。代入の経路を扱う Lifetime.roots と、全ての継続を扱う PhysicalSub.returnIff がここで必要になる。

今後の基準は、共有印なしの実行例には runRegions、私有行の精度の検証には runOwned、確保順から独立した配置には PhysicalSub を使うこと。[Absent.md](Absent.md) では、閉じた計算の私有権消費と実際の返却、共有された入力で文脈分割と代入が与える必要十分条件を示す。具体的な返却候補の自動選択は引き続き別の課題になる。

## 比較の基準

DependencyRun の runRegions は共有印を使わず、確保時期の区間で保守的に残す。twiceCapture では 3 番の箱が余る。EarlyDrop は独立な構築の前に drop を移せる条件を示す。これだけでは自動的な命令選択にはならない。

優先する順序は、直後の消去へ渡せる値は箱にせず、残す結果だけ配置し、既存の箱を使う場合に全ての読み手と所有権を確認すること。証明中の履歴や帳簿を実行時に走査する方法は採らない。

## サイド側から合流した結果

[SharedHeap.md](SharedHeap.md) に交錯実行の詳細がある。SharedHeap.fromPaid は PaidArgs、代入後の各項の Checked、Stock からジョブ列を取り出す。typed は共通のブロック表を構成し、分割前の権利と各グループおよび呼び出し元の残余の Join、私有の分離、各実行と結果を与える。前提には環境の整合性、Flow の法則と収支、グループの被覆と並べ替えがある。

readable は共通入力の番地を共有し、新規番地をグループ別に区別した lookup の正しさを示す。interrupt は私有の入力について、途中で一つのグループから見えなくなった時に、実際に返却して残りの実行を再開できる条件を示す。呼び出し元については protectedCaller の前提も確認する。SharedHeapTests には 4 ステップずつの二つの実行の全 70 通りと、削除して再開できる行・できない行の比較がある。

## 1. 文脈の分割を越える返却条件

[ContextPlace.lean](ContextPlace.lean) の mask と cut はグループの**開始時**を扱う。入力の選択は Schedule.split の論理和と invariant だけで分割前に戻せる。元のジョブ列を J、共通入力の既存行を p とする。各グループが Running を満たし、呼び出し元の Live.Sound と全体の Owner.Tracks が成り立つとき、次の二つは同値になる。

* p の返却後も Running と呼び出し元の Live.Sound が成立し、返却した帳簿がストアに一致する。
* J の readSet に選ばれた代入成分から p までの Via が一つもなく、呼び出し元からも p が見えない。

グループ数、順序、p が過去に共有されたかどうかは右辺に現れない。Via は実際の代入値とフィールド経路を含む。従ってマスクだけから番地を決めたことにはならない。途中で共有行を外す場合、各時点の残りの状態について detachIff の条件を別途示す必要がある。

## 2. 結果の配置と一時領域

deliver は引数列と残りのスタックを受け取り、次の一命令だけを見る。正しい導入幅を前提とし、通常の消去との比較には対応する Model.Use を要求する。

* direct は関数適用（引数の消去を含む）、対の分解、データの分岐で openRow を直接使う。通常の二命令とスタックと続きが一致し、Arena に行を足さない。sameRoots と sameLife により、どのストアでも元の入力と消去後の状態の Live.Sound が同値になる。中間の外箱だけを省ける。
* destination は指定した空き番地に一行を置く。元の全行の番地はそのまま、新しい論理番号だけを指定番地へ写すと、通常の push と読み出しが一致する。allocValid により他の番地の権利と世代も変わらない。
* recycle は入力と残りのスタックから到達不能な既存行を返却して使う。世代 g の権利は g+1 に交代する。この局所規則を他の計算と合成するには、他の読み手も除外し、差分の番地と衝突しないことが必要になる。

[PlaceTests.lean](PlaceTests.lean) には、使用中の番地でも直接消去できる例、通常配置では拒否する例、幅不足、2 番を残して 1 番を再利用する例がある。ここでの確保数は Arena の行数を指す。Lean のリストやフレームの確保は含めない。

## 物理番地との接続

[PhysicalSub.md](PhysicalSub.md) では各計算の論理番号を物理番地へ写し、スタックと行のフィールドの両方に同じ写像を適用する。returnIff は Safe を保つ返却と全計算からの到達不能性を結び、reuseNow は指定した番地を返却して次の構築に利用できる条件を示す。Fused.normalOfCompute が runOwned、runRegions、PhysicalSub.checkedLane の正規形を共通の出力に結ぶ。

plan の存在証明は常に新しい番地を選べることを使う。解放と再利用を含む列の自動選択、deliver の標準実行への組み込み、有限容量の保証は含まない。
