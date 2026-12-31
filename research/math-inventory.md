# 数学的成果の棚卸しと統合条件

比較した版は GitHub main の b2bb5923 と手元の 0a66d0bd。後者は 443b2eeb を基点とする研究スナップショットで、JointFuse と JointSeal を含む。以下のファイル名は統合後を基本とし、「手元」の行は研究スナップショットを指す。

## 数えたもの

| Lean ファイル | main | 手元 |
|---|---:|---:|
| 全体 | 1123 | 956 |
| 同一パスかつ同一内容 | 297 | 297 |
| 別パスに同一内容あり | 48 | 47 |
| 同一パスで異なる内容、かつ別パスにも一致なし | 175 | 175 |
| 同一パスも同一内容もなし | 603 | 437 |
| うち AutoRegion 全体（全区分） | 39 | 51 |
| うち ExecutionCommon 全体（全区分） | 141 | 164 |

両コミットがあるリポジトリで `python3 research/math_inventory.py b2bb5923 0a66d0bd /tmp/inventory` を実行する。
files.tsv は Git blob の完全一致だけを比較する。同じ内容が複数の場所にあるため移動候補は一対一とは限らない。
declarations.tsv は Lean ソースの宣言位置を探す索引。名前はソースの表記で、名前空間の解決、マクロ生成、局所宣言の識別、定理の同値判定を行わない。example と #guard を自動で反例と数えない。対象は両コミットの全 .lean で、未適用のパッチや他ブランチは含めない。

## どの結論を維持するか

| 数学的責務 | 根拠と扱い |
|---|---|
| 依存代入と使用量 | main の Yuta.Admission.TermOK と Bounds から IssuedMemory.substituted が型、支払い、上界、予算を得る。HeapContext.substitute はこれを再証明せず、同じ番地と権限のまま需要を縮める。実行前後の値の等しさはこの定理の結論に含まれない。 |
| 文脈の縮小と順序 | OneContext の Strengthening にある TermOK.select と CheckedTerm.strengthen、Reorder の TermOK.exchange を維持。物理番地に順序を課さないことと、任意の評価順を許せることは別の命題。 |
| 再検査 | main の Surface/Recheck の recheck_eq は再検査の結果を比較する。履歴の無効化には invalidate がある。手元の導出射影を加えてもこの比較が成立する必要がある。 |
| 型付けの実行可能な射影 | 手元の OneContext/Walk と Projection、Surface/Direct。Issued の output.build が実行関数を選べる。TermOK への射影だけでこの構成情報を復元できるとは仮定しない。 |
| 評価と実行 | main の Surface/Runs と HeapSemantics.simulateEvaluation は Code の評価と番地上の実行を対応させる。手元の JointFunction の DirectFn.agrees、preservation、memory は関数表を使う実行の正当性を保証する。Code は参照意味論としても使われる。 |
| 物理メモリ | Ownership の Trace と Valid は権限の遷移を扱う。Transition.keep は世代が変わらない箱とその子を保つ。Transition.trans が合成、Transition.frame が呼び出し側の具体的な値の保存を担う。 |
| 代入の物理的実現 | HeapContext は Frame、Permits、Last、RepOn、Layout、Backed を束ねる。empty は使用なしの条件で空ヒープを構成する。任意の外部ヒープの整合性は型だけから出ない。 |
| 個別再利用 | HeapContext.reuse は消費対象、番地、結果の意味と箱の表現、子の共有条件から新しい世代と残余文脈を得る。swap は子の条件を Layout から導く。結果の Holds は引数。実際の項が交換を行うことを自動判定する定理ではない。 |
| 共有と領域返却 | RegionPlacement の Region.issuedClosure と Region.release、RegionRelease の releaseSplit と Released.refill。閉包条件を満たす領域の返却と、末尾を縮める Result の容量境界は両方残す。 |
| 分岐と戻り値 | 手元の JointBranch の issuedBranch_iff と storedBranch_iff、JointLayout の issuedTransfer と Transition.closeReturn を移植対象とする。分岐ごとの権限を一律の戻り値モードに潰さない。 |
| 別の実行対象 | main の Surface/WasmMemory と Tests/WasmMemory* の検証は維持する。Lean 内の物理ヒープの定理だけで Wasm や C の安全性までは主張しない。 |

## 反例が禁止する簡略化

- exclusiveAliasImpossible は、物理的に排他的な先頭と、同じ番地のもう一つの使用中の根が共存できないことを示す。名前の線形性だけで排他権を与えない。
- 手元の JointTests の noExactDecision は二つの実行の Grant を一つの固定 Bool で正確に分類できない例。保守的な権限選択まで否定しない。
- 手元の JointFuse の no_uniform_slot と JointSeal の no_fixed_label では、生存環境と関数表の長さが異なる。それぞれ命令と関数ラベルを文脈から独立な定数にできない。
- 手元の JointTotal.notTotal は閉じたヒープと範囲内のポインタだけでは任意の Code の停止を保証できない例。検査済み項の停止証明を残す。

## 今回の統合と残る境界

旧 JointRuns、JointOwnership、JointUse、JointRelease、JointShared、JointTests は順に HeapSimulation、OwnershipTrace、DemandLayout、RegionRelease、RegionPlacement、HeapSemanticsTests へ移した。名前空間は AutoRegion.HeapSemantics。ExecutionCommon の JointTests は別のテストなので維持した。

通常評価は closed → Result.transition → closedMemory、上書きは Transition.recycled → HeapContext.reuse → HeapContext.swap を通る。両経路の共通結論が Transition である。需要縮小の補題 demandWithin を Fits、RepOn、HeapContext で共有した。証明上の世代は実行時の Box に入らない。

統合先の検査は `sh research/AutoRegion/check-heap.sh`。手元では `sh research/AutoRegion/check-start.sh` が直接実行と生成 C の検査を担う。手元の全経路はまだ main へ移植していない。手元では DirectFn.Seal.success が検査成功を同一の Issued、実行結果の一致、Certified に結び付けている。現在は [Closure.success と Safe.memory](../Yuta/Ownership/JointClosure.lean) が検査済みの導出、閉包実行、空ヒープからの遷移と権利の分割を結び付ける。関数番号の解釈は物理実行から削除した。
