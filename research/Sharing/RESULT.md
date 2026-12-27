| 例 | 改善の有無 | 根拠 |
|---|---|---|
| Slow/tree | 接続中 | main は16段を受理。40段は RSS 上限に到達 |
| Slow/head | もともと完了 | main も40段を受理 |
| show | 接続中 | main で a1 は受理、a2 は RSS 上限に到達 |
| Copy/Limits | 測定準備中 | Word、Bytes、Work と合わせる |
| Growth | 共有だけでは解消しない | 左右で異なる履歴を作り、異なる節点が指数的に増える |

| 入力 | main CPU 秒（予備測定） | 最大 RSS（MiB） | 変更後 |
|---|---:|---:|---:|
| tree 16 | 1.336 | 105.3 | — |
| tree 40 | 上限 | 1530 | — |
| a1 | 4.192 | 219.7 | — |
| a2 | 上限 | 1533 | — |

## 実装

main 3636a847 が基準。最初の段階で UK2.Shared.normal_eq を証明した。
同じ上限で元の computeAt とエラーを含めて一致する。評価には既存の
Val.evalLayer、読み戻しには Val.readLayer を使う。共有の存在証明を実行に
使う必要はない。Lean の shareCommon' が同じ形をまとめる。評価と読み戻しの
作業表でも、アドレスは候補を引くためだけに使う。候補のキーの等しさを
検証し、保存した答えが元の関数の値である等式を移送する。表の内容を観測
できないように Quot で包む。使用量は出現ごとに数える。

## 測定

/usr/bin/time -l は sysctl kern.clockrate が Operation not permitted。
Darwin の wait4 で各子の user + system と最大 RSS を取得する。予備測定は
1回。RSS の監視は10 ms 間隔、1.6 GB で打ち切る。上限は拒否に数えない。
