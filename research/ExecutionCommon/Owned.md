# 一度の型検査から所有権付き実行へ

[JointResult](JointResult.lean) の出力を [RegionRun](RegionRun.lean) に直接渡す。
`Fused.executeOwned d x a fuel` は一度だけ `Fused.compile` を呼ぶ。
既に出力 `o` があれば、必要な入口は `o.runOwned fuel`。カーネルを引数に取らず、
`o.program` だけで評価できる。型検査、正規化、消去木の構築、命令列の事前走査はこの入口で行わない。

```lean
def Output.runOwned (o : Output) (fuel : Nat) :=
  RegionRun.evaluate o.program fuel
```

コンパイル済みの出力は繰り返し実行できる。実行ごとにストアと共有印は空から開始する。
モジュール環境を共有する場合も `compileWith` の出力を直接渡せる（`cachedOwned`）。

## 一つの導出で保証する範囲

[Owned.lean](Owned.lean) の `Fused.owned` は `CommonStep.checked` から一組の
使用量・消去木・型付きの箱の記録・論理履歴・所有権の関数・実行経路を取り出す。
この経路と保存則を `RegionRun.fromPath` に渡す。別の評価で得た履歴や権利を同一視する必要がない。
この補題は従来の `RegionRun.checked` から切り出して両経路で共用している。

- `Fused.jointOwned` は任意の燃料で成功した実行に `OwnedResult` を与える。
  展開した項の Spends と Paid、消去木と命令の一致、入力から結果を表す項を経て
  同じ出力の正規形へ至る簡約、箱の由来、実ストアの安全性、所有権保存が含まれる。
- その履歴と所有権の関数で `RegionRun.Run` が成立する。各命令境界で
  `Partition.Parts` が成り立ち、共有不可能な型の箱は現在のスタックから読める場合に限り存在する。
  元の名前に対する `o.usage` と展開後の使用量は別の文脈に属する。
- `Owned.sync` は従来の `o.run d` と新しい経路が任意の命令数で同じスタックと残りの命令を持つことを示す。
  成功時の値と燃料不足は一致する。消費済みの行の残り方は異なる。
  これは同じ命令列を実行する二つの Machine の比較。Kernel の再帰深さと Machine の命令数の一致は仮定しない。
- `owned_eq` は従来の `RegionRun.execute` の簡約深さ 0 と、失敗も含めて実ストアまで一致することを示す。
  `ownedTerminates` は十分な燃料での成功条件を与える。簡約深さが正の最適化経路は引き続き別に使える。

## 評価順と物理的な権利

[OwnedOrder.lean](OwnedOrder.lean) は [Schedule.lean](Schedule.lean) の
`independent` と `wiring` を使用する。共通の代入環境で評価可能な引数群が対象。

1. 許容された順序を二群に分ける。先行群が消費したスロットで後続群の使用量が 1 なら、
   両側が読むので元のモードは reuse である。従って後続群に渡す権利は元の環境で計算しても変わらない。
2. `scheduled` は元の環境から得た左右の権利を同じ世代付き台帳上の排他的な分割にする。
   左右の順序を逆にしても同じ権利が各群に渡る。
3. `restore` は、出力の並べ替えが呼び出し元のスタックを残したまま同じストアで安全であり、
   その時点の所有権を一つも変えないことを示す。

異なる順序で新規確保した箱が同じ番地を取るという主張は含まない。
任意の式の並べ替えやスケジューラの導入も行っていない。

## 検証

`sh research/ExecutionCommon/check.sh /path/to/yuta-9b559551` で証明、
[OwnedTests.lean](OwnedTests.lean) と生成 C の依存検査を実行する。
同じ出力を使った oneCall では、従来の run は行 5, 4, 3, 2, 0 を残し、
runOwned は 5, 4, 2 を残す。どちらも総確保数は 6、結果は番地 5 の対で、子は 4 と 2。
この削減は従来の RegionRun の解放規則による。統合による速度やピークメモリの改善は計測していない。

実行には Transfer の共有印を引き続き使う。GC、参照カウント、追加の事前解析は使わない。
共有箱の最終借用直後の解放、CLI への導入、ネイティブメモリの検証は対象外。
