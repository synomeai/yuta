# 一つの検査から正規化と命令生成を導く

研究基準 9b559551 のカーネルと ExecutionCommon が対象。
`JointResult` を import し、穴のないモジュールで一度だけ `Fused.compile d x a` を呼ぶ。
成功した出力を `o` とすると、次の情報を使える。

| 射影 | 内容 |
|---|---|
| `o.inferred` と `o.usage` | 推論型と名前の展開前の使用量 |
| `o.program` | 入口とブロック表を含む Memory.Program |
| `o.order ()` | 展開した入口に対する M1.Direct の一層分の要求と継続 |
| `o.compute n` | 深さ n の正規化。上限不足の場合も computeAt に一致 |
| `o.normalize ()` | 強正規化性を利用する上限なしの正規化 |
| `o.run d n` | 同じ d で生成済み Program を n 命令まで Arena で実行 |

## 型検査で得た式を共有する

`WalkWith.walkBoth` は名前を展開した式を含む `Good` と、出力を作る関数を返す。
`SourceResult.eq` がこの式と仕様上の入口の一致を保証する。
`compileFor alg` は `compileRuntime alg` と同じ検査を使い、実行用の出力と一緒に
展開した式を返す。実行用の出力が一致することは `runtime_projection` で証明した。
論理計算だけなら `compileKernel` が追加の出力を `Unit` にする。

深さ付き計算は `UK2.computeAt`、正規化は `M1.Total.nf`、要求順は
`M1.Direct.body` を呼ぶ。三つの一致は `Certified.source` から従う。
直接のラムダ適用は従来の `atRedex` で展開するため、順序は
`Generate.Entry d x` に対して述べる。`Fused.Order.atContext` は任意の
変数番号の付け替えと値環境で共通規則の一層と要求順が一致することを示す。

## 保持する情報と評価順は別の選択

| 展開後の項 | Kernel の要求順 | Machine の生成順 |
|---|---|---|
| f x | f、x、呼び出し | 生きた x、f、app |
| pack S x y | S、x、y | 生きた成分を右から積み、pack |
| split | 対の値を得てから束縛を開く | 対、split、本体、後始末 |
| intro | 引数を左から | 生きた引数を右から |
| elim | 対象を評価してタグで分岐 | 捕捉値、対象、分岐命令。枝は別ブロック |

pairPlan と appPlan は Kernel の要求を、pairCode と appCode は両オペランドを
残す場合の Frag の生成順とブロック表の受け渡しを示す。一般の場合は Program
全体の等式を使う。例えばタグ 0 と 1 の対では、両成分を残しても Machine は
1、0 の順に確保し、結果に格納するポインタは番地 1、0 の順になる。
同じ保持条件から唯一の評価順が得られるという前提は置けない。

## 保証と範囲

- Fused.projections は従来の生成器、上限の有無それぞれの正規化器、所有権付き実行器との一致を示す。
- Fused.eventual は十分な深さで正規形が得られ、十分な命令数で実行が安定することを示す。両上限の単位は異なる。
- Fused.joint は成功した実行結果を表す項 w について、展開した入力から w を経て
  出力自身の normalize が返す正規形へ簡約できることを示す。Spends、Paid、Origins、
  所有権保存、実ストアに対する Live.Sound は既存の CommonStep.evaluated から得る。

型検査中の型注釈の処理、既存の正規化、使用量計算、生成した断片の配置は残る。
同時生成した出力を保持する間は、展開した式も残る。
速度やメモリ量の改善、両経路の一歩ごとの一致、通常の CLI への導入は対象外。

## 検証

準備済みのカーネルを指定して `sh research/ExecutionCommon/check-common-step.sh /path/to/kernel`
を実行する。JointTests の 13 個の #guard は六モード、依存対、閉包、再帰、共有、
複数の深さでの成功と上限不足、モジュールキャッシュ、順序の違い、不正な入力を含む。
`check-direct.sh` では従来の生成 C の依存検査も行う。
