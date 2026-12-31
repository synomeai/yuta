# 型検査と命令生成を一回の本体検査にまとめる

`Fused.compile d x a` は従来と同じ入力を取り、成功時に以下をまとめて返す。

- `inferred` は本体から推論した型。指定型を展開したものと `Join` で一致する。
- `usage.den i` は展開前の名前 i に対する使用量。論理側と実行側の両方を持つ。モジュール変数を参照する式では、その本体に展開すると名前が消えても使用量は残る。個々の物理番地の参照数とは異なる。
- `program` は `Direct.compile` と同じ入口と全ブロックを持つ `Memory.Program`。
- `order`、`compute`、`normalize` は検査済みの式を使う論理計算。詳細は [Joint.md](Joint.md) を参照。

## 出力の選択

`Fused.compile` は `compileFor Algebra.machine` の専用入口。
`compileFor Algebra.structured` なら引数の構造を残し、`Algebra.product` なら
同じ本体検査から二つの出力を作る。各方式の仕様は [DerivationIR.md](DerivationIR.md) を参照。
キャッシュを使う場合は `prepareFor` と `emitWith` の解釈を揃える。

### どの段階で解釈を選ぶか

| 必要な結果 | 入口 | 型検査で作るもの |
|---|---|---|
| 論理計算だけ | `compileKernel` | 展開済みの `Expr`。追加出力は `Unit` |
| 実行用の出力だけ | `compileRuntime alg` | `Fused.runtime alg` の断片 |
| 両方 | `compileFor alg` | 実行用の断片と検査済みの式 |

消去前の型や添字を使う出力は [Walk.lean](../../Yuta/Kernel/Walk.lean) の `WalkWith.Target` で指定する。
消去後の演算だけで定まる出力は [Emission.lean](Emission.lean) の `Algebra` を実装する。
本体の構文再帰は `OneContext.WalkWith.walkBoth` が担う。構造付き出力と `ResourceAlgebra.backend` では、検査後に分割の深さを選べる。

[Direct.lean](Direct.lean) の通常入口と [PaidCode.lean](PaidCode.lean) は
`compileRuntime` を共有する。`Returning.compile` の深さ 0 も同じ経路を使う。
簡約後の式や並べ替えた仕事の引数列には、元の名前付き入力に対する導出をそのまま使えない。
そのため `Direct.compileAt` と `Direct.emit` は残している。

## 一回の範囲

従来は `Kernel.accepts` の後に展開した式を `Direct.emit` で歩き、適用や分解では `Generate.answer` が型を調べ直した。今回は `WalkWith.walkBoth` が元の名前を持つ本体を検査し、既存の `Good` と変数番号に応じて断片を生成する関数を一緒に返す。適用では関数側の推論結果を、分解では `opens` の結果を利用する。使用量は既存の `Good.use true` の結果を予算検査と出力で共有する。

ラムダ直適用ではカーネルの `Scope.put` に合わせて引数のコードを環境に登録する。別の束縛の内側で使われると変数番号がずれる。そこで `Code.correct` を型を保つ任意の変数番号の付け替えについて示し、`Code.weaken` で新しい束縛を越える。型や使用量の情報から再び構文木を復元する必要はない。

既存のカーネルは定義の型を保持するがコードを保存しない。`Fused.init` は穴のないモジュールの各定義を一度処理する。複数の式を扱う場合はこの結果を保持し、`Fused.compileWith` に渡す。`Fused.compile` は呼び出すたびに初期化する。指定型の検査、型注釈の検査、正規化、遅延した使用量の計算、断片から命令列を出す処理は残る。関数適用と対では型の正規化結果を使用量判定と出力生成で共有する。全処理の一走査や高速化を証明したわけではない。

## 証明と検査

- `runtime_eq` は任意の出力先について、失敗を含めて従来の消去木を解釈した結果と一致することを示す。木はこの等式の仕様側にだけ現れる。
- `ValidFor.paid` は既存の `TermOK` に `Built.safe` と `erasePaid` を適用する。展開後の使用量を満たす同じ木が出力を説明する。`preparedProgram` はこの木を所有権保存と実行結果の証明に渡す。実行時に木を作り直す必要はない。
- `Fused.compile_eq` と `Fused.cached_eq` の比較定理を使う場合は `Direct` を import する。`Fused` 自体は旧実装を import しない。機械命令に特化した旧 `Fused.spec` は `Fused.specFor .machine` で得られる。

- `certified` は推論型の型付けと指定型との変換可能性、使用量を含む `TermOK`、直接消去との一致を保証する。`usage_unique` は任意の有効な `Admit` と使用量が等しいことを示す。
- `cached_eq` と `compile_eq` はプログラムへの射影が失敗を含めて直接生成と同じことを示す。`Direct.compile_eq` で従来の Tree 経由にもつながる。`safe` と `Fused.Tests.arena` は既存の正当性定理を移す。
- `sh research/ExecutionCommon/check-direct.sh /path/to/9b559551` で検証する。生成 C のシンボル検査は二重検査の再混入を検出する補助で、計算量の形式証明ではない。

対象は研究用の簡約前の入口。既存 CLI、簡約器 Residual、LLVM、Wasm は変更していない。

## 所有権保存と領域返却

[FusedConserve.lean](FusedConserve.lean) を import して `Fused.execute d x a fuel` を呼ぶと、統合検査の出力を既存の `Pop.evaluateWith (Live.retire d.fams.sig)` に渡す。複数の入口を実行する場合は `Fused.init` の結果を共有し、`Fused.evaluate d (Fused.compileWith d cache x a) fuel` を使える。

- `agreement` と `cached_agreement` は全てのステップ上限で [Conserve](Conserve.md) と同じ結果を保証する。比較対象には Store も含む。
- `conserved` は展開前の名前に対する使用量の証明と、展開後のプログラムの所有権保存を接続する。二つの使用量の添字を混同しない。
- `success` と `terminates` は結果の読み出し、領域返却の権利、Kernel Compute との共通正規形、受理条件との対応を引き継ぐ。

解放方針も Conserve と同じで、app と split による個別返却を一般化していない。検証は上記の check-direct.sh に含む。
