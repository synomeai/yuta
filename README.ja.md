# Yuta

[English](README.md) · [実例](Examples/README.md) · [証明の範囲](docs/theory.md) · [Apache 2.0](LICENSE)

**バグのない世界を作ろう。**

Yuta は、プログラムの動作や計算量、メモリの使い方が仕様を満たすことを証明できるプログラミング言語です。

- **依存型** — 仕様を型で表し、プログラムと数学的証明を同じ言語で書けます。
- **線形型** — メモリなどの資源をちょうど 1 回使うように指定し、コンパイル時に検査できます。
- **参照透過性** — 式をその値で置き換えても、プログラムの意味が変わらない性質です。核での置換と、[条件のもとでの](#参照透過性)ソースの置換を Lean 4 で証明しています。計算結果を共有できる条件も[証明しています](research/MeaningSharedEvaluation.lean)。

## Yuta で証明した性質

| 分野 | リンク先の仕様とモデルで証明したこと |
|---|---|
| [メモリリークの防止](Examples/Allocator/Client.yuta) | 入れ子の確保処理がすべて終わると、空き領域を含むメモリマップが元に戻る。 |
| [メモリの分離](Examples/Allocator/Laws.yuta) | あるブロックに書き込んでも、別の使用中のブロックから読み出す値は変わらない。 |
| [メモリ使用量](Examples/CopyCost.yuta) | n ビットのコピーに使う出力領域はちょうど n セルになる。 |
| [計算量](Examples/CopyCost.yuta) | n ビットのコピーに必要な読み書きは合計 2n 回になる。 |
| [正当性](Examples/CopyCost.yuta) | どんなビット列をコピーしても、出力は入力と一致する。 |
| [後方互換性](Examples/Compatibility.yuta) | 旧版が書き出したすべてのメッセージを、新版が元の内容に復元できる。 |
| [データ移行](Examples/Queue/Move.yuta) | キューを別の実装に移しても順序が保たれ、同じ要素を追加した後も新旧の内容が一致する。 |
| [コマンドの認可](Examples/SignedCommand.yuta) | 検証を通った署名が本物で、署名者が許可された命令だけに署名するなら、受信側は許可された命令だけを受理する。 |

コピーの例で数えるのは出力セルと読み書きの回数です。実機のピークメモリや実行時間は対象外です。

## 今後の応用例

以下は今後の検証目標です。

| 分野 | 証明したい性質 |
|---|---|
| メモリ安全性 | 解放済みの領域を古い参照から読み書きできない。 |
| 並行処理 | 許されたどの実行順序でもデッドロックが起きない。 |
| 障害復旧 | 書き込み中に電源が落ちても、最後に確定した状態を復元できる。 |
| リファクタリング | 仕様で許されたすべての入力で、変更前後の出力が一致する。 |
| AI によるコード生成 | AI が生成した実装が、事前に定めた正しさとメモリ使用量の条件を満たす。 |

## 仕様・実装・証明の分離

仕様（`Spec`）を固定したまま、実装（`Impl`）ごとに証明（`Proof`）を書けます。[ファイル形式の更新](Examples/Format) では、2 通りの実装がともにヘッダーを V1 から V2 に更新し、後続のデータをそのまま保つことを検証しています。

## 参照透過性

たとえば、`id` が恒等関数なら、`let x = id(A); f(x)` の右辺を `A` に置き換えても結果は変わりません。Yuta では、こうした置換の根拠を核の簡約で表します。

**二つの項が同じ項まで簡約できるなら、同じ本文にそれぞれを代入した結果も、同じ項まで簡約できます。** 変数が結果の型に現れる場合も同様です。核の [`joinOpen`](Yuta/Kernel/OneContext/Conversion.lean) から導けます。

ソース記法についても、閉じた世界での読み取りや名前の束縛に関する条件のもと、次の二つを Lean で証明しています。

- `acceptedSubstitution` は、同じ型の二式を `let` に入れたとき、核での簡約の一致が本文と結果型に引き継がれることを示します。
- `acceptedInline` は、変数の参照先を保って `let` の束縛を取り除けるとき、変換前後の式に同じ核の項と型を与えられることを示します。

任意の書き換え後に型推論や使用量の検査が再び通ることまでは保証しません。[証明の前提と範囲](Yuta/Surface/Transparency/README.md) · [Lean の定理](Yuta/Surface/Transparency/Substitution/Accepted.lean)

`yuta run` は入力を検査した後、呼び出しを一度だけ評価します。すべての宣言に本体があれば実行機械を使い、未定義の宣言が残る場合は核で正規化します。表示には検査済みの戻り型と計算結果を使います。エラーの診断でも同じ呼び出しを再実行しません。

ソースを直接評価して核と比較する[独立した評価器](Tests/SourceProof/Meaning.lean)はテスト専用です。

## インストールと動作確認

Yuta は研究開発版です。[elan](https://github.com/leanprover/elan) をインストールして、次のコマンドを実行します。

```sh
git clone https://github.com/synomeai/yuta.git
cd yuta
lake build -q
.lake/build/bin/yuta Examples/CopyCost.yuta
# checked
```

検査したプログラムから実行ファイルを作る方法は、[`yuta build`](docs/surface/build.md)（WebAssembly、試験中）を見てください。

証明を検査し、言語の試験を走らせる手順です。

```sh
lake build Yuta               # 核と処理系の証明を全部検査する
sh Tests/Transparency/run.sh  # 参照透過性の証明、公理依存、実行例を検査する
lake build yuta Tests source-meaning one-link one-parser round-trip host qualified arithmetic-forms compiled yuta-wasm
python3 Tests/run.py          # 言語の試験
```

[サンプル一覧](Examples/README.md) · [言語ガイド](docs/language.md) · [論理核の証明](Yuta/Kernel/README.md) · [文書一覧](docs/index.md)
