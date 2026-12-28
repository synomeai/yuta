# Yuta

[English](README.md) · [実例](Examples/README.md) · [証明の範囲](docs/theory.md) · [Apache 2.0](LICENSE)

**バグのない世界を作ろう。**

Yuta は、プログラムの動作や計算量、メモリの使い方が仕様を満たすことを証明できるプログラミング言語です。

- **依存型** — 仕様を型で表し、プログラムと数学的証明を同じ言語で書けます。
- **線形型** — メモリなどの資源をちょうど 1 回使うように指定し、コンパイル時に検査できます。
- **参照透過性（研究中）** — 式をその値で置き換えても、プログラムの意味が変わらない性質です。計算結果を共有できる条件を [Lean 4 で証明しています](research/SharedEvaluation.lean)。言語全体での証明は進行中です。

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

[サンプル一覧](Examples/README.md) · [言語ガイド](docs/language.md) · [論理核の証明](Yuta/Kernel/README.md) · [文書一覧](docs/index.md)
