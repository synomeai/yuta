# 旧核から UK への移行の調査

検査の核を UK に一本化するとき、何が旧核(`YutaCore` と `YutaCheck`)に頼っているか、UK に何が足りないか、どの順で移すかを調べた。2026-12-25 の `main` のコードと import の関係を読んだ結果で、**移行の作業はまだ始めていない**。

核ごとに示されている定理は [理論の地図](theory.md) にある。

## 結論

**UK を使うコマンドも、先に旧核の検査を通っている。** `yuta verify`、`exchange`、`induct` は、`.yuta` を読む段階で `YutaLang.Rows` を使う。Rows は各定義を `YutaCheck.certify` で検査し、`YutaRun.emit` で実行コードを作る。UK の検査はその後に加わる。

したがって、コマンドを一つずつ切り替えても旧核は外せない。**Rows を「構文を読む部分」と「旧核で検査する部分」に分け、構文から直接 UK2 の項を作ることが最初の山になる。**

## 旧核に頼っている経路

| 経路 | 今の流れ | UK の検査 |
|---|---|---|
| `verify`(法則)、`replay` | Rows で旧核の検査、`UK35.Bridge` で UK2 に変換して再検査。`verify` の実行は UK4、`replay` の実行は旧核側の `Rows.invoke` | あり |
| `verify`(モデル)、`exchange`、`induct` | 上と同じ変換のほか、`ModelInput` と `InductionTerm` を通る。`InductionTerm` は `YutaKernel.check` を直接呼ぶ | あり |
| `compare` | `replay` と同じ検査を、新旧の組み合わせごとに行う | あり |
| `local` | `YutaLang.Laws` で部品を検査し、`Rows` の接続で合成する。UK のモジュールは読み込むが、検査には使わない | なし |
| `goals`、`draft`、`compose` | `YutaLang.Laws` と `Goals` まで。UK を読み込まない | なし |
| `run`、`check` に `--impl` を付ける場合 | `YutaLang.Laws.processImpl` | なし |
| `.yutap` のプロジェクトと `build` | `YutaRun.Project`。部品の接続に `YutaLink` を使う | なし |
| `run`、`check` の単独ファイル | Rows と `YutaLang.Thread`。それ以外の古い形式は K10 と K7 | なし |
| `yuta-gen` | 生成した部品を `YutaLang.Laws` などで検査する。候補を探す `Discover` だけは `replay` と同じ検査を使う | 一部 |
| 以前の世代のコマンド(`yuta4` など) | 旧核か、それより前の試作核 | なし |

`yuta` コマンドが読み込むモジュールは、`YutaCore` が18、`YutaCheck` が6、`YutaLink` が6、`YutaRun` が13、`YutaLang` が23、UK が67、K2・K7・K10 が合わせて16である。

## UK 自身が使っている旧核の部品

UK も `YutaCore` を import しているので、旧核のフォルダはそのままでは消せない。依存の中身は四種類に分かれる。

| 種類 | 使う側 | 扱い |
|---|---|---|
| 使用量の代数(`Q`、`D`、`Mode`、`Calls`、`Fits`、行列) | `UK2/Syntax`、`UK3/Linear`、`UK0/Elimination` | 残す。どちらの核にも属さない場所へ移す |
| 旧核の型付け(`Preservation`、`Bounds`) | `UK3/Typed`、`UK25/Flow` | 一部は旧核との比較、一部は行列の補題。補題だけ上の場所へ移し、比較は旧核と一緒に外す |
| VM の命令と値(`YutaRun.Code`、`Value`、`eval`) | `UK3/Machine`、`UK3/Dynamic` | 残せる。`YutaRun.Machine` は使用量の法則だけに頼っていて、検査器は読み込まない |
| 旧核で検査したデータの配置と部品の接続(`YutaRun.Direct`、`YutaLink`) | `UK4/Meaning`、`UK4/Increment`、`UK1/Foundation`。`UK0/Elimination` も `research/InductiveReview` を通じて読み込む | UK2 の宣言から作る配置に置き換える。古い模型との比較は切り離す |

`YutaCore/Usage.lean` が旧核の型付けまで import しているため、使用量の記号を使うだけの `UK2/Request` でも旧核の10モジュールを読み込む。

## UK に足りないもの

| 不足 | 影響する経路 |
|---|---|
| Rows を経由しない、構文から UK2 への変換 | すべて |
| 線形な欄と閉じた型引数以外を持つデータの変換 | 一般の型引数や、複数回使える欄を持つ `.yuta` |
| 専用の状態とスレッドの構文(B6.2) | `Thread` を通る `run`、`check`、`build` |
| 高階関数と、帰納型を直接受け取る入口のコード生成。UK4 が扱うのは一階の関数 | `run`、`build` |
| 部品の接続と永続データ(`YutaLink`、`YutaRun.Persistent` に当たるもの) | `.yutap`、`build` |
| 未完成の項の途中経過を返す入口 | `goals`、`draft` |
| 推論512段、型の比較96段という固定の上限 | 大きいプログラム |
| 変換の正しさの証明 | 保証の全体。移行の作業そのものは止めない |

変換と実行の制限の出典は [UK3.5 の統合](uk35-integration.md) と [UK4](uk4.md)。

## 移す順番の案

| 段 | 作業 | 終わったと言える条件 |
|---|---|---|
| 1 | 使用量の代数と、VM の命令・値を独立したモジュールに分ける | 比較用のファイルを除く UK が、旧核の型付けと検査器を import しない |
| 2 | Rows から構文と名前解決を切り出し、旧核を使わずに UK2 の項を作る変換を加える | 既存の例で、今の変換と同じ UK2 の項になる |
| 3 | `verify`、`replay`、`exchange`、`induct`、`compare` を新しい変換に切り替える | 既存の試験の受理、拒否、実行結果が変わらない。旧核だけが拒否していた例を洗い出す |
| 4 | `goals`、`draft`、`compose`、`local`、`--impl` を移す | 同じ試験が通る |
| 5 | 状態、スレッド、部品の接続、高階関数を UK4 に加え、`.yutap` と単独ファイルを移す | 同じ試験が通る |
| 6 | 生成器を移し、旧核と以前の世代のコマンドを外す | `YutaCore` と `YutaCheck` を import するファイルがない |

1 は意味を変えない整理なので、ほかの段を決める前でも進められる。2 と 3 で、`verify` 系の信頼する検査が一つになる。5 が最も大きく、UK に機能を足す作業になる。

**3 で注意すること。** 今は二つの核の両方を通った項だけが受理される。旧核を外すと、UK の検査の誤りを旧核が止めることはなくなる。UK の検査器は [型と使用量について正しいことが証明されている](theory.md#6-検査器の正しさ) が、変換は証明されていない。切り替える前に、変換結果が元の定義と対応することを確かめる検査を残すか、変換の正しさを証明する必要がある。
