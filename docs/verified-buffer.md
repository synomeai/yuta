# K11.H　バッファの仕様・実装・証明を yuta で書く

> この文書で使うコマンドや試験の一部は 2026-12-25 に外した。タグ `archive/old-commands` で動かせる。[外したコマンドと代わり](removed-commands.md)

[前の実験](buffer.md) で Lean に書いた「左への要求を作り、右を保持する」という条件を、今回は yuta の型 WriteLeft にした。二つの実装に同じ証明を適用し、値としてのバッファ更新と実行入口まで検査した。現行の論理核に等式・命題・バッファの専用規則を追加していない。

## 再現

リポジトリのルートで実行する。引数なしでは二実装の正例、八つの負例を検査する。二引数なら指定した実装と証明を、組み込みの仕様とモデルに対して検査する。

```sh
lake build verifyBuffer Hypotheses K10Tests K11Tests k11
lake exe verifyBuffer
lake exe verifyBuffer Examples/Environment/WriteLeft.yuta Examples/VerifiedBuffer/Proof.yuta
lake exe verifyBuffer Examples/Environment/WriteSplit.yuta Examples/VerifiedBuffer/Proof.yuta
```

両実装の出力は old=10 left=(99,11) right=(20,21)。末尾は任意の型 T の一つの値として扱う。実行例では識別用に数を渡す。直接版・分解版それぞれで、同じ値を含むケースと境界値を含む計四入力を確認した。

## 何を誰が書いたか

| 宣言 | 内容 |
|---|---|
| [Spec.yuta](../Examples/VerifiedBuffer/Spec.yuta) | Edit は呼出し型。WriteLeft(f) は返す要求と保持する引数を指定する |
| [WriteLeft.yuta](../Examples/Environment/WriteLeft.yuta)・[WriteSplit.yuta](../Examples/Environment/WriteSplit.yuta) | 直接版と対を分解する版。前回と同じソースを使用 |
| [Proof.yuta](../Examples/VerifiedBuffer/Proof.yuta) | correct は具体的な edit が WriteLeft を満たす証拠。両版で同じファイル |
| [Model.yuta](../Examples/VerifiedBuffer/Model.yuta)・[Replace.yuta](../Examples/VerifiedBuffer/Replace.yuta) | 非空バッファの型と、古い先頭も返す線形な更新実装 |
| [StateSpec.yuta](../Examples/VerifiedBuffer/StateSpec.yuta) | Preserves(f) は更新結果を古い先頭、新しい先頭、元の末尾、元の右全体で指定する |
| [Run.yuta](../Examples/VerifiedBuffer/Run.yuta) | 実行入口 runEdit。edit に具体的な更新実装を渡す |
| [Specialize.yuta](../Examples/VerifiedBuffer/Specialize.yuta)・[StateProof.yuta](../Examples/VerifiedBuffer/StateProof.yuta) | 任意の f に対して WriteLeft(f) から Preserves(f) を導き、最後に runEdit の結果まで照合する |
| VerifyBuffer.lean(`K11/VerifyBuffer.lean`) | 検査対象の固定、宣言の接続、検査器と VM の呼出し、回帰試験 |

## なぜ同じ証明で通るか

書込み関数を w、左を x、右を y、データを d とする。結果の対に関する任意の型族 P に対して、以下の型を要求する。ここでは型引数を省いた。

    WriteLeft(f) = ∀ w x y d P. P((w(x,d), y)) → P(f(w,x,y,d))

正しい実装では両辺が同じ項に簡約される。証明は左辺の証拠 h を一度だけ受け取り、そのまま返す。分解版の余分な対の構築と分解も簡約で消える。左右を取り違えると P の引数が一致しない。これは型族を通した性質の移送であり、任意の外部効果の等価性や完全な文脈同値を仮定しない。

specialize は任意の実装 f とその証拠 law を引数に取る。バッファを (old,tail) として具体化すると、要求する結果は次の形になる。

    ((old, (value, tail)), right)

old を返すのは、任意の線形な先頭値を勝手に捨てないため。元の値の破棄や実メモリの解放には別の契約が要る。preserves は実行する runEdit 自身を結論に含める。実装が正しくても呼出し側が左右を逆にすれば拒否される。

## 今回確認した失敗

| 変更 | 拒否箇所 |
|---|---|
| 線形のまま右に書く | K11 の型検査には通る。correct の型が不一致 |
| 古い先頭をそのまま残す | 更新実装の型検査には通る。specialize が不成立 |
| 実行入口で左右を逆転する | preserves が不成立 |
| 証明を Impl として渡す、証明目標を変える、省略、重複、不正な証明項 | 実験用の接続検査または既存の項検査で拒否 |

## 検証境界と残る課題

K11 の公開環境には実装本体がなく、既存のパーサもブロック種別を宣言に保存しない。そこで実験用の verifyBuffer は実装一件と証明一件を別入力にし、役割、宣言名、目標 WriteLeft(edit) を固定した。edit は単独で K11.compile に通し、同じ構文木を Zero の局所的な透明な定義環境で再検査する。証明を含まない環境で作った閉じた runEdit を証明側にも渡し、その項だけを K7 に射影する。証明の h は線形束縛で、実行時に証明が不要なのは入口から参照されないため。一般の Proof 消去規則は導入していない。

この方法はバッファ例に特化したドライバである。一般の k11 check に証明義務の充足判定を追加したわけではない。今回の測定ではネイティブ版でも一実装あたり検査と四入力の実行で約 3.7〜4.0 秒を要した。全展開を前提に大規模化する前に、共通証明を一度確認して結論だけを取り込む方式と比較する。

今回 yuta で検査したのは純粋な要求と値の更新である。前回のハンドル解決、世代管理、別名拒否、実ストアの分離、K7 での意味保存は独立した課題。新しい実行経路について K7 の結果は有限例で検査した。yuta の型付けから任意の K7 実行結果を保証する一般定理は未証明である。

[共通証明の共有実験](linker.md) で specialize を独立ファイルに分離した。専用経路は二ファイルを順に読み、比較対象として維持している。
