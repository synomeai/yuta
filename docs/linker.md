# K11　証明済みの宣言を共有して実装を交換する

> この文書で使うファイルやコマンドの一部は、旧核と一緒に 2026-12-25 に外した。タグ `archive/old-kernel` で読める。[外したものと失われた機能](removed-commands.md)

> この文書で使うコマンドや試験の一部は 2026-12-25 に外した。タグ `archive/old-commands` で動かせる。[外したコマンドと代わり](removed-commands.md)

[バッファ専用の試験](verified-buffer.md) から、入口と証明義務を指定する処理を [Linker.lean](../K11/Linker.lean) に切り出した。利用者が検査前に選んだ仕様を固定する。差し替え側が「別の実装に対する証明」や「弱い仕様」を用意しても要求を満たしたことにはならない。

## 実行方法

リポジトリ直下で以下を実行する。k11 link は検査とコードの生成までを行う。CLI から実行やファイル出力はしない。

```sh
lake build k11 verifyBuffer Hypotheses K10Tests K11Tests
lake exe k11 link keep Same:keep --base Examples/Link/Identity.yuta --candidate Examples/Link/Return.yuta
lake exe k11 link runEdit WriteLeft:edit LeftState:runEdit \
  --base Examples/VerifiedBuffer/Spec.yuta Examples/VerifiedBuffer/Model.yuta \
  Examples/VerifiedBuffer/Replace.yuta Examples/VerifiedBuffer/StateSpec.yuta \
  Examples/Link/Entry.yuta Examples/VerifiedBuffer/Specialize.yuta \
  --candidate Examples/Environment/WriteLeft.yuta Examples/VerifiedBuffer/Proof.yuta \
  Examples/VerifiedBuffer/Run.yuta Examples/Link/Finish.yuta
lake exe verifyBuffer --compare
```

直接版を分解版に交換するには WriteLeft.yuta の箇所だけ WriteSplit.yuta に変える。比較コマンドは両方を実際に K7 で動かす。CLI での LAW:TARGET は検査要求を渡すための実験用引数であり、yuta の構文に追加していない。

## 一度だけ検査する部分

prepare が受け取る base は Spec、固定した Impl、共通の Proof を宣言順に含む。例ではバッファ型、更新操作、WriteLeft、Preserves、LeftState と次の証明を含める。

    specialize : ∀ f : Edit. WriteLeft(f) → Preserves(f)

検査済みの共通証明は宣言環境に型だけを残す。利用時に specialize の証明本体を展開しない。prepare は検査した環境を閉じ込めた関数を返す。同一プロセス内でその関数を繰り返し呼べる。永続キャッシュやファイルからの証明再読込みは使わない。

## 差し替え時に確認する部分

候補は edit、correct、runEdit、preserves を供給する。実装ごとに正しさを確認し直し、最後に実行入口への適用を検査する。

    correct   : WriteLeft(edit)
    preserves : LeftState(runEdit) = specialize(edit,correct)

入口用の型族 LeftState(`Examples/Link/Entry.yuta`) は、前回の最終目標を独立させたもの。実装だけを正しくして呼出し時に左右を入れ替える変更も拒否する。目標達成の判定は証明の宣言名に依存しない。型検査を通った Proof の宣言型が、指定した仕様名を指定した実装名に適用する形であることを要求する。

| 宣言 | 定義を展開する範囲 | 保持する情報 |
|---|---|---|
| Spec | 同一の検査範囲内で型族を展開 | 閉じた定義、仕様名 |
| Impl | 後続の実装・証明で展開 | 閉じた項、実装名 |
| Proof | 後続の証明から名前と型だけを参照 | 検査済みの公開宣言、充足した目標 |

従来の宣言パーサと k11 check の挙動は維持した。k11 link だけがブロック種別を保持して、候補側の仕様宣言、名前の衝突、証明から実行側への参照漏れを拒否する。検査器の推論規則は変更していない。

## 保証の境界

- Artifact は選択した閉じた項、K7 コード、当該項の射影が当該コードになる証拠をまとめる。Artifact.typed は型付け、束縛契約、使用量の走査、コード生成がつながることを示す。Artifact.sameCode は閉じた項の構造が等しければコードが等しいことを示す。
- 比較時は共通環境を再利用した場合と毎回準備した場合で、実装ごとに閉じた入口の構造が一致することを検査する。別々の実装のコード一致は要求しない。
- これらは実行意味の保存や、目標照合を行うドライバ全体の健全性の一般証明ではない。実行結果の一致は各実装四入力での確認。共通証明の型が正当な環境に由来することは prepare の検査経路に依存する。
- 一般化した範囲は単一入口と一引数の仕様を複数要求する場合。各 Proof は現行 K11 が投影可能な再利用可能項に限る。仕様の妥当性、複数提供元の抽象型の同一性、複数入口の同時保証、別プロセス間の再利用は未検証。

## 比較結果

同じマシンでネイティブ版の verifyBuffer --compare を三回実行した。単位はミリ秒。各候補の時間に K7 の四入力の実行を含む。

| 実装 | 前回の専用経路 | 共通環境を毎回準備 | 準備済み環境を再利用 |
|---|---:|---:|---:|
| 直接版の中央値 | 3923 | 2225 | 894 |
| 分解版の中央値 | 4013 | 2544 | 872 |

共有する準備は一回あたり 1480、1307、1506 ms。再利用欄には含めていない。毎回準備する欄にはその回の準備を含めた。旧経路は definitions を作った後から計測し、共通証明の全展開を含む。旧経路と新経路は最終目標の書き方や検査の手順が異なるため、共有だけの効果を見るには新経路の二列を比較する。プロセス起動やファイル読込み、ビルド時間は比較対象外。最初の試行で純粋関数の準備が測定内で再利用される疑いがあったので、三回の本測定では IO.Ref から毎回入力を取得し、準備時間も個別に記録した。

[回帰試験](../Tests/Linker.lean) では、恒等関数と無関係な実装の取り違え、同名で異なる目標への成功の流用、証明の欠落、役割の偽装を検査した。比較コマンドでは二実装の動作と、要求先の逆転、入口の逆転、最終証明の欠落、共通証明の上書きの拒否を確認した。

次は証明済みの入口と発行物を結ぶ情報を明示し、別実装のコードや古い証明を混ぜた場合の拒否を試す。型やコードが等しい場合にどの証拠を共有できるかを、同一性の条件ごとに検証する。
