# メイン側への引き継ぎ — Direct.Output と所有権

2026-12-30、HEAD `443b2eeb` の作業ツリーで確認。研究用ファイルには未追跡のものがあり、HEAD 単独では再現できない。通常のカーネルや CLI への統合は未実施。

## 結論と採用判断

まず [FrameIssue.lean](FrameIssue.lean) の `OneContext.FrameIssue.combined` を読む。型付け済みの同じ `Issued` から、子への論理的な権利分配、命令の `Emits`、並列評価の `Runs` が得られる。対象はペア、通常の関数適用、任意個のフィールドを持つ構築子。所有権を安全性証明に使う限り、子ごとの `List Rights` を実行時に渡す必要はない。

一方、物理的な解放や破壊的更新を行うバックエンドが、どの子へどの番地を渡すかを実行時に知る必要がある場合は、この定理だけでは足りない。実行器が分割リストを返す [SeqIssue.lean](SeqIssue.lean) と同じ観測結果を持つことも未証明。両経路は用途を区別して残している。

## 実装と証明の読み方

| 箇所 | 保証と前提 |
|---|---|
| [SlotCode.lean](../../Yuta/Kernel/SlotCode.lean) の `Direct.Output` | `code` が受け取るのは `List Bool`。実行時の値環境 `g : List Value` は別に渡す。 |
| [Runs.lean](../../Yuta/Kernel/Runs.lean) の `Frame.use` と `Asked` | `FrameIssue.project` は同じ環境・代入・スロット番号を保持し、子が必要とする値の保証を取り出す。実行時のアクセス制御ではない。 |
| [IssuedOnly.lean](IssuedOnly.lean) の `Ledger.split` | 番地の所有者を `owner : Addr → Option Nat` で外から与える。`some j` は線形変数に限り、`none` は呼び出し元に残す。実際の値のポインタからこの写像を構成する証明はない。 |
| `FrameIssue.pair`、`call`、`shared`、`borrowed` | モードで重み付けした使用量で分割する。両側から要求される同一スロットは reuse。異なるスロット間の別名を排除する定理ではない。 |
| `FrameIssue.fields`、`node` | 残りのフィールドには線形使用の上限だけを要求する。全体での使い切りは親の Budget が保証する。`FieldInputs` は Prop。 |
| [IssuedFork.lean](IssuedFork.lean) の `parallel_eq` | 独立した一段の子を並列評価し、元の引数順に結果を結合。任意の依存計算の並べ替えや、物理ヒープへの並行書き込みは対象外。 |
| `FrameIssue.accepted`、`compiled`、`combined` | コンパイル結果は `Option Code`。`compiled` は成功したコードに対応する `Issued` の存在と入力条件付きの実行保証を与える。同じ証人に `combined` を適用できる。visible β-redex には `Distributed` の分割保証がない。 |

## 反例と次の検証

1. [SeqIssueTests.lean](SeqIssueTests.lean) の `noSideFromTotal`、`suffixCounterexample`、`premature` を維持する。合計使用量から左右は復元できず、各部分に親の使い切り条件を課せず、親の予算検査前には同じ権利を両側が要求できる。
2. `FrameIssueTests.lean` は未作成。[Machine.lean](../../Yuta/Surface/Machine.lean) の `.fn body` は `.fn g body` を返す。未使用スロットだけ違う二つの環境で定数関数を作ると、捕捉環境が異なる。環境の物理的な縮小が値の構造的等値を保存するという主張への反例候補。必要なら観測同値を定義する。
3. 優先したいのは、`SeqIssue` の各子の権利と `FrameIssue` の `Ledger.piece` の対応を、同じ入力と同じ導出について子の位置ごとに証明すること。総量保存だけでは左右を交換した実装も通るため、`two_order` と `field_order` を使う。
4. ネイティブの解放へ進む前に、値・捕捉環境から到達する番地と `owner` を結ぶ不変条件を明示する。現在の `valid` だけなら全番地を `none` にする写像も通る。安全な分割から個別解放の完全性は導けない。

## 再検証

リポジトリのルートから `stock` を指定すると、現行カーネルで `Issued` の検証に加えて `SeqIssue`、`SeqIssueTests`、`FrameIssue` を検査する。

```sh
bash research/ExecutionCommon/check-issued-only.sh stock
```

結果は `PASS`。`FrameIssue` の主要定理が使う公理は `propext`、`Classical.choice`、`Quot.sound`。引数を省略すると比較実験用の `uses` が選ばれ、追加の3モジュールは検査対象から外れる。
