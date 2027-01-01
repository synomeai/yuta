# yuta

yuta v5 では、利用者が決めた仕様に対して実装と証明を検査し、同じ要求のまま部品を差し替えられます。

## v5 を試す

```sh
lake build yuta
y=.lake/build/bin/yuta
d=Examples/Format
"$y" --closed "$d/Spec.yuta" "$d/Direct.yuta" -- upgrade 'Cons(V1, Cons(Data, Nil))'
# Ok(Cons(V2, Cons(Data, Nil)))
"$y" fill "$d/Spec.yuta" > .lake/build/Generated.yuta &&
  "$y" --closed "$d/Spec.yuta" .lake/build/Generated.yuta -- upgrade 'Cons(V1, Nil)'
# Err(Truncated, Cons(V1, Nil))
```

基本形は `yuta [--closed] FILE.yuta ... [-- 関数 引数...]` です。ファイルを一度検査し、関数を指定したときはその結果を使って実行します。

- 開発中は `yuta FILE.yuta ...` で、公開仕様を仮定して利用側の証明を検査できます。未実装の宣言と未選択の候補が表示されます。`-- 関数 引数...` を付けると、必要な定義が揃った関数を試せます。
- 配布前や CI では先頭に `--closed` を付けます。実装が一意に決まり、選択したプログラムの全宣言と法則が揃い、核に仮定が残らないことを要求します。未完了なら関数を実行する前に終了コード 1 で止まります。
- 本文に書いた `?穴` はどちらの場合も未完了です。

次は [キューの実装を差し替える手順](Examples/Bounded/README.md) で、利用側の要求を固定して手書きの 3 実装と自動生成した実装を比べられます。

## v5 の完成条件

目標は、作者以外が `.yuta` だけで部品を作り、交換して検査できることです。以前の判定基準は `git show 6f8b7fb4:docs/v5-completion.md` で読めます。

| 対象 | 確かめられること | 残る確認 |
|---|---|---|
| 公開仕様と交換 | [キューの 5 法則](Examples/Bounded/Spec.yuta) から [任意の操作列への応答](Examples/Bounded/History.yuta) を導出。[実装の誤りも検出](Tests/spec_parts.py) | 実際の固定領域上で、境界外アクセスや再確保がなく、操作ごとのアクセス数が上限内であること |
| 増分検査 | [再接続](Yuta/Surface_Derivation.lean) の結果は検査履歴に依存しない。入力全体を一度に検査した場合は、ソースとの照合結果も再利用する。`reconnect_independent`、`checked_eq`、`resume_checked` を参照 | コマンド間で履歴を保持したときの再利用範囲と、実際の部品交換での検査量。現在の [CLI](Yuta/Surface_Main.lean) は毎回空の履歴から開始 |
| 独立した利用 | [配布用フォルダだけの試験](Tests/verify.py) で利用側の要素型と証明を固定し、実装を交換 | 別の開発者が独自の型と利用側を書いて、手順書だけで完走した記録 |

`--closed` は与えられた仕様への適合を判定します。必要な法則を仕様に書き忘れていないかは別に確認します。

## 実行時のメモリ

核が受理した具体的な呼び出しで、モジュールの全宣言に定義がある場合、[Surface.Kernel.memory](Yuta/Ownership_AutoRegion_CertifiedMinimum.lean) は、実行結果の意味、所有権の遷移、必要な名前と権利の最小性、実行用ヒープの最大セル数を同じ呼び出しについて保証します。

[runClosed](Yuta/Ownership_JointInitial.lean) を一度呼ぶと、`r.value` が結果のポインタと配列、`r.peak` が空のヒープから必要な宣言を読み込み、結果を返すまでの最大配列長です。再帰呼び出し中の確保も含みます。領域を返す前に長さを取得し、上書きでは長さが変わりません。[Measured.fits](Yuta/Ownership_ClosureEntry.lean) は、容量がピーク以上であることと、全観測点でその容量に収まることの同値性を示します。履歴は証明だけで使い、実行時に保存しません。

[テスト](Tests/AutoRegion_JointInitialTests.lean) では、1 セルを返す呼び出しが、一時的に 2 セルを使います。ペアの入れ替えで上書きできる場合のピークは 3 セル、借用の場合は 4 セルです。

宣言のない式を単独で調べる [IssuedRun.checkRun](Yuta/Ownership_IssuedRun.lean) も、同じワーカーと領域を返す処理を使います。外部から与えた値に関数を何度も適用する [Fed.apply](Yuta/Surface_Feed.lean) は値を保持するため、命令列を使う経路が残っています。

比較用の[スタック機械](Yuta/Ownership_Memory_Acceptance.lean)では、`referenceMemory` が停止、解放後の読み取り・二重解放・境界外アクセスなどの不在と、終了時の生存オブジェクトの到達可能性を保証します。[referenceAgreement と referencePeak](Yuta/Ownership_MemoryReuse_Complete.lean) は、実行器と観測できる値が一致すること、参照機械のヒープの各尺度に最大値があることを示します。配列の配置やピークの一致は仮定していません。CLI はこの機械を起動しません。

`Budget` は変数の使用回数を扱います。`--closed` だけでは呼び出しを実行しません。入力によらない固定容量、配列の予約容量やバイト数、プロセスの最大メモリ、メモリ不足の回避は保証の範囲外です。

## 検査結果の再利用

[宣言ごとの検査](Yuta/Surface_Derivation.lean)では、同じバッチ内でも入力が完全に一致すれば既に採用した判定を再利用します。履歴によって判定が変わらないことを `reconnect_independent` で示しています。CLI の別の起動には履歴を引き継ぎません。

- 1 件で全体を検査できた場合はソースの照合結果も再利用します。別々に検査した部品を結合した場合は、結合後の全体を照合します。
- 他の関数の本体を隠した検査が通らなければ、本体を含めて検査し、必要な定義だけに絞れるか試します。試行中に捨てた判定は履歴に残りません。
- 未実装の宣言について[矛盾を探す](Yuta/Surface_Conflict.lean)ときは、探索の深さや使う法則を変えても同じ仮のプログラムを再利用します。補題を追加したときは作り直し、見つかった証明は最終的なソースで検査します。
- 拒否された場合、[CLI](Yuta/Surface_Main.lean) が穴の位置や失敗の理由を表示するために、同じ入力を再度調べることがあります。

## v5 の検証

```sh
lake build yuta Yuta Tests source-meaning one-link one-parser round-trip host qualified
lake env lean --run Tests/Independent.lean
python3 Tests/run.py
```

## 論理核の研究

[核の設計](Yuta/Kernel6/architecture.md) · [数学的基盤](Yuta/Kernel6/foundations.md) · [構築計画](Yuta/Kernel6/roadmap.md) · [定理索引](Yuta/Ownership_KernelFoundations.lean)

整理前の文書と実験はコミット `6f8b7fb4` に保存されています。
