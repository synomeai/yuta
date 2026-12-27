1. コマンドとホスト　接続済み。未指定の Spec に別の実装が依存する場合に制約あり（下記）。
2. yuta の文法と OneParser　完了。
3. 試験と言語文書　追加済み。新しい試験は単独で合格。全試験を実行中。
4. 比較　main と照合中。exp/many は両方の参照がなく比較できない。

## 実装と確認

作業開始時の CHO は exp/choose-2 の d7048503（import exp/choose-2 fc721c0d2）で、親は 3636a8475。指定された実装途中の5ファイルが入っていた。配布されていない choose.bundle へのリンクは Tests/layers.py のリンク検査のためファイル名表記に直した。README の規則は変更していない。

- 検査と実行は Choose.choose、1つに決める必要のあるコマンドとホストは同じ処理を通る Choose.decided を使う。左右の版は別々に選ぶ。ホストは組み込みの Tool も含めて選ぶ。使う側には通常の use だけが残る。
- 選ばなかった実装を検査するときも、指定で加わる部品が読むモジュールと、候補が1つの依存先の全部品を同じ探索で集める。無関係な実装があるときは未指定の Spec とその利用側を開いたまま別に検査し、独立した部品を実行できるようにした。
- sets.py で表を再生成（39 names、42 kinds、38 sets）。Descent と Machine の両方で文法と証明が checked。one-parser は Examples の全ファイルと変更した475例を各方式で照合して合格。
- Tests/one.py の Frame を新しい期待値に更新。Tests/choose.py は両候補、衝突の位置、隠蔽、未選択の証明、組別の穴、間接指定、各コマンド、ホスト、構文の往復を検査。docs/language.md に Queue の実行例と規則を追加した。項目5は CLAIMS.md の未証明の文だけ。
- `lake build Yuta yuta Tests one-parser round-trip` 成功。試験用の host、source-meaning、qualified、one-link もビルドした。依存先の修正後も指定5ターゲットと host のビルド成功。LEAN_NUM_THREADS=2、Lean の起動と試験の並列度を1に制限。作業用の監視で実行時間と子孫プロセス合計の常駐メモリ（5 GiB）を制限した。

## 規則だけでは進められなかった範囲

候補が複数ある S を未指定のまま、別の Spec の実装が S を必要とする場合、S を除けばその実装を検査できず、S を残すと既存の build は接続前に `nothing fills S.f` で止まる。例は次のとおり。

```text
Spec S { data B { L; H; } fn f: B; }
Impl I : S { fn f { L } }
Impl J : S { fn f { H } }
Spec T { use S; fn g: B; }
Impl K : T { use S; fn g { f } }
```

この場合に検査のためにどの実装を入れるか、あるいは穴を残したまま接続を許すかは決めず、既存の build の拒否を残した。S を無関係な Spec と一緒に渡す場合、または S の実装を指定した場合はこの制約に当たらない。

## 比較

`git show exp/many:Tests/many.py` と `git show origin/exp/many:Tests/many.py` はともに invalid object name。新しく試験を書いた。exp/many 版との直接比較は未実施。

同一パス・同一引数で ../MN/.lake/build/bin/yuta と終了コード、標準出力、標準エラー出力を別々に比較した。Examples の全99ファイルを1つずつ渡す比較は99件一致（成功40、拒否59。依存先のない単独ファイルもそのまま比較）。Tests には単独の .yuta はないので、Python 試験の入力を両方のバイナリに渡している。

補足として、CHO には2候補と指定、main には選んだ実装だけを渡して比較した。Queue の Chain と Tagged をそれぞれ検査し two を2通りと start を実行、Frame の Direct と Routed をそれぞれ検査し frame を2通り実行した計14件がすべて一致した。これは exp/many との比較には数えていない。

## 追加の確認

比較の第3群の証明では `X@2`、交換の移行用モジュールでは `Exchange` が生成されて初めて指定を解釈できる。左右を選んだあとにこれらを含めて Choose.decided に渡す。両方の例、未選択の依存先がさらに Library を読む例を Tests/choose.py に追加。指定のビルドと追加試験が再度通った。

比較・交換の第3群を調整した後で Tests/search.py も全件再実行し合格。試験が起動した418件の yuta 呼び出しは、main と終了コード・標準出力・標準エラーがすべて一致した。

### 指定のない入力で main と差が出る範囲

Tests/one.py のうち次の385件で差を確認した。どれも `use S = I;` を書かず、同じ穴を埋める部品を複数渡している。README の規則を優先し、旧挙動には戻していない。

- Frame の Spec・Direct・Routed を一緒に渡す1件。main は `Frame.frame is filled twice` で拒否。CHO は完成した2候補をそれぞれ検査し `checked, open: Frame.frame, Frame.layout` で成功。
- Q の不完全な組を渡す4通りの全384順列（120 + 24 + 120 + 120）。両方とも終了コード1。CHO は重複に加えて組ごとに何が足りないかを表示し、指摘位置も組に合わせる。
