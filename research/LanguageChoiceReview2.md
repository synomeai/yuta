**main への取り込みは保留。** 未検査の証明を含む比較・交換が成功し、構築子の版名でも解析結果が分かれた。

|項目|判定|実測|
|---|---|---|
|比較・交換|要修正|追加ファイルの誤りは拒否。左右に未検査の Q が残ると4判定とも出る|
|循環|合格|2〜4 Spec の全28採用で、本当に輪が閉じた3組だけ拒否|
|不足一覧|合格|ready・pending・body の不足を独立部品の追加後も表示|
|未検査部品の表示|合格|orphan の Q と理由を明記。複数でも全員を表示|
|版名|要修正|元の S@2 は拒否。構築子 L@2 は Lean と Descent・Machine で不一致|
|既存例|合格|Examples 全109ファイル、Tests/choose.py で予期しない拒否なし|

### 1. 未検査のまま判定が出る

[orphan.yuta](scripts/language-choice/review/orphan.yuta) は I がなく、Q の本文に bad がある。以下はすべて終了0。標準エラーには `Q was not checked because I was not given`、標準出力には順に equivalent、weaker、stronger、exchangeable が出た。I を補うと通常検査で bad を拒否する。

```sh
d=research/scripts/language-choice/review
f=$d/orphan.yuta
mkdir -p .work/review
g=.work/review/g.yuta
r=.work/review/r.yuta
sed 's/f: B;/f: B; fn g: B;/' "$f" > "$g"
echo 'Impl J : S { fn f { L } } Proof R : S(J) { law a { refl } }' > "$r"
yuta_review() { python3 "$d/limit.py" .lake/build/bin/yuta "$@"; }
yuta_review compare "$f" -- "$f"
yuta_review compare "$f" -- "$g"
yuta_review compare "$g" -- "$f"
yuta_review exchange "$f" "$r" -- "$f" "$r" -- "$d/move.yuta"
```

`Main.readAll` が警告し、`Choose.choose` が I のない Q を候補から外す。左右では `decided … true` が不足で停止せず、追加分の検査時には Q が残っていない。orphan を第三群に置く比較は不足で停止した。採用を消して比較する仕様でも、今回の「未検査の本文があれば判定を出さない」という条件には抵触する。

### 2. 構築子の宣言

`Spec S { data B { L@2; } }` は Lean だけが拒否した。Descent・Machine とも同じ不一致。残り9組では版付き宣言を全方式が拒否し、版なしは全10組を受理した。`Tests/OneParser.lean` の module はモジュール名と項目名を調べるが、ctor は名前をそのまま復元する。元の `Spec S@2 {}` は review/parser.sh で Descent・Machine とも共通の拒否を確認した。

### 確認範囲

- [check.py](scripts/language-choice/review2/check.py) は元ファイルを直接使用し、計233回実行。extra、誤った refl、未知名の Impl、型違い、Library、未採用の Proof・Impl を4判定と追加順2通りで検査。正常対照は4判定とも成功、不正な56件は全拒否。draft の交換は採用の未完成も明記した。
- 輪は宣言の正逆両順で check と run を実行し、非循環時の値も照合。独立の Spec、完成した実装、不足のある実装・証明を前後に追加しても ?p・法則・?x が残った。I が未指定の U に依存する場合も S.a の目標を表示。Q・R・P を同時に保留しても各名が出た。
- [examples.py](scripts/language-choice/review2/examples.py) は依存先と合わせて通常検査し、複数候補の open を許容。Format/Draft は予定どおり ?rest で未完成、Queue/Move は交換成功。[versions.py](scripts/language-choice/review2/versions.py) は OneParser の入力ループだけを一時差し替え、版あり・なしを照合。反例も再現を成功条件とした。
- ビルドは yuta・one-parser・round-trip・host が成功。Tests/run.py は choose.py のみ実行し、ほかはすべて未実行。直列、LEAN_NUM_THREADS=2、review/limit.py で4 GiB、単発20秒（Examples は120秒）、親700秒。ビルド・Lean・Tests/run.py は turn.py 経由。
