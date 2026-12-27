|依頼|検査対象|判定|
|---|---|---|
|1|利用側・比較・交換|調査中|
|2|全候補の検査|反例あり（依存先不在）|
|3|法則と証明の対応|調査中|
|4|採用の型|調査中|
|5|未完成|列挙に反例|
|6|未指定・未提供|調査中|
|7|順序・依存・版|採用変更後の循環に反例|
|8|部品ごとの不足|調査中|
|9|mainとの差|調査中|
|10|構文|調査中|

## 再現の準備

CHO で以下を実行する。ソースは各リンク先の全文をそのまま使う。引数なしのファイル検査を check と呼ぶ。

```sh
d=research/Choose/review
mkdir -p .work/review
export LEAN_NUM_THREADS=2 PYTHONDONTWRITEBYTECODE=1 TMPDIR="$PWD/.work/review"
yuta_review() { python3 "$d/limit.py" .lake/build/bin/yuta "$@"; }
```

### 採用を一つ替えると未採用候補が循環する（CLAIMS 8）

[cycle.yuta](review/cycle.yuta) は操作だけの Spec 二つ。各候補は全操作を持つ。

```sh
yuta_review "$d/cycle.yuta"
yuta_review run "$d/cycle.yuta" -- f
sed 's/Spec A/Spec X/' "$d/cycle.yuta" > "$TMPDIR/x.yuta"
yuta_review "$TMPDIR/x.yuta"
yuta_review run "$TMPDIR/x.yuta" -- f
sed '/Impl Y/d' "$TMPDIR/x.yuta" > "$TMPDIR/noY.yuta"
yuta_review run "$TMPDIR/noY.yuta" -- f
```

順に checked、L、2回とも終了1で `Specs are filled in a circle`、最後は L。最初の採用 A,D では X,D と A,Y を個別に検査する。X,D に替えると Choose.choose が Y の検査に X を残す。X の use T、Y の use S が Link.order で循環する。採用された X,D 自体には循環がない。compare と exchange の自己比較は変更前後で同じ。循環を除外する仮定は置かなかった。

### 検査対象から落ちる Q（依頼2）

[orphan.yuta](review/orphan.yuta) で未採用の Q は存在しない I を引数に持つ。法則は実装を参照しない。

```sh
yuta_review "$d/orphan.yuta"
cp "$d/orphan.yuta" "$TMPDIR/q.yuta"
echo 'Impl I : S { fn f { L } }' >> "$TMPDIR/q.yuta"
yuta_review "$TMPDIR/q.yuta"
```

最初は `checked, open: S.f, S.a`、追加後は `unknown name bad`。P はどちらも不在。validate が採用先と同名の I の欠落を許し、cs が Q を除く。compare は自己比較で equivalent、exchange は仕様を出力、run と fill は I,P の不足を報告した。RESULT が述べる保留の範囲であり、ファイルがそろった候補だけに限る命題とは区別する。

### ?p の一覧が消える（依頼5）

[pending.yuta](review/pending.yuta) では別の P が b を欠く。

```sh
f="$d/pending.yuta"
yuta_review "$f"
yuta_review run "$f" -- f
yuta_review fill "$f"
yuta_review compare "$f" -- "$f"
yuta_review exchange "$f" -- "$f"
```

全て終了1で unfinished、`P: nothing fills S.b` だけ。?p と S.a が出ない。choose が部品の不足で先に戻る。完成と誤認した例ではない。
