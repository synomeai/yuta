|依頼|検査対象|判定|
|---|---|---|
|1|利用側・比較・交換|抽象利用側・正しい採用の両側比較で反例未発見。全体の合否は7参照|
|2|全候補の検査|反例。compare の追加ファイルと未提供先の Q|
|3|法則と証明の対応|反例未発見。候補と引数の対応に補題あり|
|4|採用の型|提示された型違いを拒否。不在名は6の規則|
|5|未完成|列挙に反例。exchange は未完成のまま交換可能と表示|
|6|未指定・未提供|試験内で反例未発見|
|7|順序・依存・版|採用変更後の循環に反例。順列で exchange の出力順も変化|
|8|部品ごとの不足|分割合算は拒否。本文の穴を含む一括表示に反例|
|9|mainとの差|引数省略に反例。旧版の候補の数え方に依存|
|10|構文|版名の受理に反例。印字往復と二重解釈は反例未発見|

## 再現の準備

CHO で以下を実行する。ソースは各リンク先の全文をそのまま使う。引数なしのファイル検査を check と呼ぶ。

```sh
d=research/scripts/language-choice/review
mkdir -p .work/review
export LEAN_NUM_THREADS=2 PYTHONDONTWRITEBYTECODE=1 TMPDIR="$PWD/.work/review"
yuta_review() { python3 "$d/limit.py" .lake/build/bin/yuta "$@"; }
```

### 採用を一つ替えると未採用候補が循環する（CLAIMS 8）

[cycle.yuta](scripts/language-choice/review/cycle.yuta) は操作だけの Spec 二つ。各候補は全操作を持つ。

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

[orphan.yuta](scripts/language-choice/review/orphan.yuta) で未採用の Q は存在しない I を引数に持つ。法則は実装を参照しない。

```sh
yuta_review "$d/orphan.yuta"
cp "$d/orphan.yuta" "$TMPDIR/q.yuta"
echo 'Impl I : S { fn f { L } }' >> "$TMPDIR/q.yuta"
yuta_review "$TMPDIR/q.yuta"
```

最初は `checked, open: S.f, S.a`、追加後は `unknown name bad`。P はどちらも不在。validate が採用先と同名の I の欠落を許し、cs が Q を除く。compare は自己比較で equivalent、exchange は仕様を出力、run と fill は I,P の不足を報告した。RESULT が述べる保留の範囲であり、ファイルがそろった候補だけに限る命題とは区別する。

### 独立な実装を加えるだけで ?p の法則が消える（依頼5）

[ready.yuta](scripts/language-choice/review/ready.yuta) は I を未提供にし、無関係な T には唯一の J を用意した。誤った証明も不足した部品宣言もない。

```sh
head -n 1 "$d/ready.yuta" > "$TMPDIR/first.yuta"
yuta_review "$TMPDIR/first.yuta"
yuta_review "$d/ready.yuta"
yuta_review run "$d/ready.yuta" -- g
```

最初は unfinished、?p : S(I)、nothing fills S.a、目標 f == f。後の2回は unfinished と ?p : S(I) だけ。Choice.forCheck が T,J を先に検査し、Main.checkProgram がその範囲内でしか pending の法則を探さず終了する。I が存在しても、次の4行を ready.yuta のコピーに追加すると同じ結果になる。未指定の U が I の依存先になり、全ファイルがある状態でも S が最初の検査から外れる。

```text
Impl I : S { use U; fn f { L } }
Spec U { data D { A; } fn h: D; }
Impl X : U { fn h { A } }
Impl Y : U { fn h { A } }
```

### ?p の一覧が消える（依頼5）

[pending.yuta](scripts/language-choice/review/pending.yuta) では別の P が b を欠く。

```sh
f="$d/pending.yuta"
yuta_review "$f"
yuta_review run "$f" -- f
yuta_review fill "$f"
yuta_review compare "$f" -- "$f"
yuta_review exchange "$f" -- "$f"
```

全て終了1で unfinished、`P: nothing fills S.b` だけ。?p と S.a が出ない。choose が部品の不足で先に戻る。完成と誤認した例ではない。

### main が許した引数の省略（依頼9、CLAIMS 1 の解釈）

[implicit.yuta](scripts/language-choice/review/implicit.yuta) は採用なし、Impl 一つ、Proof 一つで全穴を埋める。もともと for がないので両方に同じファイルを渡す。

```sh
f="$d/implicit.yuta"
for bin in ../MN/.lake/build/bin/yuta .lake/build/bin/yuta; do
  python3 "$d/limit.py" "$bin" "$f"
  python3 "$d/limit.py" "$bin" run "$f" -- f
  python3 "$d/limit.py" "$bin" fill "$f"
  python3 "$d/limit.py" "$bin" compare "$f" -- "$f"
  python3 "$d/limit.py" "$bin" exchange "$f" -- "$f"
done
```

main は checked、L、操作 f に関するコメント、equivalent、Exchange の仕様（最後だけ終了1）。CHO は全て終了1、`P needs an implementation`。旧来の一組を保存するなら反例。新しい candidates を validate 前に数えると引数なしの P と単独の I で二候補となるので、その定義に限定した CLAIMS 1 の反証には使わない。引数を常に要求するかは仕様判断として保留した。

### 無作為試験

`python3 "$d/randomized.py"`。種 20261228、48組。名前の接尾辞、L/H、ファイル順、壊す部品を変えた。各回で単一候補の main 比較、2組の切替と省略、二段の use、非採用 Impl または Proof の bad を検査した。main との fill・compare・exchange 比較は先頭6組、同じ順で採用だけを変える比較と交換は先頭10組。check 288、run 288、fill 60、compare 90、exchange 90、計816呼び出しで期待との不一致なし。版番号はこの生成器の接尾辞に含めていない。

続く64組では法則を f == L に固定し、各実装の返り値を独立に選び、正しい採用2通り、逆の証明、採用なしを混ぜた。check と run の128呼び出しで、偽の法則や引数違いの受理はなかった。合わせて112組、944呼び出し。

### compare が追加した完成候補の本文を見ない（依頼2、CLAIMS 6）

[extra.yuta](scripts/language-choice/review/extra.yuta) は法則だけの T と唯一の P。全ファイルがある。

```sh
echo 'Spec S {}' > "$TMPDIR/s.yuta"
yuta_review "$d/extra.yuta"
yuta_review compare "$TMPDIR/s.yuta" -- "$TMPDIR/s.yuta" -- "$d/extra.yuta"
```

単独では終了1で unknown name bad、比較は終了0で equivalent。P を操作だけの Spec の唯一の Impl に変えても同じ（`Spec T { data B { L; } fn f: B; } Impl I : T { fn f { bad } }`）。Main.compare で追加分を Choose.decided に渡すと選ばれた本文は後段に残る。Compare.follows は追加で証明すべき法則がなければ本文の検査前に成功を返す。左右の通常の check に通ったという意味はない。両側のファイルだけを対象にした場合、同じ bad は拒否された。

### 未完成でも exchangeable（依頼5）

[draft.yuta](scripts/language-choice/review/draft.yuta) の ?p は未完成で、同じ I に完成済みの P もある。[move.yuta](scripts/language-choice/review/move.yuta) は生成される Exchange の証明。

```sh
f="$d/draft.yuta"
yuta_review "$f"
yuta_review fill "$f"
yuta_review exchange "$f" -- "$f" -- "$d/move.yuta"
```

check は unfinished、fill は新しい Proof ShownS を提案、exchange は終了0で exchangeable。左右から採用を消すため唯一の I,P が残る。exchangeable は交換の判定であり、元のファイルを checked と表示したわけではない。依頼5を全コマンドに課すと README の比較・交換規則と競合する。どちらを優先するかは保留した。

### 不足一覧の境界（依頼8）

[body.yuta](scripts/language-choice/review/body.yuta) を `yuta_review "$d/body.yuta"` に渡すと P の S.b だけが出て、a の ?x が出ない。run、fill、compare、exchange でも同じ。missing は同名の宣言があるかを調べ、本文の検査はその後になる。宣言自体の不足に限れば、型・2操作を2実装に、2法則を2証明に分割した試験は全5コマンドが拒否し、部品別に5件を列挙した。

### ファイル順と版（依頼7、10）

[orderS.yuta](scripts/language-choice/review/orderS.yuta) と [orderT.yuta](scripts/language-choice/review/orderT.yuta) の順を入れ替える。

```sh
a="$d/orderS.yuta"; b="$d/orderT.yuta"
yuta_review exchange "$a" "$b" -- "$a" "$b"
yuta_review exchange "$b" "$a" -- "$b" "$a"
python3 "$d/limit.py" sh "$d/parser.sh"
```

最初の2回は共に終了1で Exchange のひな形。use と f_same、g_same が入力順に入れ替わる。実行結果や候補集合が変わった例ではない。

最後の命令は一時的な Examples に `Spec S@2 {}` を置き、既存の one-parser を各方式で動かし、不一致を確認すれば成功する。Descent、Machine とも `only Lean refuses`。Lean の Surface.parse が reparse 後に noVersion を行う一方、Tests.OneParser.read の復元では宣言位置での版名禁止を適用していない。文法木そのものの曖昧さを示す例ではない。既存の Queue の移行での Tagged@2 参照は成功した。

## LanguageChoiceClaims.md との対応

|番号|判定と範囲|
|---|---|
|1|旧版で唯一の組の引数省略に差。新旧で明示的に対応する組には反例未発見|
|2|検査対象内で分割合算や引数違いの受理は未発見。除外された Q は対象外|
|3|合否・候補・採用・実行結果を変える順列は未発見|
|4|実装名を参照しない利用側の名前解決・型検査に反例未発見|
|5|左右の正しい採用だけを変更した比較・交換に反例未発見|
|6|比較の追加ファイルまで含めると反例。通常の check で全ファイルのある候補には未発見|
|7|別候補への暗黙の切替で run が成功した例は未発見|
|8|反例。cycle.yuta の X と Y|

## 確認内容と限界

- `python3 "$d/cases.py"` で固定例を検査。組違い、両側の役割違い、存在しない実装に既存の証明、別 Spec の部品を拒否した。名前だけでは誤記とファイル未提供は区別できない。対応する証明もない名前では check は open、run は不足名を示す。実装二つと同一実装への証明二つの双方で未指定の run は候補を列挙した。
- f が L であるべき所で H を返し refl を渡すと、採用、非採用、未指定、指定先不在のいずれも拒否。実装固有の構築子を利用側で書く試験、未知名、誤った等式の診断も比較した。採用を空白に置換して位置を固定した。成功時の全体表示 checked と checked, open は異なる。実行結果の一致は採用変更には要求していない。
- `sh "$d/prove.sh"` で [Proofs.lean.txt](scripts/language-choice/review/Proofs.lean.txt) を検査。private 関数を直接使うため、作業用に Choose.lean の末尾に補題を連結する。proofPair は各 Proof の候補への収録、onlyPair は組から対応する Proof と via の復元、erased は project 後の採用消去、complete は不足なしなら担当穴の同名宣言がその部品にあること。4件とも #print axioms は propext、Classical.choice、Quot.sound のみ。後続の候補除外、本文の正しさ、言語全体の健全性・非曖昧性までは証明していない。
- `lake build yuta one-parser round-trip` 成功（563ジョブ）。Tests/run.py は choose.py、round-trip、one-parser を一つずつ実行して全て成功。印字往復は乱数2万件と既存100ファイル。既存の構文照合は各方式で Examples と変更476件。重い処理は turn.py 経由。実行は直列、LEAN_NUM_THREADS=2。limit.py は Darwin の RSS を監視し4 GiB、直接呼出し700秒、試験内の各コマンド20秒を上限とする。初回の監視で子プロセス数をバイト数と取り違え、孫以下が監視から外れ得たため修正した。
- 全試験は未実行。Tests/run.py から実行しなかったのは codegen.py、source-meaning（holes と通常）、one-link、search.py、conflict.py、OneLexer.lean、one.py、OneReread.lean、qualified、outside.py、long.py、tools.py、spec_parts.py、pieces.py、one_limits.py、SourceGaps.lean、OneGenerate.lean、lex_search.py、diagnostics.py、ecosystem.py、layers.py。
