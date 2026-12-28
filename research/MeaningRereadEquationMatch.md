# 等式の match と照合の証明

| 項目 | 結果 |
|---|---|
| 最後の文 | `Program.right`、`Reread.acceptedWith`、`Surface.accepted`、`Closed.preserves` の定理文と引数は変更なし。任意の表 `H` で、書き出し、照合、完成性から `Preserves ms b` が出る。内部の `Marked` の変更は下記。 |
| 行数 | fe89d4d からの本体の差は削除544行、追加1,334行。うち新規の `EquationStep` 339行と `EquationScope` 93行を含む。Examples は削除126行と追加115行、Tests は削除51行と追加247行。 |
| 費用 | 旧→新の順で85.91秒から104.13秒、1.212倍。計測条件と再測定は下記。 |
| 移行 | 初回に落ちたのは `Lookahead.each_way` を使う Brackets と Descent の組。修正後は全99ファイル、55組で終了値と出力の差0。移行できなかった証明はない。 |

## 何を証明したか

```lean
theorem acceptedWith (H : Tables) (written : b.world.written all = .ok ms)
    (ok : everythingWith H all b = .ok ()) (whole : Whole b.world) : Preserves ms b
```

`accepted` は `accept all = .ok b` と `Whole b.world` から書き出し結果の存在も示す。
`Closed.preserves` では完成性の根拠は `c.whole`。任意の手がかりの生成法や型を仮定しない。
対象は書き出して `sourceOf` で選んだ原文で、名前が解決でき、原文の評価に値があるときの対応を任意の深さで述べる。
`Program.total`、`Reads.sound`、`typeSound` も維持した。核は変更していない。

```text
'Surface.Reread.Program.right' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Reread.acceptedWith' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.accepted' depends on axioms: [propext, Classical.choice, Quot.sound]
'Surface.Closed.preserves' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 等式を学ぶときの不変条件

`Ground.solve fs = .ok table` があれば、閉じた解釈について `Holds θ table ↔ Holds θ fs`。
`Good` の保存では元の対だけを運び、表の意味が必要な所で `solveIff` を使う。
この同値だけでは、解がないと判定した場合と、どの定数を使っているかは分からない。

* 生きた枝が消えないことには `compileHolds` が必要。`learned`、`agrees`、`rowSafe` を使い、組でも族でも、値が実現する行で矛盾の停止が起きないことを示す。等式は全行を列挙し、他の族では実例に属する行を取る。行を選んだ後の `shapesCover` は共通で、添字の数に依存しない。
* 名前の範囲には `ScopedTable` を使う。閉じた二つのラムダから取り出した部分項には束縛変数がありうる。各行の両辺が深さ 0 で閉じるとする条件をやめ、任意の深さで左辺が範囲内なら右辺も範囲内だと示した。構成子の欄の分解にも使えるよう、任意の欄の列をたどった先の範囲を比較する。`EquationStep.Rules` で同値関係、合同性、構成子の欄への射影をまとめた。同じ統合・閉包の帰納法を `Agree` と範囲の保存に適用する。
* `Plan` では次の `learn` が参照する元の対も要る。`atSplit` と `Later` で表と元の対をともに保存する。解釈の集合が同じというだけでは、再実行で得る構文上の結果の一致は言えない。
* `Step.lean` の使用部分を `Yuta/Surface/EquationStep.lean` に移した。実験に固有の合流性、冪等性、一段の比較例は研究側にだけ残した。旧置換列の `factsIn`、`factsSame`、無条件の `agreeSays`、`agreesSays`、旧構文の停止を作る関数と専用補題を削除した。

## 内部の判断の差

| 以前 | 現在 | 理由 |
|---|---|---|
| `Made.facts` が全行の閉性を要求 | `Made.prepared` が元の対の閉性と solve の結果を保持 | 束縛子の下の部分項にも遷移がある |
| `Good.facts` が表の充足を直接保持 | `Good.valid` から同名の定理で導く | 新しい対は元の対に追加される |
| `Marked.eq` が `M.eq k` を要求 | 同じ族に `M.ctor k j x` がないことも保持 | 任意の印は等式とデータの両方を指せる。その場合 `At` の構成子規則からは `refl` に合うことが出ない |
| 旧2語の成否を `Ordinary` と `Constructor` の前提に含めた | その条件を削除 | 旧呼び出しの特別扱いを廃止した |

`Program` の内部で使う `Here.marked` の排他性は、個々の部品では他の部品の印も調べる分だけ強くなった。
証明書の `marked?` で、既存の「各実例と全等式」の検査を「各等式と全実例」の向きからも確かめる。全ての部品の検査を合わせた条件は同じ。
`bindPat` は等式の族を環境で確認し、`refl` に引数がなく、値が構成子になったときに空の束縛を返す。中立なら開く。`chooseRefl` を使って原文の選択と結ぶ。手がかりには構成子の選択を含めず、`Reads` にも表を追加していない。

## 合流と移行

* 照合の入口はこの枝の `Reread.lean` に残し、計算と等式の開き方を `Reader.lean` に移植した。`Agreement` は既存の本体の解釈と新しい表の意味を併用する。`Terms` は等式以外で従来の待機判定を保つ。比較コマンドは現在の名前の付け替え、差の表示と、相手に宣言がないときの判定を併用する。
* 分割前の Parser と Ring の Proof を復活させず、今の DescentProof と MachineProof を移行。Bounded では現在の数の表記を残した。Large、Local、Loans、Outside、Lexer、Pairs、Lookahead などの法則の文や関数の計算は保った。探索も空の等式の `match` を生成する。旧綴りを直接書いた入力は構文解析で `use match on the equation` と案内する。
* `Lookahead.each_way` で `both_left` の呼び出し全体を等式の枝に入れると、再帰の仮定を含む型の照合で失敗した。`let same: q == p = match h { refl => refl; };` で欄の等式だけを得て `rewrite <- same` とすると元と同じ向きで証明できる。
* C3 は旧構文の成分だけを読む規則を廃止。`Pure.lean` に証明の値を取り出す既存の帰納法を分離し、組の第2欄にも使用する。データを返す法則の本体が残るので、すり替えは照合で既に拒否される。生の任意の値を渡しても必ず値が出るという C3 固有の強い検査用には、型の付かない入力まで扱う第2腕を持つ `totalLaw` も試す。単一の `refl` 腕の例は通常の証明と呼び出しの試験に残した。

## 試験

* `HintSurvey 750` は単体 750/750、部品 750/750。`Orders` は 1811、1812、1813 の順に branch、plain、branch で各536件、計1,608件が構築、実行、照合に成功。
* `Swap` は核で異なる21組を全て拒否。手がかりの8通りも取り違えの受理なし。`OneReread` は21組で検出1,796、影響なし43、見逃し0。`SourceGaps` で移行案内を確認。これらは同じ Lean ファイルを一時ディレクトリでコンパイルして実行した。
* `one.py`、`one_limits.py`、`search.py`、`conflict.py`、`round-trip` は成功。往復したのは無作為の2万件と全99ファイル。
* `lake build Yuta yuta Tests one-link source-meaning Research round-trip` は1,265ジョブ成功。C3、Four、Foundation を含む。C3 の全入口は Pairs も通り、17組中16組、175件。指定の対象外の未追跡 `research/AcceptedClaims.lean` は現在ないモジュールを参照する。`research.+` を狭めず、未追跡の依頼文3件とこのファイルを除く複製で実行した。依頼文にもリンク切れがあるため `layers.py` も同じ対象で検査し、Lean 533ファイルと文書285ページで成功。作業場所直下で対象外のファイルを含めて実行した場合は `AcceptedClaims.lean` の `Yuta.Surface.Proved` がないというエラーになる。対象外のファイルと Git の索引は変更していない。衝突の印はファイルから全て除いた。

## 比較の範囲と時間

`HintBench.py` に旧原文のルートを渡せるようにした。旧実行ファイルには fe89d4d の Examples、新実行ファイルには移行した Examples を渡す。全ファイルが組に含まれることを確認し、出力の比較で揃えるのは原文のルートだけ。54組は成功し、未完の Format/Draft は両方が同じ理由で終了値1になった。これは標本での比較で、任意の書き換えの完全性の証明ではない。

`.lake/before18` は fe89d4d と一致しない点もある。比較用に fe89d4d の `Tests/one.py` をこの実行ファイルで動かすと、モジュールの頭文字の拒否試験で止まる。`Library q { }` と `Spec S { } Impl i : S { }` を旧バイナリは受理する。大文字を要求する変更は既に 7cba0fe で入り、今回の `match` への移行と無関係なのでそのまま残した。旧バイナリでも `one_limits.py`、`search.py`、`conflict.py` は成功し、集計は新版と一致した。

最初の比較の内訳は以下のとおり。単位は秒。上の初回移行時の失敗は修正済みで、この表の測定には含めていない。

| 組 | 旧 | 新 |
|---|---:|---:|
| Codegen |14.651|14.789|
| Parser Brackets Descent |8.540|11.426|
| Parser Yuta Descent |21.212|26.887|
| Parser Brackets Machine |12.163|11.919|
| Parser Yuta Machine |22.759|32.112|
| Tool/Wc |1.404|1.424|

別に Brackets と Descent の1組を段階別に計測した。構築29.030秒、部品照合0.422秒、連結後の照合0.012秒、試行0秒、証明書1.954秒。別計測で宣言ごとにCPU時間を見ると、`DescentRight.read_finds` の構築5.65秒のうち3.52秒は `finish`、2.13秒は `single`。この宣言で改めたのは到達不能な枝の書き方。大部分は従来からある大きな再帰証明の翻訳と核の検査で、合同閉包だけを高速化してもここは減らない。計測用の印は作業用の複製だけに置いた。核を変更したり、照合や型検査を省いたりはしていない。

## 再現手順

```sh
export LEAN_NUM_THREADS=2
lake build Yuta yuta Tests one-link source-meaning Research round-trip
python3 Tests/one.py
python3 Tests/one_limits.py
python3 Tests/search.py
python3 Tests/conflict.py
python3 Tests/layers.py
.lake/build/bin/round-trip 20000 $(find Examples -name '*.yuta' | sort)
lake env lean --run Tests/OneReread.lean
lake env lean --run research/MeaningRereadHintSurvey.lean 750
lake env lean --run research/LanguageEquationOrders.lean 10 1811 branch
lake env lean --run research/LanguageEquationOrders.lean 10 1812 plain
lake env lean --run research/LanguageEquationOrders.lean 10 1813 branch
lake env lean --run research/LanguageEquationSwap.lean
python3 research/scripts/meaning-reread/HintBench.py .lake/before18 .lake/build/bin/yuta . .lake/p18/before
python3 research/scripts/meaning-reread/HintBench.py .lake/build/bin/yuta .lake/before18 .lake/p18/before .
```

ビルドと層の検査は上記の対象外ファイルがない状態で実行する。最後の2行は fe89d4d の `Examples` を `.lake/p18/before` の下に用意した場合。後者は新版、旧版の順で表示される。長い Lean の実行試験は今回、同じファイルを `lean -c` と `leanc` でコンパイルした。
