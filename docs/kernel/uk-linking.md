# 接続を1つの射として計算し、接続後の監査を省く

2026-12-25、UK-H21。核の規則は変えていない。

**2026-12-26 から、`yuta` の接続はこの文書の `weave` を使っていない。** 今の接続は、2つの表を合わせ、部品の項目を並べて穴を埋める。保たれることは `Yuta.Admission.linkAll` と `Linked.term` による([1つの文脈](one-context.md))。以下は `Yuta.Metatheory.weave` についての記録で、定理は今も通る。

## 結論

`yuta` の接続は、[UK-H13 の射](uk-substitution.md) を計算する関数 `Yuta.Metatheory.weave` になった。射の条件だけを確かめ、部品の本体を推論し直さない。条件が通れば、つないだ環境の各定義には宣言どおりの型が付き、使用量の条件も成り立つ。これは Lean で証明した。

接続後の全体の監査は、`yuta` の通常の経路から外した。試験では今も行う。

## 計算するもの

部品 `d` の宣言を古い順に見て、行き先を1つずつ決める。`θ` はそこまでに決めた射である。

| 部品の宣言 | 行き先 | 確かめること |
|---|---|---|
| 定義、証明 | `θ` で写した宣言を環境に足し、その名前へ送る | 隠した型を elim しない。同じ名前が既にあれば、型、使い方、本体が一致する |
| 穴 | 埋める定義を、先の定義で展開した項へ | 型が `θ` で写した穴の型と一致する。使い方が同じ |
| 族 | 同じ形の族、または型の穴を埋める族へ | 添字と構築子の列が一致する。共有できる族(`data`)は、共有できる族へ送る |

数えない証明([UK-H18](uk-uncounted.md))は、型だけを保証する宣言として同じ列に置く。数える定義が、その名前を接続の結果として含むことは拒否する。

型引数を持つ穴は、使う側だけが知る型で使われることがある(UK-H19)。そのときの中身は、つなぐ途中で作る。これはどの部品にもない宣言なので、ここだけは検査する。`Yuta.Metatheory.widen` が族の一覧を監査し、`Yuta.Metatheory.adopt` が新しい定義を1つずつ推論する。

作る処理は `Yuta/Surface/` にあり、証明していない。その結果は `widen` と `adopt` を通ったものだけが環境に入る。

## 証明したこと

| 内容 | Lean の名前 |
|---|---|
| 部品の検査 `survey` が通れば、各定義に型が付き、数える定義は使用量の条件を満たす(`Trusted`) | `Yuta.Metatheory.surveySound` |
| `weave` が通れば、つないだ環境も `Trusted` で、部品からの写しは射である | `Yuta.Metatheory.weaveSound` |
| つなぐ途中で足した族と定義は、`Good`(つないだ環境が満たす条件)を保つ | `Yuta.Metatheory.widenSound`、`Yuta.Metatheory.adoptAllSound` |
| 実行に使う、展開した本体には、展開した宣言の型が付く | `Yuta.Metatheory.Good.runs` |
| つないだ環境の閉じた項は、定義を展開すれば必ず止まり、型に応じた値になる | `Yuta.Metatheory.Good.canonical` |
| つないだ環境で、構築子のない型に項は付かない | `Yuta.Metatheory.Good.consistent` |
| つないだ後も、`reuse` と `ghostReuse` の束縛は全部、共有の根拠を持つ。宣言の型と本体の内側と、展開した本体も含む | `Yuta.Metatheory.weaveShares`、`Yuta.Metatheory.surveyShares`、`Yuta.Metatheory.widenShares`、`Yuta.Metatheory.adoptAllShares` |
| 根拠を持つ束縛を核の `Binder.validate` に渡すと、計算が結果を返せば必ず通る | `Yuta.Metatheory.Share.validates` |
| 穴を1つ埋めるときは、その中身を穴の型に対して検査するだけでよい。残りの宣言は見直さなくてよい | `Yuta.Metatheory.fillOneSound` |

`sorry` はなく、公理は `propext`、`Classical.choice`、`Quot.sound` だけである。関数は [Weaving.lean](../../Yuta/Kernel/Weaving.lean)、証明は [SignatureWeaving.lean](../../research/SignatureWeaving.lean) と [SharedDeclarations.lean](../../research/SharedDeclarations.lean)。`yuta` は前者だけを読み込む。

共有の根拠(`sharing requires evidence`)は、型の判断 `Judges` に含まれないので、別に証明した。根拠は「束縛の型が、共有できる形 `u` に簡約で届く」である。射 `θ` は簡約を保ち、共有できる族を共有できる族へ送るので、`θ` で写した型は `θ(u)` に届く。

`survey` は `Env.audit` と同じ検査を古い順に行う。違いは、数えない証明を直接 `live = false` で推論する点だけで、証明を定数関数に包む以前の処理は要らなくなった。

`fillOne` は [UK-H15](uk-hole-order.md) の決まり「他の穴を未知のまま、中身を `Πθ.Γ → A` に対して検査する」の実装である。まだ `yuta` のコマンドにはしていない。

## 反例探し

[WeaveSearch.lean](../../research/tests/WeaveSearch.lean) は、穴、定義、数えない証明の混じった部品と、正しい中身、誤った中身を無作為に作る。`weave` が受理した環境を `survey` で最初から検査し直した。

| 条件 | 受理 | 見直しで見つかった誤り |
|---|---|---|
| 全部の条件を確かめる(4つの seed、部品564,717個) | 344,049 | **0** |
| 隠した型の elim を許す | 11,590 | 111 |
| 穴の型の一致を見ない | 12,631 | 55 |
| 使い方の一致を見ない | 16,719 | 209 |
| `data` の対応を見ない | 11,173 | 284 |
| 数えない証明を数える定義に使わせる | 11,420 | 36 |

条件を外した行は、それぞれ2万回の試行である。

条件を全部確かめるとき、見直せば通るのに拒否した部品は約0.9%あった。理由は2つだけだった。隠した型を elim しているが、埋める型にも構築子がない場合と、名前のまま残す証明の型に定義の名前が残っている場合である。`Yuta/Surface/` は型の中の定義を展開するので、後者は起きない。

## いまの `yuta` との一致

- `Tests/one.py`、`Tests/one_limits.py`、`Tests/search.py` の559回の呼び出し(受理305、拒否254)で、main 03a122b の処理系と、終了コードと出力が全部一致した。
- そのうち受理された、つなぐプログラム82件を、全体の監査で確かめ直した。全部通った。
- [OneLink.lean](../../Tests/OneLink.lean) は、つなぐ例15件の結果を全体の監査で確かめ直す。使う側だけが知る型で、数えない証明を作る例 `uncounted` も含む。`one-link long` は、証明の各場合が別の大域の定理になる Codegen も確かめる(約2分)。
- **合否が変わる場合が1つある。** 以前の接続は、族の対応表を部品の間で引き継いでいた。組の等式には部品ごとに番号が付くので、番号の順が違う部品をつなぐと、正しいプログラムを `type mismatch` で拒否した。対応表を部品ごとに持つようにして直した。例は `OneLink.lean` の `numbered`。誤って受理していたわけではない。

## 時間

ミリ秒。以前の接続は、接続時の推論と最後の監査の合計。

| 例 | 部品の検査 | 以前の接続 | いまの接続 | `yuta` 全体 |
|---|---|---|---|---|
| Ring | 390 | 309 | 7.6 | 1250 → 700 |
| Lending(Slips) | 233 | 126 | 3.9 | 480 → 293 |
| Lending(Slots) | 105 | 52 | 2.6 | 測っていない |
| Codegen | 測っていない | 測っていない | 測っていない | 84.7 秒 → 51.8 秒 |
| Frame(Direct) | 12 | 9.4 | 0.3 | 15 → 11 |

以前の接続の列は UK-H13 のときの測定で、核の比較を替える前の値である。部品の検査といまの接続の列は main f72244c の上での測定。全体の列は、main 03a122b の前後を比べた中央値。Codegen([yuta で書いたコード生成](../surface/yuta-codegen.md))だけは1回の測定。別の日や別の計算機の値とは比べられない。同じ行の前後だけを比べること。

## 監査を省いて失うもの

| 以前の根拠 | いまの根拠 |
|---|---|
| つないだ環境が `Env.audit` に通る | `Yuta.Metatheory.weaveSound`。型、使用量、停止、無矛盾性は同じように言える |
| 共有の根拠(`sharing requires evidence`) | `Yuta.Metatheory.weaveShares`。部品の検査が根拠を確かめ、射がそれを保つ |
| 接続の実装の誤りを、核がもう一度見つける | 実行する関数そのものについての定理と、`OneLink.lean` の監査 |
| 元の文との照合(Reread)、機械と核の計算の比較 | 変わらない |

`Env.audit` の成功を前提にする定理(`Yuta.Metatheory.checkedStrong`、`Yuta.ProgramEvaluation.Agreement`)は、つないだ環境には直接は使えない。停止と無矛盾性には上の `Good` の定理がある。実行機械が必ず結果を返し、核の計算と一致することは、今の接続の後の部品についても成り立つ(`Surface.Kernel.runs`、[1つの文脈](one-context.md))。

入力を読んで新しい型が要るときは、以前と同じく全体を監査する。

## 導入後に見つかった誤り

仕様が穴の上に書いた関数や補題(`reply(s) { let (r, t) = step(s); r }`)を、利用側と実装側の両方が使うと、正しいプログラムでも「two different meanings」と拒否していた。以前の接続は受理していた。穴しか知らない部品は `step` の中身を展開した形で持ち、実装側は名前や簡約後の形で持つのに、書き方の一致だけを見ていたためである。いまは、型は核の比較で、本体は定義を展開してから比べる。`weaveSound` と `weaveShares` は、この比較で証明し直した。乱数の反例探しと15個の例にはこの形がなく、別に書かれた `Tests/ecosystem.py` で見つかった。`Tests/OneLink.lean` の `shared` にも加えた。

## 分からないこと

- `Yuta/Surface/` が部品から作る対応(どの定義がどの穴を埋めるか、どの型が隠れているか)が、元の文の意図どおりかは証明していない。対応が誤っていても型は保たれる。意味は照合(Reread)が見る。

## 再現

```sh
lake build yuta weave-search research.SignatureWeaving
python3 Tests/one.py
lake exe one-link
.lake/build/bin/weave-search none 11 150000
.lake/build/bin/weave-search data 7 20000
```
