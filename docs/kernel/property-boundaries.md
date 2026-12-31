# 保存したい性質から境界を求める

[Design.lean](../../Yuta/Surface/Design.lean) は宣言を交換する実験とその正当性を、
[DesignTerms.lean](../../Yuta/Surface/DesignTerms.lean) は解を yuta の依存ペアにする処理を扱う。
[Tests/Design.lean](../../Tests/Design.lean) に実行可能な反例がある。
通常のビルドやキャッシュの判定規則は変更していない。

## 何を選ぶか

`study` の引数 `keys` は変更できる宣言を指定する。境界は `Request.pool` から選ぶ性質の集合である。
`Request.goals` には同時に保存する性質を並べる。どちらにも [Minimal.lean](../../Yuta/Surface/Minimal.lean)
の二種類の `Premise` を混在させられる。

| 性質 | 判定 | 限界 |
|---|---|---|
| `.definition k` | 名前解決済みの宣言を `Item.same` で比較する | 同じ呼び出し先の実装が変わる可能性がある |
| `.answer ⟨k,args⟩` | 両版の検査済みの呼び出しで出力文字列が一致する | 指定した入力と表示での比較。関数の外延的等価性や非公開状態の一致は導けない |

例えば `color` が Red から Green に変わっても、両方で `visible` が真なら、
`visible` の保持は `color` の保持よりも弱い。Blue では `visible` が偽になるとする。
`render` がこの真偽値だけを返すなら、`visible` の保持だけで十分であり、Blue への変更が必要性の証人になる。
ユーザー定義の観測関数を経由してこのような性質を指定できる。

## 実行例

```lean
import Yuta.Surface.DesignTerms
open Surface Surface.Recheck Surface.Recheck.Minimal Surface.Recheck.Design

def exampleSource := "Spec S {
  data B { L; H; }
  fn f: B { H }
  fn g: B { f }
  fn either: B { match f { L => g; H => H; } }
}"

#eval show Err _ from do
  let a ← edit [] [("example",exampleSource)]
  let ⟨q,d⟩ ← infer a.2 "S.either"
  let cert ← d.certificate
  return (d.samples.length, boundaries q d.samples, cert.source)

#eval show Err _ from do
  let a ← edit [] [("example",exampleSource)]
  let q : Request := ⟨[.definition "S.g", .answer ⟨"S.g",[]⟩],
                       [.answer ⟨"S.either",[]⟩]⟩
  let d ← study a.2 ["S.f","S.g"] q
  return (boundaries q d.samples,
    (witness q d.samples [.answer ⟨"S.g",[]⟩] (.answer ⟨"S.g",[]⟩)).map (·.edit))
```

`infer` は観測点から到達できる、引数なしの閉じた単相関数を集め、各々の宣言の一致と答えの一致を候補にする。
例では f と g のそれぞれについて、元の本体を残す、L にする、H にする、の三通りを試す。
9 編集のうち、f を L にして g の本体を残すと、g の宣言は同じでも g と either の結果は L になる。
したがって一つ目の例の極小解は「f の宣言」「f の答え」「g の答え」の三案である。
二つ目では「g の答え」だけが残る。`[[]]` は仮定なしで十分、`[]` は候補不足を表す。

## 抽象化をどう検証するか

1. `introduce` は新しい引数の番号を先頭に確保し、既存の局所変数をずらす。
   `restore_body` は任意の解決済み式について、この改名の逆操作で元の式が復元されることを示す。
   パターン、型引数、依存する引数、局所束縛も対象に含む。
2. `lift` は新しい引数を導入し、`Resolved.apart` と `Resolved.write` で名前を書き戻す。
   再解決した結果が意図した宣言と一致しない場合は拒否する。生成したプログラムは空の履歴で検査する。
3. `edits_iff` は、各宣言の元の定義をそのまま残すか、その型の引数なしのコンストラクタに置き換える全組み合わせを列挙することを保証する。
   `verify` と `Session.change` で各版を検査する。型エラー、観測失敗、置換した値の不一致を探索から黙って除外しない。
4. `Study.generated` は検証した射影を実際の変換結果に結び付ける。`Study.faithful` は、射影を伴う検証に成功した場合、
   全編集で新しい版の観測結果と、各宣言の新しい値を抽象化した関数に渡した結果の双方が成功し、一致することを示す。
   元の値を渡すと `g := f` のような間接依存を見落とす。

この最後の保証は対象領域を全数検証した変換ごとの定理である。
構文の可逆性だけから意味の保存は従わない。例えば `client := indirect(g)` で
`indirect(b) := f` とすると、client の本体だけを抽象化しても indirect は旧版の f を読む。
f を H から L にすると、元のプログラムは L、射影は H を返す。`infer` はこの不一致を報告する。
`study` で最後の引数を省略すると、射影を使わず具体的な編集を検査して境界を求められる。

## 証明の範囲

`Study.minimal_iff` は探索結果への所属と、実際の再検査結果について述べた `Preserves` の包含極小性を結び付ける。
`Study.necessary` は各仮定について、ほかの仮定を満たし目標を破る検査済み編集の存在を示す。
`witness` はその例を取り出す。目的が f OR (g AND h) のとき、基準値が全て真なら
{f} と {g,h} の双方が極小となる。要素数だけでは解を選ばない。

`buildPlans` は有限列挙型を引数に取る関数に対し、基準入力のどの成分を保つかを探索する。
生成された依存ペアは、境界 c、c を満たす全入力に対する元の関数の結果の等式、
および c の各要素を外すと等式が崩れる証人を含む。
`Study.certificate` は編集の表に対して同じ形の項を生成する。
後者の yuta 命題は表について述べる。元のプログラムとの対応は Lean 側の検証が担う。
生成時に全行の目標と各単独条件の値を再実行し、表と照合する。
両経路で yuta の `certify` を通し、`Design.boundary0` などでマスクを取り出して解との一致も検査する。

対象は空でない有限列挙データ型で、任意の本体への交換、再帰データ、多相実装、線形資源全般の完全探索は扱わない。
全編集数は各型の値の数に 1 を加えたものの積になる。さらに仮定の部分集合を探索するため、小さな研究例向けである。
