# 消した文書と、残す結論

2026-12-25 に、今の核、`Yuta/Surface/`、証明、手順のどれも説明していない文書を消した。旧核 `YutaCore` や以前の構文での開発記録、終わった計画が中心である。直前の状態はタグ `archive/old-docs` にある。

```sh
git show archive/old-docs:docs/b32h.md      # 1つ読む
git ls-tree --name-only archive/old-docs docs/   # 一覧
```

ほかの文書に `docs/b32h.md` のようにリンクなしで書いてあり、`docs/` にないものは、このタグで読む。文書が使っていたコマンドを動かすときのタグは [外したコマンド](removed-commands.md) にある。

2026-12-26 には、最初の核の記録(`docs/m0.md`、`docs/k2.md`、`docs/k3.md`)も消した。タグは `archive/before-release`。

以下は、題材や核が変わっても使える結論と反例。「Lean」の列は証明の場所。main にあるが、旧核に依存する `Tests/Evolution.lean`、`research/CoreContracts.lean` だけは、2026-12-26 に旧核と一緒に main から外したので、タグ `archive/before-proof-cleanup` で読む。空欄は、タグの文書にだけ根拠がある。

## 仕様と補完

| 結論 | 反例または理由 | Lean | 文書 |
|---|---|---|---|
| 2つずつの検査では、3つの間の約束を復元できない | `a xor b = c` は、どの2つを見ても全部の組を許す | `ToolchainContract` の `parity` | b42bf |
| 複数の穴の候補を、穴ごとの一覧にすると相関を失う | 「左右が等しい」は、両方 true でも両方 false でもよいが、混ぜると違反する | `JointRows` の `factor` | b32d-pilot、b42 |
| 正解を1つ選ぶことと、許される解を全部残すことは違う | 等しい2入力だけ値を返す仕様。左だけ、右だけなら捨てられるが、両方は捨てられない | `ResidualPlan` の `incompatibleCuts` | b32h |
| 途中で消した情報量だけでは、後段の費用を評価できない | 区別の数が最少のビットから選ぶと、最善の倍のビットが要る例 | | b32h |
| 推論した仕様は振る舞いの記録で、意図の証拠ではない | 正しいが別の目的の部品からも、それ自身に合う仕様が作れる | | b32k、a76 |
| 実装の記述 `D` の証明だけで交換契約 `C` を保証できるのは、`D` を満たす実装が全部 `C` を満たすとき。`D` が実現できないと空虚に成り立つ | | | a713 |
| 最後のファイルだけを見る仕様は、途中の経路を約束できない | 権限を保ち続けた編集と、失って復旧した編集が同じ結果になる | `OpenCorrectness` の `forgottenHistory` | b42a |
| 決定を取り消せるようにするには、人が選んだものと推論したものを分けて残す | 完成品が同じでも、取り消した後の候補は9通りと6通りに分かれる | | b44、[open-program](../design/open-program.md) |
| 1つの穴には1つの解を割り当て、使用量は使う場所ごとに数える | | | b32k |
| 記号が一致しないだけでは、反例とは言えない | 値が1つだけの型では、左右を交換しても同じ | | b61d-evidence |

## 交換、移行、復旧

| 結論 | 反例または理由 | Lean | 文書 |
|---|---|---|---|
| 新しい書き手と読み手が互いに合うだけでは、古いデータを読めるとは言えない | 両方を反転した組は往復に成功し、交差した組は失敗する | [三世代の例](../design/component-boundary.md) `Tests/Evolution.lean` | b44af |
| 最後の状態だけの一致では、拒否の途中の壊れを見逃す | 一度目の拒否で順序が逆になり、二度目で戻る保存先 | | k103 |
| 確定した要求の記録も、データと一緒に残す | 記録だけを失うと、再送で二重に追記する | [WorldRecoveryRetry.lean](../../research/WorldRecoveryRetry.lean) の `duplicateAfterLoss` | k102 |
| 拒否は、何もしなかったこととは別の応答にする | 満杯で断られた値を返さないと、投入しなかった場合と区別できない | | b62-pre |
| 世代の照合だけでは、複製した状態の二重の確定を防げない。正本は1つにし、照合と更新を分けずに行う | 取消要求中の状態を複製し、片方で確定、片方で失効させる | | b57 |
| 外から渡された未検査の関数には、資源の保存を仮定しない | 引数を捨てて、捕まえていた値を返す関数 | | b64-derive |

## 資源と計算

| 結論 | 反例または理由 | Lean | 文書 |
|---|---|---|---|
| 分岐の使用量を先に区間へまとめると、分岐の間の相関を失う | 必ず1回使う二択が `[0,ω]` になる | `ResourceAI` の `bestProduct` | resource-ai、branch-review |
| 元の子と再帰の結果を、独立した2つの資源と見なさない | 何もしない畳み込みでは、両方が同じ値になる | | b23c |
| 1回だけの値を、繰り返す枝に捕まえさせない | 木の空の葉ごとに同じ値を配ってしまう | | data-types |
| 証明のために子をたどることと、実行時に子の所有権を渡すことは、別の選択である | | | b64-elimination |
| 型だけが合う置換と、部品の結合に使える置換は違う。消費0の位置にも、共有の条件が要る | | `research/CoreContracts.lean` | core-review |
| 別々に合流する計算規則を足し合わせても、合流するとは限らない | 同じ記号を、片方は真、片方は偽に計算する | | b22-extension |
| 宣言から決まるのは、構築の形と一段の分解まで。どの子で再帰するかは、別に受け取って照合する | 子の数と幅が同じで、再帰する位置だけが違う2つの指定 | | b52、b53gl |
| 閉じた試験だけでは、開いた部品の保証は決まらない | | | kb-results |

## 核の設計で参考にした先行研究

- Atkey, [The Syntax and Semantics of Quantitative Type Theory](https://bentnib.org/quantitative-type-theory.html)。変数ごとの使用量を判断に持つ。`yuta` には、消去されても1回使う権限があるので、実行時の回数だけでは線形な義務を表さない。
- Abel, Danielsson, Eriksson, [A Graded Modal Dependent Type Theory with a Universe and Erasure, Formalized](https://www.cse.chalmers.se/~nad/publications/abel-danielsson-eriksson-graded-type-theory.pdf)。型付けと使用量の判断の分離、置換での使用量の扱い。

どちらも、証明をこの核へ適用してはいない(以前の kernel-direction)。強正規化の先行研究は [UK の証明](../kernel/uk-normalization.md) にある。

## 以前の `principles.md`

論理核が何を仮定し何を導くかを、試作核 K2 について説明していた。使用量の要求を任意の追加使用の下で区別するには、少なくとも5つの区別が要るという結果は、Principles.lean の `minimal` に残る。今の [yuta の原則](../principles.md) は別の内容である。
