# 以前の例の行き先

2026-12-25。以前の書き方の例を[一つの言葉](../language.md)に書き直した結果。新しい例は [Examples](../../Examples) にある。以前の例は外した。以前の構文の例(B26〜B64D、P1、Lending、Toolchain など)はタグ `archive/yuta-old`、旧核だけで動いた例(A4〜A7、B0、B1、VerifiedBuffer、B62Lib の部品、`.yutap`)はタグ `archive/old-kernel` で読める。

## 比べ方

型と場合分けで書いた例は、一時的な変換ツールで書き直した。Spec と Impl の組ごとに、次の二つを確かめた。

1. 新しい `yuta` が仕様の法則を全部受理する。証明は書き直した。
2. 各関数に小さい入力を最大14個ずつ渡し、以前の処理系と新しい処理系の結果が同じになる。

| 組 | 数 | 結果 |
|---|---|---|
| そのまま比べられた | 56 | 968回の実行結果がすべて一致。法則123個もすべて証明できた |
| 以前は拒否、今は受理 | 7 | Probes(`Examples/Toolchain/Probes`) の「書けなかった形」6つと、貸し出しの素直な書き方。新しい例は [Words](../../Examples/Words.yuta) と Lending(main 0f47e5f まで。今は [Loans](../../Examples/Loans/Spec.yuta))。値の複製と破棄は、`data` では許し、`type` では拒否する |
| どちらも拒否 | 1 | 対の中の値に対する再帰。引数を二つに分ければ書ける([Words](../../Examples/Words.yuta) の `join`) |
| 変換ツールの対象外 | 9 | 別のフォルダの Spec を使う、専用の構文 `Batch` を使う、など。下の表のとおり手で書き直したか、同じ内容の例がある |

## 手で書き直したもの

| 以前の例 | 新しい例 |
|---|---|
| 型の引数を持つ交換、回転(A4、B0、B1、B62Lib) | [Generic](../../Examples/Generic.yuta) |
| 権限と、拒否された後の再試行(A5〜A8) | [Guarded](../../Examples/Guarded.yuta) |
| 相手に頼む処理と再送(Retry、Environment) | [Handler](../../Examples/Handler.yuta) |
| 部品の合成による整列(B31、B32) | [Sort](../../Examples/Sort/Spec.yuta) |
| ページの割り当て方の違う3部品(B43B) | [Policy](../../Examples/Policy/Spec.yuta)。「許される動き」を法則にした |
| 模型との対応を操作列に広げる補題(B64、B64D、Boundary) | [Machine](../../Examples/Machine/Spec.yuta) |
| 貸し出しの変種(Lending/Variants) | [Shelf](../../Examples/Shelf.yuta)。会員の型だけを変えた例は `Tests/one.py` |
| 書きかけの実装(B41〜B43) | [Draft](../../Examples/Format/Draft.yuta) |
| リングバッファと操作列(P1、B60〜B63) | Ring(main 0f47e5f まで。今は [Bounded](../../Examples/Bounded/Spec.yuta))、[History](../../Examples/History.yuta) |

## 書き直していないもの

- 型理論の項を直接書いて、古い核の規則を調べた例(Self、Zero、Link、VerifiedBuffer、Completion、Exchange、Environment の一部)。言葉としての機能は上の例にある。どれも外した。タグ `archive/before-release` で読める。
- 仕様からの生成、仕様の比較、交換の例。機能は作り直した。例は [キューの交換](../../Examples/Queue/Move.yuta) と [Tests/search.py](../../Tests/search.py) にある。

## 書き直して見つかった処理系の誤りと不足

| 見つかったこと | 直し方 |
|---|---|
| 中身を隠した型の等式やリストが、部品をつなぐと別の型として扱われ、正しいプログラムが拒否された | つなぐときに、隠した型を埋めた型に読み替えてから同じ型を探す |
| 構築子のない型の値から結論を出せなかった | 場合が0個の `match` を認めた |
| `a == b -> C` を括弧なしで書けなかった | 構文解析を直した |
| 書きかけの所が2回表示されることがあった | 組み立てをやり直すとき、1回目の結果を捨てる |
| 中身を隠した型を、ないはずの構築子で場合分けし、その中で自分自身を呼ぶか穴を残すと、使う側だけの検査で偽の法則が合格した(部品とつなぐと拒否される) | 構文の側と、できた項の検査の[二重で止める](../language.md#中身を隠した型) |
