# 関数に渡す箱を、必要な分岐だけで作る

2026-12-30。[前回](Fusion.md) の局所簡約の前に、既知の関数の直接呼び出しを一段だけ開く。
[Destination.yuta](Destination.yuta) の例では、次の呼び出しに必要な処理が分岐ごとに異なる。

```yuta
fn caller(b: Bit, y: Bit): Box { mixed(b,Box(y)) }
```

今回の変換後の処理を yuta で書き直すと次のようになる。

```yuta
fn caller(b: Bit, y: Bit): Box {
  match b {
    Off => Box(y);
    On => match y { Off => Box(On); On => Box(Off); };
  }
}
```

Off では元の箱を返すので、そこで初めて作る。On では箱を分解した結果が y だと分かるため、
y を直接見る。入力の箱を作ってから再利用できるかを判定する処理も不要になる。

## 実装と証明

[Extract.lean](Extract.lean) では既存の検査証拠から得た引数の個数を使う。
先行定義の変換前の Machine.Code を本来のスロット順に保持する。追加情報はコンパイル中だけ使う。
[Cross.lean](Cross.lean) の処理は次の三つに分かれる。

1. resolve で直接呼び出しの引数を集める。既にある引数スロット、消去済みの値、それらをフィールドに持つ深さ一段の構成子か組だけを許す。構築が一つもないときは開かない。
2. peel で関数や分岐の束縛を順に開き、仮引数と呼び出し元の式をリストで対応付ける。spec で既知の構成子を分解するときは、そのフィールドを同じ方法で渡す。未知の引数に対する分岐は全行が引数なしのときだけ残せる。
3. 構築式をそのまま返せるのは各分岐の返り値の位置だけ。二つの子に同じ箱を埋め込む必要があれば変換全体を見送る。最後に前回の Fusion.prepare を適用する。

元の評価は引数の箱を必ず作る。変換後は必要な経路だけで作る。この差を次の定理で扱った。

| 定理 | 内容 |
|---|---|
| peeled | Machine.feed による順次適用と、引数の束縛を開いた環境での評価を結ぶ |
| safe | 対応表の各式が元の値を表すなら、特殊化した本体は元の成功値を保つ |
| extend | 元の定義を評価して表を延長すると、既知の関数と実際のクロージャの対応 Linked が保たれる |
| link_safe | Linked の下で、全引数を渡した呼び出しが深さ n で成功すれば、変換後は深さ 2n で同じ値を返す |
| prepare_safe、agree | 前回の局所簡約を合成しても 2n + 走査深さ × 局所追加上限 で成功する。両者が成功する場合は深さによらず一致する |

評価深さは Lean の評価器用の十分条件。C のスタック消費や処理時間の比ではない。
呼び出し元と呼び出し先の環境は異なってよい。対応表にない自由変数、未飽和の関数、外に逃げる関数、
再帰結果の必要な行、さらに別の関数を呼ぶ本体には踏み込まない。
型検査済みのコードを対象に、消去後の Machine の計算規則から直接証明した。
全モジュールを一括変換した後の環境同士の対応、変換後の依存型付きソースの再構成、C のメモリ安全性はこの定理に含まない。

[CrossCost.lean](CrossCost.lean) の cost は、子の構築数を足し、分岐では最大を取る構文上の尺度。
specBound は結果を返す位置でだけ最大1個の追加を許す。resolveBound は特定した呼び出し先の本体に対し、変換後の上界が本体の値 + 1 以下で、元の引数群には少なくとも1個の構築があることを示す。
したがって、この尺度では特殊化によって本体と引数の合算を超えない。各分岐の合計コードサイズや、上書きを考慮した動的確保数についての定理ではない。

## 実測

```sh
sh research/AutoRegion/check.sh --cross --sanitize
printf 'Off\tOn\nOn\tOff\n' | python3 -B research/AutoRegion/run.py research/AutoRegion/Destination.yuta Destination.caller --strategy cross --test --sanitize
```

同じ Scoped バックエンドで前回の fused と今回の cross を比較した。数値は入力セルを除く1入力の確保数。
先頭の二行は分岐ごとに記した。

| 関数 | fused | cross |
|---|---:|---:|
| Destination.caller の Off | 1 | 1 |
| Destination.caller の On | 3 | 2 |
| Flow.shared | 3 | 2 |
| Flow.siblings | 2 または 3 | 1 または 2 |
| Flow.pairCall、Flow.local | 2 | 2 |
| CrossCases.direct、wide、project | 1 | 0 |
| CrossCases.empty | 2 | 1 |
| CrossCases.sharing | 2 | 2 |

Flow.pairCall と Flow.local では以前の1回の上書きが消えた。元から箱を出力に再利用できていたので、構築を一つ消しても確保数は変わらない。
sharing は箱を二つのフィールドで共有する。複製を避けるため元の呼び出しを維持する。再帰を含む Flow.drainCall もそのまま残る。

[fusion_tests.py](fusion_tests.py) で従来507入力が 5,569 → 5,563、新規18入力が 22 → 6、合計525入力が 5,591 → 5,569。
生成 C の値を元の Machine と照合し、対象例で関数呼び出しと箱のフィールド読み取りが消えることも検査した。
再帰処理が多い既存例での改善は限られる。次の候補は Flow.scratch のような短い呼び出し列で、同じ対応表をもう一段だけ合成すること。
