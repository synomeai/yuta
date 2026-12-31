# 呼び出し列と中間リストの除去

2026-12-30。[前回の Cross](Cross.md) と同じ Scoped バックエンドで比較。
研究用の `--strategy deforest` を追加した。既定の生成方式と yuta の型・構文は変更していない。

## 先頭だけ読む場合

[Flow.yuta](Flow.yuta) の pipeline は `first(change(xs))` を計算する。change は各要素の Box を反転し、first は先頭の Box を調べる。生成した処理を yuta で表すと次の形になる。

```yuta
fn pipeline(xs: Chain): Bit {
  match xs { End => Off; Next(b,t) => test(flip(b)); }
}
```

合成後の Next 分岐は尾部を読まない。先頭だけを処理するため、非空ならリストの長さによらず確保は3セル。
この例では一時的な Box とその子も作る。test がその引数を保持しないため、既存の領域管理で2セルを回収し、出力に1セル残る。
元の入力を構築するコストは測定外。

## 最後まで読む場合

[DeforestCases.yuta](DeforestCases.yuta) の full は、全ビットを反転した後で排他的論理和を取る。変換前は `parity(change(xs))`。変換後は次の計算に相当する。

```yuta
fn full(xs: List): Bit {
  match xs { End => Off; Next(x,t) => xor(flip(x),full(t)); }
}
```

尾部 t について、元の二段の計算が返す値と full(t) が返す値が一致する、という帰納法を使う。
尾部を変換したリストそのものはここで不要になる。消費側がそのリストを返す escapes は変換できない。

両方の判断に使うのは Machine の既存の再帰ビットとスロット。
`feed` は再帰フィールドの直後にその計算結果を渡すので、関数の本体には「尾部」と「尾部の計算結果」が別々の変数として既に存在する。
前者を利用できないようにして、後者に合成後の再帰結果を対応付ける。対応のないスロットを読めば変換を見送る。
先頭しか読まない場合は再帰ビットが false なので同じ仕組みで再帰も消える。

## 証明

- [Chain.lean](Chain.lean) の walk は単項呼び出しを内側から開く。各段で元の定義時の環境を復元し、Cross.spec と Cross.safe を再利用する。引数は変数か消去済みの値、それらを包む一段の組・構成子に限る。深さの予算内で任意段を扱える。共有する箱を複製する変換は見送る。
- [Deforest.lean](Deforest.lean) の nilRun、consRun、shortRun は既存の dispatchAt、feed、enter の定義を展開した計算規則。fuse は先頭の観察と畳み込みを同じ構造帰納法で扱い、分岐の合成条件 `Cut.Composes` を証明する。`pipeWith` はこの条件を直接呼び出しの保存に使う。一般の木では `Cut.through` が同じ条件を与える。candidateSafe は実際に変換が成功した直接呼び出しについて、元が成功すれば同じ評価深さで同じ値になることを示す。任意の有限長が対象。
- [Spine.lean](Spine.lean) の shape と typedSafe は Yuta.Typing.multiType、TypesWith.form、Holds から入力の形を導く。整合した宣言、空の第0行、フィールド二つで末尾が実行時に残る再帰フィールドの第1行、閉じた入力の型付けと値の対応が前提。先頭の型や添字は固定しない。実行時の形状検査は追加しない。
- [DeforestCost.lean](DeforestCost.lean) の twoSites は Fusion.boxes を使い、合成後の本体では元の二つの本体の合算から構築箇所がちょうど二つ減ることを証明する。End と Next がそれぞれ一箇所ずつ消える。呼び出す別関数の本体、ライブラリ全体のサイズ、動的確保数の証明ではない。

共通の前提は、先行定義の表と値が元の順に対応する Chain.Frames。再帰変換を見送った場合は Chain、Cross、Fusion の順で既存の処理を使う。合成した prepare_safe は十分な深さでの成功、agree は両方が成功したときの値の一致を示す。
全モジュールの置換や C への lowering、物理的な上書き・確保の正しさまでを一つの定理で示したものではない。

## 結果

```sh
sh research/AutoRegion/check.sh --deforest --sanitize
python3 -B research/AutoRegion/run.py research/AutoRegion/Flow.yuta Flow.pipeline --strategy deforest -o /tmp/pipeline.c
```

[fusion_tests.py](fusion_tests.py) は同じ入力で前回と今回の C を実行し、元の Machine の値と比較する。再帰例では入力の登録前に生成関数が構築する型を検査する。先頭のみを読む例では生成関数に尾部の読み取りがないことも検査する。

| 例 | 入力 | 前回の確保 | 今回の確保 |
|---|---|---:|---:|
| ChainCases.deep | 1件 | 3 | 0 |
| ChainCases.pairs | 1件 | 2 | 0 |
| ChainCases.shared | 1件 | 2 | 2 |
| Flow.pipeline | 長さ40、全要素 Box(Off) | 122 | 3 |
| DeforestCases.short | 長さ40、全要素 Off | 81 | 1 |
| DeforestCases.full | 長さ40、全要素 Off | 122 | 81 |
| DeforestCases.escapes | 長さ40、全要素 Off | 81 | 81 |

各リスト関数で長さ0〜5の全ビット列と長さ40の例を検査した。full の全64入力で長さ + 1 セル減った。残るのは要素や畳み込み結果の Bit の確保。Flow.duo のように組の下に独立の呼び出し列がある例は今回の直接呼び出しの対象外。
従来の525入力で 5,569 → 4,729、新規198入力で 2,229 → 1,260、合計723入力で 7,798 → 5,989。テスト集合の集計であり、速度や一般的な削減率は測っていない。

## 対応範囲

再帰部分は単項関数の本体が直接 `consume(produce(xs))` になる場合を対象とする。定義名には依存しない。
生成側は空と二フィールドの非空を同じ順に作り、尾部位置へ再帰結果を渡す形。消費側は対応する二行の先頭観察か右畳み込み。
要素の式や分岐本体の移動は変数、消去値、適用、構成子、組、引数のない分岐に限る。木、filter、複数の再帰生成器の合成は未対応。
