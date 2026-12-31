# UK-H24　`match` で型を返す(大きな除去)

2026-12-25。sanami さんの決定で、main の核に入れた。

**動機の値域を `Type₀` に限る条件は不要だった。** 任意の `Typeₗ` を許しても、強正規化、無矛盾性、型と使用量の保存、M1 の判定の完全性は、`sorry` なしで証明できる。

## 規則の変更

以前の除去は、動機の型を次の形に限っていた。

```text
P : Π (i : I). F i → Type₀
```

これを、宇宙の番号 `l` ごとの規則にした。`l = 0` が以前の規則なので、以前の導出はすべてそのまま残る。

```text
P : Π (i : I). F i → Typeₗ
```

検査器の変更は、`motiveTy` に `l` を足し、動機の型を計算した結果の末尾から `l` を読み取る `motiveLevel` を足したことだけ([Check.lean](../../Yuta/Kernel/Environment.lean))。データ型の欄と添字が `Type₀` に属する条件、Π と Σ の宇宙が `max` で決まる条件は変えていない。

## 反例の探索

証明の前に、危ない組み合わせを検査器に渡した。すべて期待どおりに拒否した([ReducibilityTests.lean](../../research/ReducibilityTests.lean))。

| 狙い | 例 | 結果 |
|---|---|---|
| 小さな型に大きな型を入れる | 欄の型を、計算すると `Type₀` になる `match` にする | 欄の型が `Type₁` に属するので拒否 |
| 循環する型を作る | 欄の型の `match` の中に、宣言中の型自身を書く | 未知の型として拒否 |
| 宇宙を下げる | `Type₀` を返す枝を `Type₀` への動機に置く | 型の不一致で拒否 |
| 資源を複製する | 資源になりうる `match` の型を、何度でも使える引数にする | 計算が止まった型は資源として扱うので拒否 |
| 偽の等式を否定に使う | `tt` と `tt` の間で、構築子の区別を使う | 拒否。`tt` と `ff` の間では受理 |

## 証明

| 定理 | 必要だった変更 |
|---|---|
| `Yuta.Metatheory.strongNormalization`、`Yuta.Metatheory.consistency`、`Yuta.Metatheory.canonicity` | 動機の解釈 `motiveAt` と除去 `eliminate` を任意の `l` で述べ直した。解釈はもとから全部の宇宙にあり、証明の筋は同じ |
| 型の保存、使用量の保存 `Yuta.Metatheory.multiSafety` | 規則の `l` を引き回すだけ |
| 署名の射 `Yuta.Metatheory.Morphism.typed` | 同上 |
| M1-N1 `Yuta.Decision.Total.complete` | 新しい証明が要る。動機の型の正規形から `l` を読めば足りることを、`Lands`(末尾の宇宙は計算で変わらない)で示した |
| M1-N2〜N4 `motiveForm`、`useMotive`、`auditedSchema`、`acceptIn_iff` | `l` について一般化した |
| UK4(実行と抽出) | 変更なしで通る |

使う公理は以前と同じ `propext`、`Classical.choice`、`Quot.sound`。`UKModel` の試験1件は「型を返す再帰は拒否する」を確かめていたので、受理と、枝の宇宙が違うときの拒否に書き換えた。

## yuta で書けるようになること

[例](../../Examples/Large.yuta)と[試験](../../Tests/one_limits.py)。

- `match e { }` が、型引数 `T` を含む任意の型の値を返す。`fn head[T](a: List[T], e: some(a) == On): T` を書ける。
- 互いに呼び合う関数が `Rose[T]` を返せる。`mirror` を書ける。
- 起こらない場合分けが資源を持っていてもよい。

等式の空の `match` は、左の構築子で `G → G`、他の構築子で `G` を返す `match` を作り、恒等関数を等式に沿って運ぶ。以前の、目標の形ごとに値を探す処理は不要になった。

型そのものを `match` で書く構文は、まだ付けていない。

## 欄の中の関数や組に自分自身を入れること

別の制限で、残している。

**関数の引数の側に自分自身が現れる型は、許してはいけない。** `Loop` を `(Loop → Empty) → Loop` という構築子を持つ型とする。登録の検査を飛ばして環境に入れると、残りの検査は `Empty` の閉じた項を受理する。再帰は使わず、場合分けだけで足りる(`ReducibleTests.lean` の `paradox`)。実際の入口は環境を監査するので、この項を拒否する。

次の形には、反例は見つかっていないが、証明もない。

| 形 | 見通し |
|---|---|
| 関数の結果の側だけに現れる `A → D` | 解釈は帰納的な述語のまま作れる見込み。ただし、帰納法の仮定が関数になるため、除去の計算規則、枝の配置、使用量の式、それらに依存する証明を作り直す必要がある |
| 組 `(D, D)` | 欄を2つに分ければ、今の核で書ける |
| `List[D]` | 今の `Yuta/Surface/` が、番号の付いた一つの型にまとめて変換している |

核の変更がどうしても要るのは1行目だけである。

## 保証していないこと

- 照合(`Yuta/Surface/Reread.lean`)の正しさは、以前と同じく証明していない。変換後の項を変えた1446件はすべて見つけた。起こらない枝だけの変更など、結果に影響しない29件は数えていない。
- 本番の検査器が受理することから M1 の統合判断が従うことは、以前と同じく未証明。

## 再現

```sh
lake build Research yuta Tests
lake build Research
python3 Tests/one.py
python3 Tests/one_limits.py
lake env lean --run Tests/OneReread.lean
```
