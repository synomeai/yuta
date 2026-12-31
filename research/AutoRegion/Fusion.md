# 構築の直後に分解する箱を消す

2026-12-30。領域を決める前に、既存の計算規則を一回の下から上への走査で適用する。
[Destination.yuta](Destination.yuta) の both は次の形に簡約できる。

```yuta
(x, match y { Off => On; On => Off; })
```

前の方式では二つの Box の格納先を一つのビットで決め、片方だけを捨てられなかった。
どちらも外側の Box をその場で分解するので、最初から x と y を渡せる。
残る確保は反転した Bit と結果の組の二つ。領域のビット数も実行時の管理情報も増えない。

## どこまで証明したか

[Fusion.lean](Fusion.lean) の二つの層で、同じ計算規則をそれぞれ確認した。

- 依存型付きの項では、既存の整合性と型付けを仮定する。sourceRow は Red.iota と dispatch から、選んだ行に再帰結果が不要なら一歩で分岐への順次適用になることを示す。sourcePair は Red.pair の右、左の順の代入を使う。いずれも Yuta.Typing.parallelType により元と同じ型を持つ。
- 消去後の Machine では、knownRow が feed の列を普通の関数適用に置き換える。splitPair は組を作る代わりに二つの即時束縛で同じ環境を作る。式を使用箇所にコピーしない。たとえば shared では二度読む子を一度だけ作る。既存の Optimize の規則によって未使用の計算は消えることがある。
- prepare_safe は元の環境と引数値を固定し、指定個数をすべて渡した呼び出しが成功すれば、変換後も十分な評価深さで同じ値になることを示す。prepare_agree は任意の深さで両方成功した場合の一致。失敗の保存、環境全体の一括変換、型消去との可換性、生成 C の正しさまでは主張しない。

組と幅2以下の構成子では同じ評価深さで足りる。幅 k の行は最大 max(0,k−2) 段を追加する。
[FusionCost.lean](FusionCost.lean) の triple は深さ3で成功した式が変換後に深さ4を要する例。
一箇所あたりの追加許容量 d を 0 にすると幅3以上は見送る。走査深さ h で全体の追加上界は h × d。
試作では最大フィールド数から d を決める。これは証明用の上界で、C のスタック量や実行時間を表さない。

reduceCost は新規の局所規則が式を変えれば構築箇所が厳密に減ること、prepareCost は既存規則を含む全体で増えないことを示す。
これは未選択の分岐も含む構文上の node と pair の数。動的な確保数は別に測る。

## 同じ Scoped バックエンドでの比較

```sh
sh research/AutoRegion/check.sh --fusion --sanitize
python3 -B research/AutoRegion/run.py research/AutoRegion/Destination.yuta Destination.both --strategy fused -o /tmp/both.c
```

[fusion_tests.py](fusion_tests.py) は同じ入力について両方の C を実行し、元の Machine の値と比較する。
入力セルを除いた1入力あたりの確保数を示す。

| 関数 | 入力数 | 変換前 | 変換後 |
|---|---:|---:|---:|
| Destination.both | 4 | 4 | 2 |
| Destination.inspect | 2 | 2 | 1 |
| Destination.caller | 4 | 1 または 3 | 1 または 3 |
| FusionCases.wide | 8 | 2 | 1 |
| FusionCases.shared | 2 | 3 | 2 |
| FusionCases.nested | 2 | 2 | 0 |
| FusionCases.linear | 2 | 1 | 0 |
| FusionCases.splitPair | 8 | 1 | 1 |
| FusionCases.exposed | 8 | 3 | 1 |

単純な splitPair は変換前に既に簡約済み。exposed は引数のない構成子の分岐を選ぶことで初めて組が露出する。
both は全入力で出力セル数とピークも 4 から 2 に減り、生成関数に Box もフィールド読み取りも残らない。
表の40入力で 88 → 46、従来の467入力で 5,523 → 5,523、合計507入力で 5,611 → 5,569。速度や一般的な削減率は未測定。

## 境界と次の検証

選択行に再帰結果が必要な場合、分岐が欠けた場合、幅が合わない場合は局所規則を適用しない。
走査は既存の Optimize.descend に合わせ、分岐本体や単独のクロージャの内部を一般には書き換えない。
既定の生成方式も変更していない。

次は caller のように、箱を作る側と読む側が関数境界で分かれる場合を調べる。
mixed は分岐によって入力の箱そのものを返すので、入口で一律に捨てることはできない。
まず既知の呼び出し一つで即時束縛を保ったまま分岐を露出し、箱が必要な経路だけで構築できるかを確かめる。
