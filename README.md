# yuta

[研究・開発索引](docs/index.md) · [数学的な研究から本体設計へ](docs/math.md)

yuta は、大きなソフトウェアの部品を一つずつ交換しながら、必要な性質が今も成立するかを確かめるための言語です。

たとえば、保存したデータを読み戻せることを保証したいとします。新しい書き込み処理を導入しても、以前のデータは読める必要があります。そこで旧版と新版の書き手に同じ仕様を適用し、読み手を共有します。

| 役割 | この例で書くこと |
|---|---|
| Spec | 書いた値を読み出すと元に戻るという法則 |
| Impl | 旧版の書き手、新版の書き手、共通の読み手 |
| Proof | 選んだ書き手と読み手の組ごとに法則が成り立つ根拠 |

新版の書き手だけを変更したとき、旧版の証明が変更箇所に依存しなければ再利用したい。読み手を変更したときは両方の証明への影響を調べたい。どちらの場合も、最初から検査したときと同じ判定を得ることが目標です。

## 使う

Spec、Impl、Proof を同じ言葉で書きます。[書き方](docs/language.md)に、例と制限をまとめています。

~~~sh
lake build yuta
d=Examples/One/Format
# 仕様、実装、証明を検査する
.lake/build/bin/yuta $d/Spec.yuta $d/Direct.yuta
# 検査してから実行する
.lake/build/bin/yuta $d/Spec.yuta $d/Direct.yuta --run upgrade 'Cons(V1, Cons(Data, Nil))'
# Ok(Cons(V2, Cons(Data, Nil)))
# 別の実装に交換する
.lake/build/bin/yuta $d/Spec.yuta $d/Rebuild.yuta --run upgrade 'Cons(V1, Cons(Data, Nil))'
# 書きかけの所に、何が使えて何が要るかを見る
.lake/build/bin/yuta $d/Spec.yuta $d/Draft.yuta
~~~

## 以前の書き方(`yuta-old`)

ここから下は、統一する前の書き方の記録です。コマンドは `yuta-old` です。仕様からの生成(`yuta-gen`)、動いている状態の交換、二つの仕様の比較、候補の探索は、まだこちらにしかありません。古い核と一緒に外す予定です。

[部品を交換して実行する](docs/p0.md) には、利用側の仕様と現在・候補の実装を渡します。候補が要求を満たすと確認できた場合だけ、その候補で実行します。

~~~sh
lake build yuta-old
.lake/build/bin/yuta-old exchange Examples/B60/Spec.yuta Examples/B60/Impl.yuta Examples/B61/Impl.yuta --run step 'Pop(Full1(C,B))'
~~~

[P1 の帰納証明](docs/p1.md) では、任意の正容量と有限操作列について、FIFO の順序・全応答・資源収支を検査します。次の例は容量1のバッファに A を投入して取り出します。

~~~sh
.lake/build/bin/yuta-old verify Examples/P1/FIFO.yuta Examples/B63/Ring.yuta Examples/P1/Proof.yuta run 'Get(Put(Begin,A))'
~~~

## AI エージェントと開発する

Spec・Impl・Proof はすべて AI に書かせられます。利用側は守りたい法則と、その意味を決める依存先を別に保持し、提案された実装をその基準で検査します。[B4.0 の設計と実験](docs/b40.md)では、入口の仕様を一字も変えずに整列の結果が逆転する例を確認できます。

書きかけの分岐に `?rest` と書くと、`yuta goals SPEC IMPL` で期待型と、残り一回使う必要がある入力を確認できます。[B4.1 の実例と再検査](docs/b41.md)

[複数の穴を扱う B4.2](docs/b42.md) では、式と証拠を同時に選べる組を表示します。`--set` で式を、`--binding` で証拠の方式を指定すると、残る候補を確認できます。

[yuta draft](docs/b44.md) で、式や証拠の提案を試し、決定 ID を指定して採用・撤回できます。明示した決定だけを保存し、再開時に元の草稿から検査し直します。

[yuta compare](docs/b45.md) で有限の整列仕様と依存先を比較し、以前の証明を使えるか、新しい組合せが旧保証を守るかを調べられます。

[B4.3 の局所補完](docs/b43.md) では、候補の組を一つ選び、実装と証明をまとめて検査します。容量1のキューへの投入と取り出しを例に試せます。

## 仕様だけから実装と証明を作る

[入力する仕様](Examples/B30/Format.yuta) に、変換が成功する条件と失敗時に返す原本を書きます。構築子の等式で指定できる範囲で、実装と証明を一緒に生成できます。[二実装の比較と制限](docs/b30.md)

```sh
lake build yuta-old yuta-gen
d=$(mktemp -d)
s=Examples/B30/Format.yuta
.lake/build/bin/yuta-gen "$s" "$d/out"
.lake/build/bin/yuta-old verify "$s" "$d/out/Impl.yuta" "$d/out/Proof.yuta" upgrade 'Cons(V1, Nil)'
```

[結果の条件だけを指定して部品の合成順を探す例](docs/b31.md) では、同じ部品から要求に応じて異なる実装と証明を生成します。

[局所証明を合成する例](docs/b32b.md) では、全入力を列挙せずに可変長列の変換や並べ替えの証明を作ります。

[中間仕様を逆算する例](docs/b32c.md) では、最終仕様と後段から必要な場合分けを導き、実装と証明を生成します。

## 自分のプログラムを実行する

[自然数・リスト・木の例と実行手順](docs/data-types.md)

[B1 の使い方](docs/b1.md)に沿って、仕様と実装を .yuta に、実行する関数と提供者の選択を .yutap に書けます。

```sh
lake build yuta-old
.lake/build/bin/yuta-old check Examples/B1/rotate.yutap
.lake/build/bin/yuta-old run Examples/B1/rotate.yutap 1 2 3
# (2, (3, 1))
```

[帰納型の使い方](docs/b26.md)では、自分で定義した型に対して case と fold を実行できます。

```sh
.lake/build/bin/yuta-old run Examples/B26/Double.yuta 'Succ(Succ(Zero))'
# Succ(Succ(Succ(Succ(Zero))))
```

## 提供者を選ぶ前に検査する

[B0](docs/b0.md) では交換の法則を仮定して、二度の交換で元に戻ることを検査できます。提供者の実装と証明は後で選択できます。

```sh
lake build yuta-old
sed 's/^from Flip.*/from Flip/' Examples/B1/restore.yutap > Examples/B1/open.yutap
.lake/build/bin/yuta-old check Examples/B1/open.yutap
# checked Spec.Flip -> Spec.Restore; requires Spec.Flip: [flip, law]
```

## 現在の開発目標

[B6.0　yuta だけでリングバッファを作る](docs/b60.md)。容量 2 の一操作を既存の CLI で検査・実行できる。[B6.1b](docs/b61b.md) で通常本体・case・fold から宣言済みの関数を呼べるようになった。[UK1.1 / B6.1c](docs/uk11.md) で内部関数を追加し、公開仕様を保った分割実装を実行できる。[B6.1d](docs/b61d.md) では元の公開仕様と証明をそのまま使い、分割実装を検証できる。[B6.1e](docs/b61e.md) から帰納型の構築子等式では Proof を省略できる。自動証明で残った要求は型付き JSON で受け取れる。

```sh
lake build yuta-old
d=Examples/B60
.lake/build/bin/yuta-old verify "$d/Spec.yuta" Examples/B61/Impl.yuta --run step 'Pop(Full1(C, B))'
.lake/build/bin/yuta-old verify "$d/Spec.yuta" "$d/Impl.yuta" "$d/Proof.yuta" step 'Pop(Full1(C, B))'
# Taken(One0(C), B)
```

[B6.2a〜e](docs/b62.md) では、[リングバッファ](Examples/B62/Ring.yuta) に初期状態と操作列を渡せる。満杯時に返されたページだけを再投入する例も、同じ step を使う。

```sh
.lake/build/bin/yuta-old run Examples/B62/Ring.yuta run 'Batch(Empty0, Push(A), Pop)'
# Batch(Empty1, Stored, Taken(A))
.lake/build/bin/yuta-old run Examples/B62/Ring.yuta retry 'Batch(Full0(A,B), Push(C))'
# Batch(Full1(C, B), Handled(Busy), Taken(A), Stored)
```

## 以前の計画

[実用版の計画案](docs/practical.md) は、提供者を決めずに利用側を検査するところから、別の人の実装を受け取って旧データを変換するところまでを扱います。今の処理系で動く例と、今後追加する機能を区別しています。

## 本体開発の現在地

A0 で[基本設計](docs/architecture.md)と[開発計画](docs/plan.md)を決定しました。[A1.3](docs/a13.md) で型付けに資源使用と消去の判断を加え、受理された項の使用量と計画の一意性を証明しました。[A1.4](docs/a14.md) で型付き置換と資源判断を統合しました。[A2](docs/a2.md) で検査器を実装し、成功から受理条件を導く証明を追加しました。[A3](docs/a3.md) で同じ利用側に異なる実装を結合し、結合後の受理を証明しました。[A4](docs/a4.md) で Spec・Impl・Proof を別ファイルに記述できるようになりました。[A5](docs/a5.md) では権限の返却と拒否後の再試行を yuta で検査しました。[A6](docs/a6.md) では配布した二セル更新を別プロセスで再検査して実行できます。[A7](docs/a7.md)(生成のコマンドは[外した](docs/removed-commands.md))では仕様から実装と証明を生成し、拒否条件が抜けた場合の反例も調べられます。[A7.6〜A7.12](docs/a76.md) では既存の実装から法則と証明を抽出し、再生成した実装で旧データを読み書きしました。[A7.13〜A7.18](docs/a713.md) では証明義務から生成候補を絞り、複数の実装に共通するセル間の関係を調べられます。[A8](docs/a8.md) で独立した利用側から、保存形式の移行・実装交換・応答消失後の照会を試せます。本体の正式リリースはまだありません。

本体と単体試験は `lake build YutaCore YutaCoreTests YutaCheck YutaCheckTests YutaLink YutaLinkTests`、K10.Zero との対応証明は `lake build YutaCoreCompare` で検査できます。

## A6 で二セル更新を試す

```sh
lake build yuta6
d=$(mktemp -d)
.lake/build/bin/yuta6 pack Examples/A6 "$d/package"
.lake/build/bin/yuta6 init "$d/state" 7 8 9 12 37
.lake/build/bin/yuta6 run "$d/package" "$d/state" 7 8 9 retry 45
```

[実行と配布の説明](docs/a6.md) に、受け取り側が照合する内容と実行環境に残る前提をまとめました。

## A4 で仕様と実装を検査する

```sh
lake build yuta-old
.lake/build/bin/yuta-old check Examples/B1/flip.yutap
```

[記法と実装交換の例](docs/a4.md) には、実装を必要としない証明や複数の操作をまとめて証明する例もあります。

## 試作で最初のプログラムを実行する

```sh
lake exe yuta check Examples/Swap.yuta
lake exe yuta run Examples/Swap.yuta 12 37
# (37, 12)
```

[K10.0 の使い方と制限](docs/k10.md)に、型と線形性を検査する三つの例があります。[K10.1](docs/k101.md) では同じ型の引数の交換を法則で確認し、実装を伴わない証明と関数合成も検査できます。

[K10.1a〜e の補完実験](research/notes/k/k101-pilot.md)では、仕様からの実装生成、実装からの性質の抽出、利用側からの契約の逆算を試せます。

[K10.2f の交換実験](research/notes/k/k102f.md)では、利用側の証明を再利用できる交換と、途中で交換して保証が破れる例を比較できます。

[K10.2 の状態付き実験](docs/k102.md)では、拒否されたときだけ返却された送信権で再送し、途中で提供側を変更する例を実行できます。

[K10.3 の保存実験](docs/k103.md)では、保存方法を変更しても同じ証明を使える条件と、二度の拒否で故障が隠れる例を確認できます。

[F4〜F7 の設計検証](research/notes/f/f4-f7.md)では、未解決要求を埋める置換と、交換後の保証を運ぶ精緻化の境界を検証しました。

[K10.6a〜d の先行実験](docs/k106.md)では、基本数学・所有権・相互作用・精緻化を yuta の項で記述しています。実験用の `lake exe k106 Examples/Self/*.yuta` で検査できます。

[F8〜F12 の実行環境の検証](research/notes/f/f8-f12.md)では、実装・初期権限・外部応答の供給元を分け、再送処理を命令木へ変換して実行します。

[K10.6 の統合評価](docs/k106-results.md)では、K7 と消費ゼロ候補の推論型・生成コード・検査費用を比較しました。次の開発候補と正式採用に残る条件を記録しています。

[K11 の宣言環境と交換実験](docs/k11.md)で、公開型だけで検査する範囲と、交換時に振る舞いの証拠が必要な範囲を確認しました。

## どこから読むか

[研究総覧](research/notes/csz/README.md)から、F19〜R1、構成と変更の CS、資源の T〜X、統合の Z1〜Z5 の結論と反例をたどれます。[基礎研究の索引](research/foundations/README.md)から、F19〜R1 の仮説、反例、Lean 証明と有限実験をたどれます。[研究計画](research/foundations/plan.md)に未解決の問いと採用条件を記載しています。

[K9.9a・c・e](research/notes/k/k99.md)では、拒否時にデータを壊しても通る仕様を例に、不足する要求を見つけ、実装と証明を組み立てます。

[K9.8d.1〜4](research/notes/k/k98d.md)では、型変換を含む全組検査と同じ解を、部分項の検査結果を共有して求めます。

[K9.8a〜d の補完実験](research/notes/k/k98.md)では、実装とそれに依存する証拠を同じ方法で選び、正しい候補を落とさずに探索を減らせる条件を調べます。

[K9.7 の局所証明](research/notes/k/k97.md)では、全ページの物理配置が変わる実装や、別の実装への移行後も、利用側の保証を維持できる条件を説明します。

[K9.6 の小さな Key-Value Store](research/notes/k/k96.md)では、書込みを拒否されてから再試行し、保存形式を交換して旧データを読むまでを動かせます。

[K9.5g〜i の検証](research/notes/k/k95-next.md)では、実行できない入力の検出、クロージャに残す値の選択、高階関数での置換と環境実行の比較を扱います。

[K9.5 の結合実験](research/notes/k/k95.md)では、同じ部品を構文置換・関数適用・実行環境の三方式で結合し、展開量、評価時の失敗、交換後のクロージャを比較します。

[K9.4 の保存条件](research/notes/k/k94.md)では、部品の検査結果を再利用できる条件と、消去後に変数の参照先を取り違える例を扱います。

[K9.3a〜f の交換実験](research/notes/k/k93-next.md)では、保存方法の異なる三つの実装に同じ上位の証明を使います。

[K9.3 の宣言環境と交換実験](research/notes/k/k93.md)では、書き手と読み手の両方を交換しても旧データを読めなくなる例と、移行処理を加えて保証を回復する例を追えます。

[K9.2 の検査器と実行例](research/notes/k/k92.md) では、同じ項に別々の操作を渡して、ビット反転の実行と事後条件の検査を試せます。K7 と並行する拡張候補で、入力は内部構文です。

[論理核の設計判断](docs/kernel-design.md)では、借用の回収を例に、純粋な項、状態を変える操作、交換可能な部品の契約をどう分けるかを説明します。

[以前の設計例](docs/architecture-pre-a0.md)では、作業用メモリの確保に失敗しても元の権限を返す例で、独立検査から結合・実行までを追います。各部分を Lean の模型で検証してきました。[K5](research/notes/k/k5.md) では、証明した操作と実際の呼び出しを結び付け、二つの提供者を交換しても元の権限が戻ることを確認しました。[K6b〜K6e](research/notes/k/k6bcde.md) では、長さ付きバッファの例から、型で確認できる性質と発行元が保証する性質を切り分けています。[開発計画](docs/plan.md)に比較例と合格条件をまとめています。

| 知りたいこと | 読むもの |
|---|---|
| データ移行の検査と部品交換 | [公開契約と利用側の保証](research/notes/k/k46a.md)、[書き手の交換と旧データ互換性](research/notes/k/k46b.md) |
| 集合の内部表現を替えて既存の値を移す例 | [抽象型の由来と値の変換](research/notes/k/k46c.md) |
| 同じ仕様を複数回使うときの証明の共有 | [使用箇所と証明の結合](research/notes/k/k46d.md) |
| 権限や状態を持つ部品を交換する条件 | [資源の割り当て](research/notes/k/k46e.md)、[ストアの交換](research/notes/k/k46f.md) |
| 保証を維持するために部品間で共有する情報 | [契約と複数世代の互換性](docs/component-boundary.md) |
| 依存型と線形資源を一緒に検査する仕組み | [K2 の規則](docs/k2.md) |
| 代入しても型・資源・消去の結果が整合する理由 | [K3 の保存定理](docs/k3.md) |
| 消去前後で評価がどこまで対応するか | [弱頭評価と反例](research/notes/k/k3-head.md) |
| 取得した値の共有と、権限の返却 | [取得回数の比較](research/notes/k/k4-acquisition.md)、[割り当ての検証](research/notes/k/k4-linked.md) |
| プログラム全体の正しさをどう述べるか | [世界と状態遷移](docs/worlds.md) |

## 今試せること

本体の出発点は [K10.Zero](docs/k106-results.md) です。原始 Σ を統合した [K7](docs/k7.md) は比較用です。比較基準の K2 も保持しています。リポジトリ直下で、[指定の Lean バージョン](lean-toolchain)を使って実行します。

```sh
lake build K7 K7Tests
lake build K2 K2Tests
```

Lean で項を組み立て、型と資源を検査し、消去後の純粋なコードを K7 では正格評価、K2 では弱頭評価できます。[成功・失敗の例](Tests/K4Outcome.lean)では外部操作との対応を限定した模型で検証しています。K10・K11 の CLI は限定された記法と実行例を扱います。汎用の外部操作を実行する本体は未実装です。

既定の `lake build` は比較用の初期実装 Yuta と KernelTests を対象にしています。Candidate は Σ を含む以前の候補です。実装の違いと当時の検証は[実験の記録](docs/history.md)からたどれます。
