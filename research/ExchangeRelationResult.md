| 文 | 判定 | 範囲 |
|---|---|---|
| `abstraction` | 証明済み | `closed` だけで十分 |
| `anywhere` | 証明済み | 共通の閉項から作った複数状態 |
| `route` | 証明済み | 同じ Spec・同じ各区間の項、版ごとに固定した Valid |
| `compose` | 証明済み | `simple`。外すと反例 |
| `generic` | 証明済み | `simple` と `same`。どちらを外しても反例 |
| 任意の多相操作で型引数を等号だけで比較 | 反例 | 両版が個別に `same` を満たしても Off → On |
| 共通構成子だけで旧版固有の履歴・両端だけの要求まで保証 | 反例 | 一回でも二回でも変わる |
| 上記の拡張で履歴の不変条件・中間の対応を要求 | 直した文で証明 | [ExchangeRelationBoundary.lean](ExchangeRelationBoundary.lean) の状態を1つ持ち、要求型が変わる模型 |
| 全 yuta 関数の検査から Lean の `same` への接続 | 未決 | 核の定理と手書き例の範囲は下記 |

**そのままの実装は勧めない。** 型引数を等号で済ませるのは当面 `simple` かつ一様性を確認した範囲に限る。ほかは異なる型間の任意の関係を渡す法則を要求し、表せないものは断る。移行対象の履歴と利用できる要求の範囲も明示する。原文5つは変更していない。

## 法則が全部通り、応答が変わった例

以下は提案の法則を手で書き、通常の yuta で `checked` を確認したもの。現行の自動生成器の判定ではない。

| 最小例 | 実行結果 | 理由 |
|---|---|---|
| [GenericBad](scripts/exchange-relation/probes/GenericBad.yuta) | Off → On | 同じ使い方で型引数に各版の隠した状態を入れる |
| [Drop](scripts/exchange-relation/probes/Drop.yuta) | On → Off | 旧版だけの B で Hot にしてから移す。共通の `see` だけで区別 |
| [Route](scripts/exchange-relation/probes/Route.yuta) | Off → On | 要求集合 {A,B} → {A} → {A,B}。移行2回の後に B を1回。全状態が Valid |
| [Digits](scripts/exchange-relation/probes/Digits.yuta) | Off → On | A, B の数値指定を交換。同じ `get(0)` が旧 A、新 B を渡す |

```sh
# OL のルートで実行
D=research/scripts/exchange-relation
for f in GenericBad Drop Route Digits; do
  python3 -B "$D/limit.py" .lake/build/bin/yuta run "$D/probes/$f.yuta" -- Client.both
done
python3 -B "$D/check.py"  # 型の照合、全証明、探索、yuta の正負例
```

**GenericBad の仕組み**　旧 X は A のみ、新 Y は B,C。R は全組。操作は `(状態 → T) → (T → 状態) → Bit`。旧は常に Off、新は `p(k(B))` と `p(k(C))` が異なると On。同じ T での法則は、旧コールバックの A での値が新の B,C 両方での値に等しいので証明できる。ところが X と Y をそれぞれ T に入れると、恒等関数を2本渡せる。これらは R を保つのに、新では B,C が区別される。[ExchangeRelationProofs.lean](ExchangeRelationProofs.lean) の `Gap.genericGap` は両版の一様性も証明する。`composeGap` は同じ例で中間を旧版の T = Bool としたもの。

**構成子の境界**　Drop で `moved` が求めるのは Cold だけ。Hot は旧版で実際に作れても、共通の `Made` では作れない。旧版固有の操作にも Valid の保存を課すと `localHistory` が使える。Route は両端の項が書けても中間で書けない。`through` は中間の対応する要求を仮定する。どちらも隣接2版の法則からは出ない。[現行実装](../Yuta/Surface/Versions.lean) はこうした異なる公開型を拒否しており、拡張時には各版で不変条件を証明し、全経路で要求を照合する必要がある。新しい引数だけなら旧版に比較対象がなく、共通の項への保証は壊れない。

[Tree](scripts/exchange-relation/probes/Tree.yuta) は並びを変え、再帰する More と Leaf だけを対応させた。欄が変わった Edit、削除・追加した枝は除外。追加の入力は On を返せるが、共通の結果を Added や Gone に替えると証明は拒否された。同名でも意味の変更を名前だけで検出できない。公開の観測には法則を課し、数やパターンは展開・名前解決後の対応を調べる必要がある。

## 証明の要点

[ExchangeRelationProofs.lean](ExchangeRelationProofs.lean) の `fundamental` は `abstraction` から移行の条件を除いた形。項の帰納法は一度だけ行った。

- `anywhere` は各閉項に適用し、`keeps` で旧 Valid、`moved` で移行後の対応を得て、最後に共通の利用側へ適用する。
- `route` は「次の交換があれば Valid」を保つ。開始は閉項、各区間は移行先と同じ項を実行して `keeps` の左側、移行時は右側を使う。関係の合成は不要。版の定義だけでは開始の Valid は出ない（`invalidStart`）。交換ごとに Valid を変えると、前回の移行先を次の `moved` が引き受けない。共通操作で崩れる述語を要求すれば交換自体が成立しない。
- `genericTerm` は旧 T → 旧 U に `same`、旧 U → 新 U に対角の法則を使い、両方で基本定理を適用する。結果が `simple` なら `compose` でつながる。引数が `plain` なら中間値を成分ごとに選べるため。空型も含み、非空性は使わない。`generic` は宣言1個の場合。全高階型が失敗するという主張ではない。

## yuta 側の確認と限界

- [Check.generic](../Yuta/Surface/Check.lean#L56) は構成子が未知の型で検査する。[Many.abstraction](../Yuta/Kernel/OneContext/Interchange.lean#L100) は同じ核の項について、変換で閉じた関係と環境の `Keeps` の下で関係保存を与える。[Uniform](scripts/exchange-relation/probes/Uniform.yuta) では任意の X,Y,Q を穴として、再帰・match・等式・`index i:T` を含む例を証明した。index を値として返す変更は拒否。具体化した全ソースと任意の Lean の型・関係を結ぶ証明はない。`noSame` は型の非空性で答えを変える Lean の族で、yuta での反例ではない。
- [IxFill](scripts/exchange-relation/probes/IxFill.yuta) は `movedPart` で `movedDoc(d)` に言及できた。[Evidence](scripts/exchange-relation/probes/Evidence.yuta) は両側の等式証拠を独立に受け取り、空型は空の match で閉じる。証拠を用意する義務は消えない。[Once](scripts/exchange-relation/cases/Once.yuta) は受理、コールバックの片側の once を外すと拒否。
- [Holds](scripts/exchange-relation/probes/Holds.yuta) では左右の証人を別に存在量化でき、Off と On でも観測は一致。2状態の Joint を Valid から外すと Spare も移行義務に入る。[Store](scripts/exchange-relation/probes/Store.yuta) 単独で法則にしか出ない Holds が、[Plugin](scripts/exchange-relation/probes/Plugin.yuta) をつなぐと発行・判別できる値になる。値を返す law の直接利用は [Terms.finish](../Yuta/Surface/Terms.lean#L1509) と [World.silent](../Yuta/Surface/World.lean#L688) で拒否された。分類は接続後の公開型全体で確定し、次の交換で同じ版の Valid を変えないこと。

## 探索

[finite.py](scripts/exchange-relation/finite.py) は状態各1〜2、型引数各0〜3、任意の関係で、状態に応じて T の2入力から選ぶ操作を列挙。対角条件を通った758組、関連入力10,846,170件で差なし。高階の反例は別に探索した。[ExchangeRelationSearch.lean](ExchangeRelationSearch.lean) は2状態の両版、関係、移行、Valid、開始、遷移、2引数観測、高階操作を固定種で100万組生成。全条件を通った22組だけで、状態対9通り × 共通の項216本、計42,768比較で差なし。[probe.py](scripts/exchange-relation/probe.py) の無作為な yuta 16組でも一致。Lean の公理依存は指定の3つ以内。各実行は直列、2スレッド、CPU 60秒、実時間90秒、常駐メモリ2 GiBを上限とした。
