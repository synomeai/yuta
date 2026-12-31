# 数学的基盤と反例

[設計方針](architecture.md) · [構築計画](roadmap.md) · [Lean の定理索引](../../research/KernelFoundations.lean)

ここでは既存の Lean ファイルにある主張を、その仮定と一緒に記録する。新しい核へ移す際は、対象言語と観測が対応することを先に示す。

## 1. 三つの個数は何を数えているか

| 個数 | 区別する対象 | 成立条件 |
|---|---|---|
| 6 | 項の消去前後の需要 | 単位予算での成功を検査し、消去と需要の追加に対して区別を保つ |
| 7 | 現行の束縛の契約 | 使用履歴を受理する条件と、型引数に対するコピー判定を観測する |
| 8 | 呼び出し可能なインターフェースの能力 | 参照の複製、破棄、同じ参照の反復を独立に設定でき、呼び出し資源は1単位 |

この三つを一つの列挙型の候補として比較すると、何の情報が必要だったかを見失う。例えば、ある値を2回使う項と、値を2個に分けられる型は別の対象である。

## 2. 資源と分割

[ResourceAlgebra.lean](../../research/ResourceOrigin/ResourceAlgebra.lean) の `Tokens.coordinate` は、単一の生成元で全状態を生成でき、追加が打ち消せて空にならない場合に、状態を自然数で一意に表す。任意の資源空間がこの条件を満たすとは限らない。

[ParameterSafety.lean](../../research/ParameterSafety.lean) の `atom` は自然数の加算で非零かつ分割不能な量が1であることを示す。`independent` と `distribute` は、正の共有予算に対する合計の検査と、分配後の独立検査を区別する。

- 予算1では需要の組 (1,0) と (0,1) は通り、(1,1) は通らない。左右の局所的な合否の論理積だけでは表せない。
- 合計を満たす分配が存在すれば、その分配の下で左右を検査できる。分配を選ぶ処理には両側の情報が必要になり得る。

## 3. 別名と所有権

[AliasSafety.lean](../../research/AliasSafety.lean) の `minimal` は、有限の逐次命令列の成功だけを観測するとき、将来の区別が生きた別名関係に一致することを示す。アドレス比較、容量制限、値による分岐は含まない。

[AliasIndependence.lean](../../research/AliasIndependence.lean) では次の境界が得られる。

| 定理 | 使える結論 | 境界を示す例 |
|---|---|---|
| `factor`、`anyLocal` | 区画内コピーを許す固定分割では、解放できる区画が触れる生きた別名をすべて含むことが独立判定の必要十分条件 | 同じ対象への `free x` と `read y` は個別に成功しても連結すると失敗する |
| `borrowEnd` | 元が唯一の生きた参照で、解放挿入前の継続が安全なら、現在の両参照が以後不要なときに解放可能 | 上書き後の読み取りは古い参照を要求しない |
| `writerCriterion`、`sharedWrite` | 別名への書き込みを禁止する理由は、他の利用者が読む値の保護から得られる | 生存だけを観測すると書き込み自体は失敗しない |
| `affine`、`linearIff`、`leak` | 確保した対象の解放は高々1回。ちょうど1回となる条件は対象が最後に残らないこと | 最後の参照を上書きすると安全なまま資源を失える |

閉包内部の参照や並行実行に適用するには、到達可能性と許される操作を改めて定める。

## 4. 消去と使用量

[ResourceClients.lean](../../research/ResourceClients.lean) の `finiteIff` は、加算・自然数倍を許す需要のモデルで、観測可能な予算集合が有界であることと、正確な有限表現の存在を結ぶ。最大予算 K が存在すれば、0 から K と超過の K+2 区分で足りる。`infiniteSupply` は任意の需要を試せる供給側では有限表現が足りないことを示す。

[ErasureClients.lean](../../research/ErasureClients.lean) の `separateExact` と `minimal` は、二つの需要を独立に観測する場合の最小性を扱う。上限がともに1なら、各成分を2で飽和させ、実行需要が論理需要を超えないため、可能な組は (0,0)、(1,0)、(1,1)、(2,0)、(2,1)、(2,2) となる。`noMenu` は有限上限の同時判定を任意に集めても、この区別に一致しないことを示す。

[DependentClients.lean](../../research/DependentClients.lean) は長さに依存するベクトルを扱う一変数の言語である。`typedSubst`、`compileOK`、`commute` は代入と消去の正しさを扱う。6分類にはさらに `necessary`、`stable`、`operational`、`lowerBound` の検査条件を使う。

**残す反例**　`ghost (cat x x)` と空ベクトルは、消去後のコードから区別できない。消去前の参照は2回と0回である。逆に、消去前後の両方に合格するかだけを問うと、消去前の検査に集約される。型保存だけから二成分を要求することはできない。

## 5. 型パラメータと反復

[GrantObservation.lean](../../research/ResourceOrigin/GrantObservation.lean) の `seven` と [ContractBasis.lean](../../research/ResourceOrigin/ContractBasis.lean) の `invisible` は、現行の `index` と `copied` の識別に使用履歴以外の情報が必要なことを示す。後者の基本契約の構成では、型のコピー証明を数える成分を初めから設けている。

[ResourceSemantics.lean](../../research/ResourceOrigin/ResourceSemantics.lean) の `stableCopy` と [ParameterSafety.lean](../../research/ParameterSafety.lean) の `kernelReplacement`、`kernelFunction` は現行の構造判定についての結果である。印付き変数を置換して判定を保存する条件は全出力数への分配可能性であり、関数型では宣言された呼び出し区分が `many` であることに一致する。

同じファイルの `unitCriterion`、`minimal`、`copyAlone` は別の呼び出しモデルを扱う。複製した参照が外部資源を共有する場合、複製できても2回目は失敗し得る。逆に、資源を返す排他的な参照は複製できなくても反復できる。供給量を任意の自然数に広げると `noFixedProfile` により無限に多くの区別が必要になる。

**未解決**　高階の依存型言語で、型引数の置換が捕捉資源と結果の観測をともに保存する条件は何か。同じ参照を呼ぶ場合と、新しい参照・資源を毎回与える場合を区別して証明する。

<a id="composition"></a>

## 6. 分配と反復を一つの判定にまとめられる範囲

### 一般の合成則で分かること

[CopyDrop.lean](../../research/StructuralOrigin/CopyDrop.lean) の `Wiring` は入出力数の関係に恒等操作、逐次合成、並列合成を要求する。`hidden` では、個数を保存する規則と偶奇を保存する規則が、1個から0個・2個への変換をともに拒否する。しかし1個から3個への変換は後者だけが許す。複製と破棄から生成した規則に限定すると、`exactGenerated` が全出力数への判定を与える。

[ResourceBalance.lean](../../research/ResourceOrigin/ResourceBalance.lean) の `Flow` は開始時の必要量と終了時の返却量を記録する。`Flow.repeatable` は同じ収支を二度つないでも収支が変わらないことと、必要量と返却量の一致を結ぶ。返却量が必要量より大きいモデルでは、収支の一致と何度でも実行できることを区別する。

### 現行の捕捉規則で分かること

[ClosureBalance.lean](../../research/ResourceOrigin/ClosureBalance.lean) の `Funded g u m` は、文脈 g と捕捉需要 u で m 回の呼び出しを賄えることを表す。[CompositionBalance.lean](../../research/ResourceOrigin/CompositionBalance.lean) の `temporalSpatial` は次を証明している。

```lean
(∀ m, Funded g u m) ↔ ∃ v, Budget g (plus (plus u u) v)
```

v は周囲の項が引き受ける需要である。`openGap` が示すように、線形変数を周囲に残す開いた項では v を省けない。`Budget g u` が既に成立する場合には `twice` により、判定を `Budget g (plus u u)` に縮められる。

### 統合定理とその限界

[ParameterSafety.lean](../../research/ParameterSafety.lean) の `Yuta.ParameterSafety.available` は、一度呼べるラムダが `TermOK` を満たす場合に、出力数 n ごとに次の同値を与える。

```lean
(∃ k, TermOK D S (.lam k b a e) (.pi k b a t) u ∧
  Supports D.sig (marks S.ctx) (S.at_ (.pi k b a t)) n) ↔
  n = 1 ∨ Budget S.frame (plus u u)
```

本体・引数・結果型・捕捉需要を固定し、ラムダと関数型の呼び出し注釈 k を一緒に選び直す。出力1個なら元の注釈で足りる。出力0個と2個以上では、`supports_iff` と `copyableChoice` を経由して、捕捉需要の二重化が予算に収まるかで決まる。

この同値は公開済みの `.once` を自由に `.many` と置換できるという主張を含まない。`Composition.ambiguity` は同じ本体に異なる公開契約を付けられる例を示す。物理的な解放の安全性や、実際の呼び出しで値が一致することには別の証明が要る。
