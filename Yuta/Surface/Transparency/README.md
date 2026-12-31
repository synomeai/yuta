# 核の置換とソース記法

参照透過性の基準を核の項に置く。ソース記法には、どの核の項と型に読めるかを示す判断 `Reads` を使う。独立したソース評価器の停止や、二つのソース値の比較を前提にしない。

## 核の定理

[Conversion.lean](../../Kernel/RelationalConversion.lean) の `Yuta.Admission.Many.joinOpen` に同じ本文と二つの引数を渡す。

```lean
example {x y : Expr} (eq : Join x y) (c : Expr) :
    Join (Yuta.Term.subst [x] c) (Yuta.Term.subst [y] c) :=
  joinOpen (.refl c) eq
```

`Join` は共通の簡約先が存在することを表す。本文にも依存する結果型にも同じ証明を使える。型付けの保存には `Yuta.Typing.applyOne`、一般の同時置換には `Yuta.Typing.substitution` と `Yuta.Typing.Meet.inst` を使う。

[OpenTransparency.lean](OpenTransparency.lean) は核で観測を比較する場合を扱う。

- `conversion` が共通の簡約先から `OpenEq` を導く。`compatible` が型付き文脈の中で関係を保存する。
- `allClosings` は、宣言が整い穴がない署名、両辺の型付け、形成済みの文脈、第一階の出力などの条件のもと、任意の型付き閉代入で共通の観測結果を得る。[Kernel.lean](../../../Tests/Transparency/Kernel.lean) でこの合成を検査する。
- `resourceReplacement` は使用量と予算の条件も扱う。
- [etaSeparation](../../../Tests/Transparency/Extensional.lean) は、関数の η 展開で `OpenEq` が成立しても `Join` が成立しない例を与える。[Pointwise.lean](Substitution/Pointwise.lean) は適用結果の比較から関数の同値性を導く。

## 記法の置換

[allTerms](Reading/All.lean) が成功した読み取りから判断を取り出す。[readUnder](Substitution/Direct.lean) は本文の一時名を変数 0 に戻し、項と型の両方に核の代入を適用する。

[Accepted.lean](Substitution/Accepted.lean) の二定理では、受理、閉じた世界、書き出し、ルートの `Base` と実際のビュー、入力と本文の読み取り成功、期待型の妥当性を仮定する。

- `acceptedSubstitution` は同じ型に読める二つの引数について、本文を一度読んで、二つの let の判断を得る。引数の核の項が合流すれば、置換後の項と結果型もそれぞれ合流する。
- `acceptedInline` は注釈のない変数束縛と [Syn.inlineLocal](Substitution/Inline.lean) の結果に、同じ核の項と型を与える。呼び出し位置の `Ordinary` と、挿入する式および変換後の本文に消す名前の自由な参照がないことを要する。再束縛や捕獲のおそれがあるスコープは飛ばす。型注釈や rewrite の証明には入らない。

[Reads.fill](Substitution/Reads.lean) は実行位置にある同名の穴を一括で埋める。局所文脈と仮定の拡張ごとに置換を正当化する必要がある。[noUniformAlias](../../../Tests/Transparency/Scope.lean) は外側の名前の一致だけで済まない例を示す。

これらの結論は変換後の判断の存在を述べる。任意のテキスト編集後の再受理や、独立したソース評価器とコンパイラの一致までは主張しない。

## 検証

リポジトリ直下で `sh Tests/Transparency/run.sh` を実行する。Lean ファイルのビルドと再検査、出力した公理依存の監査、パターン照合・高階関数・再帰の CLI テストを行う。
