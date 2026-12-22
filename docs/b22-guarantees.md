# B2.2p　実行安全性・部分正当性・停止性

外部関数を渡すだけなら、その関数を呼び出した後に値が返る保証は要らない。一方、呼び出し結果を別の部品の入力として今すぐ供給するには、値が返る根拠が要る。今回はこの境界を [既存の VM](../YutaRun/Machine.lean) 上で調べた。

## 同じ呼び出し側と四つの提供側

[Tests/Guarantees.lean](../Tests/Guarantees.lean) は [B2.2l](b22-ready.md) の検査済みの呼び出し f(x) と入力 x を固定し、「返る値は x に等しい」を仕様に置いた。提供側は VM に外から渡すクロージャで、各本体が yuta の型検査を通ったという仮定はない。

| 外部関数 | 安全 | 成功すれば x を返す | 有限に終了する |
| --- | --- | --- | --- |
| 入力を返す | ○ | ○ | ○ |
| 内部で永久に自己適用する | ○ | ○（成功なし） | × |
| 存在しないスロットを読む | × | ○（成功なし） | ○（異常終了） |
| x と異なる固定値 y を返す | ○ | × | ○ |

各行を Lean で証明した。異常終了と発散では成功例が存在しないため、成功時だけを制約する任意の事後条件が成立する。固定値を返す例は従来の FitsEnv も満たす。data は実在する値を要求するだけで、入力と出力の等しさは別途証明する必要がある。

## 一般定理

環境 g とコード c を固定する。VM の予算 k は再帰の深さで、実時間を表さない。

- Safe はどの k でも、予算切れか値の返却のどちらかになること。消去位置の読み出しや呼び出し規約違反などの VM エラーを排除する。
- Ensures P は成功評価 Runs g c v ごとに P(v) が成立すること。
- Halts はある k で予算切れ以外の結果を得ること。異常終了も数えるため、正常終了には Safe も必要となる。

[Guarantees.lean](../YutaRun/Guarantees.lean) の success は、任意の事後条件 P について次の同値を示す。

$$
(\exists v.\; Runs(g,c,v) \land P(v))
\iff Safe(g,c) \land Ensures(g,c,P) \land Halts(g,c).
$$

左から右の鍵は prefix_ok である。成功する評価の導出を帰納的にたどると、どの深さでも予算切れか同じ成功値になる。従来の eventually が与える「十分な深さで成功する」だけでは、小さい深さでの異常終了を排除できない。逆方向では有限の結果に安全性を適用し、成功値に事後条件を適用する。

## 停止を仮定しない高階関数

従来の Models の関数契約は、適合する引数に対する成功と結果の適合性を要求する。今回の Accepts は引数と結果に再帰的に適用し、関数の呼び出しには Protects を要求する。これはどの予算でも予算切れか契約を満たす値が得られることを意味し、separate により Safe と Ensures の連言に等しい。

checked は既存の Checks の全構文について、環境がこの契約を満たせば Protects を導けることを示した。引数側の条件も変わるため、任意の高階型で Models から Accepts への包含を仮定していない。いずれも外部関数について意味論的な根拠を要求する。検査器による停止性の自動判定は行わない。

## 結合で追加する義務

checked_ready_iff は、利用計画 p の読む各位置でコードの生成に成功し、実行型が有効で、Checks と環境の Fits が成立するとき、次を示す。

$$
(\exists d.\; Ready(d,g,p,s))
\iff
\forall i.\; reads(p,i) \Rightarrow Halts(g,code_i).
$$

これは新しく供給先を作れる条件である。既存の環境 d が正しいことや、全出力を先に計算する実装の成功までは含まない。永久に自己適用する関数を値として供給できることと、その呼び出し結果を要求する利用者には Ready が成立しないことも証明した。

**設計判断**　現在の純粋な計算に対する Models と既存の全成功証明は維持する。結合層では、外部関数の受け渡し、呼び出し結果の供給、仕様上の値の保証を区別する。論理核の規則と VM は変更していない。

今回の安全性は現行 VM のエラー分類に依存する。予算切れは既存の専用文字列で識別する。外部応答待ち、キャンセル、所有権回収、無限の実行履歴は対象外である。サービスの進行性を調べる際は、単なる発散と応答を返し続ける実行を区別できる観測が必要になる。

## 再現

```sh
lake build YutaRun YutaRunTests ExtensionReview
lake env lean -DwarningAsError=true YutaRun/Guarantees.lean
lake env lean -DwarningAsError=true Tests/Guarantees.lean
```

separate、success、checked、checked_ready_iff、loopNotReady、wrongAnswer、fault の公理依存は propext、Classical.choice、Quot.sound の範囲に収まった。
