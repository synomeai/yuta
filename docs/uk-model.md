# P2 前の検証　モデルを統合核の証明項に還元する

2026-12-25。**公開法則は 3/5、補助補題は 7/11 を、元のソースから生成した型に対する閉じた UK2 証明として再検査した。** 残る二つの公開法則は条件付きである。製品の verify は [Model.lean](../YutaLang/Model.lean) の Lean 検証と実行時の照合を継続する。P2 には進んでいない。

## 完了判定

| 順 | 課題 | 検証した範囲と判定 |
|---|---|---|
| 1 | 宣言環境と観測 | P1 の field・items・observe を入力から生成。各コンストラクタの投影等式を検査。固定の型名・配置を研究用検査器から削除 |
| 2 | 使用条件 | 添字、線形引数、共有可能な証拠を区別。閉じた証明の予算を Lean で導出。全ての Lean Prop に対するモード推論は未証明 |
| 3 | Rel | matchOn から添字付き帰納族を生成。readOK と eventsOK の一般証明を再検査 |
| 4 | 操作の保存 | first、putTotal、getTotal は成立。pushOK と popOK は具体例の前後条件を再検査。任意状態に対する証明は未完 |
| 5 | 全公開法則 | initial、latePut、lateGet は成立。history と resources は未完 |
| 6 | 意味保存と専用経路の廃止 | 入力、公開義務、フィールド選択を共通化。翻訳全体と VM の意味保存は未証明。専用の受理経路は維持 |

## 信頼境界

[ModelInput.lean](../YutaLang/ModelInput.lean) が Spec・Impl・Proof の対応、公開操作、宣言形状、法則の一覧と証明の過不足を両経路で検査する。[Lower.lean](../research/UKModel/Lower.lean) は UK35.Bridge の登録済み宣言を参照し、実装の本体を展開する。型、引数、関数本体、観測用の定義、法則、補題の文は [FIFO.yuta](../Examples/P1/FIFO.yuta)、[Ring.yuta](../Examples/B63/Ring.yuta)、[Proof.yuta](../Examples/P1/Proof.yuta) から取得する。

対象は単一の具体化、単項自然数、単一の要素型の列、非依存のモデル対、直接再帰と限定したパターンである。証明スクリプト全般を自動変換する機能はない。研究用のテストが証明生成手順を選んでおり、関数の形や引数順に制限がある。実装や法則の名前で受理を決める規則は追加していない。UK2 の原始規則は変更していない。

[Coverage.lean](../research/UKModel/Coverage.lean) の complete は入力から宣言環境を再構築し、公開された各法則に対して同じ名前・同じ型の証明を要求する。Receipt.sound は証明受理から、要求型との対応、環境監査、UK3.Judges、資源需要と予算充足を導く。さらに replay で展開と正規化後も再検査する。二分木では全公開義務を満たした。FIFO の閉じた 3 件だけを渡すと open goal history で止まる。条件付きの項は元の型に一致せず拒否される。

この保証は翻訳された型に相対的である。例えば原言語で異なる観測を同じ項に翻訳してしまうバグは Receipt.sound だけでは検出できない。P1 の Lean による証明と UK4 の実行時照合を外すにはこの差を埋める必要がある。

## 観測と資源

- 各コンストラクタで、宣言型が一致するフィールドがちょうど一つであることを要求する。位置を UK2 の枝の変数へ変換し、元のフィールド順から独立に作った投影等式を全フィールドについて検査する。異なる位置に Shade を持つ二つのコンストラクタでも確認した。
- 数学的な観測は型の添字に置ける。残りの線形フィールドを捨てる events の実行は拒否される。含意で前提を弱めるには共有可能性の検査が必要である。存在証人は線形な Σ の値として構成し、論理的な等式の添字で実行権限を増やさない。
- [View.lean](../research/UKModel/View.lean) は各代数型 A に V : A → U₀ を生成する。x を一度消費して V(x) を構成する。場合分けではタグとその一致証明に加えて V(x) も返す。復元は Π x:index A. V(x) ⊸ Σ y:A. Eq(y,x) の項として再検査する。実装の 13 型全てで成功した。x が添字しかないときに同じ生成器を呼ぶ試みは拒否された。View の往復だけでは、各操作後の観測証拠が生成できることまでは言えない。

## 保存の証明

[Certificates.lean](../research/UKModel/Certificates.lean) は等式の移送、帰納法、証拠の射影、構成子の検索を用いる。初期状態の参照式もソースから取得する。初期化は全容量、操作後の不正な拡張は全履歴に対する証明である。初期化の補題 initForm、seedOK、readOK、eventsOK が通った。二分木の再構築にも同じ等式の帰納法を適用した。

[Instances.lean](../research/UKModel/Instances.lean) では返り値を添字に持つ帰納仮説を消去し、任意のキューで first を証明した。具体例用の検査は操作前の Rel の証拠と操作後の Rel の証拠を別々に要求する。前提が偽の例を成功と数えない。

[Guard.lean](../research/UKModel/Guard.lean) は列を一度消費し、長さと上限の比較結果を場合分けする証拠と、末尾に一要素追加した長さが一つ増える等式を同時に作る。[Equations.lean](../research/UKModel/Equations.lean) の帰納法と組み合わせ、任意の引数に対して次を再検査した。

- total(put(n,m,x)) = total(m) + 1
- total(get(m)) = total(m)

[Operations.lean](../research/UKModel/Operations.lean) にも自然数列についての連結長、長さゼロからの空列、空きの証人からの不等式の独立した検証がある。これらの有限例だけから一般的な算術の完全性は主張しない。

## 未解決の前提を追跡する

[Methods.lean](../research/UKModel/Methods.lean) は対象の型からコンストラクタごとの前提を作り、それらを受け取って元の結論を導く項を再検査する。pushOK と popOK に各 1 件の Rel 導入枝、simulation と balance に各 3 件の操作列の枝がある。この段階での枝は仮定であり、環境の公理には加えない。

- history は correct(c,p) から導いた。resources はさらに total(fifo(cap(c),p)) = issued(p) から導いた。いずれも証人を一度受け渡す。
- 単純な帰納法では子 p は添字で、能動的に使えるのは帰納仮説である。putTotal や getTotal に fifo(n,p) を再計算して渡す候補は、使用量を調べない型照合を通過しても通常の検査で binder usage となる。これを [Tests/UKModel.lean](../Tests/UKModel.lean) の linearCounterexample に残した。使用量を調べない検査を受理には使わない。
- 前のモデル値 m と fifo(n,p) = m、および total(m) = issued(p) があれば、retainedStep で投入・取り出しの収支の帰納ステップが通る。これは残りの全前提が導出不能だという証明ではない。
- 次の証明義務は、初期化と各操作が次のステップにも必要な観測証拠を返すように帰納仮説を強めること。特に容量情報、モデル値とその一致証明、具体状態との関係をまとめて運ぶ。収支を示すためにモデル値を消費した後、次のステップで同じ線形値を再使用する案は認めない。続いて pushOK、popOK の記号的な場合分けと算術を閉じる。これが成立するまでは P2 と専用経路の撤去を保留する。

## 再現

~~~sh
lake build UKModelReview
bash Tools/verify-p1.sh
~~~

前者は UK2 の一般証明、条件付き証明、反例、容量 1 と 2 の 17 接頭辞での具体例を含む。後者は前者に加えて従来の製品経路を検査し、278 接頭辞の実行比較、木の交換、14 件の型の通る改変、線形性違反や不足証明の拒否を確認する。両経路の検査数を合算しない。
