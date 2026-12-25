# P2 前の検証　モデルを統合核の証明項に還元する

> この文書で使うコマンド(`yuta-old`、`yuta-gen`)とファイルの一部は、以前の構文と一緒に 2026-12-25 に外した。タグ `archive/yuta-old` で読める。[外したものと代わり](removed-commands.md)

以下は専用生成器の廃止前の検証記録。補題数も当時の値。現行の配置と置換後の検査経路は[第8節](uk-unification.md)を参照。

2026-12-25。**公開法則 5/5、補助補題 11/11 が、元のソースから生成した型に対する閉じた UK2 証明として通った。** Model.lean(`YutaLang/Model.lean`) は、公開義務を満たした後に同じプロジェクトの UK4 実行を呼ぶ。P2 の増分再利用はまだ行わない。

## 完了判定

| 順 | 課題 | 検証した範囲と判定 |
|---|---|---|
| 1 | 宣言環境と観測 | P1 の field・items・observe を入力から生成。各コンストラクタの投影等式を検査。固定の型名・配置を検査器から削除 |
| 2 | 使用条件 | 添字、線形引数、共有可能な証拠を区別。閉じた証明の予算を Lean で導出。全ての Lean Prop に対するモード推論は未証明 |
| 3 | Rel | matchOn から添字付き帰納族を生成。readOK と eventsOK の一般証明を再検査 |
| 4 | 操作の保存 | first、putTotal、getTotal は成立。pushOK と popOK は任意の Rel 証拠から操作後の Rel を導出 |
| 5 | 全公開法則 | initial、history、resources、latePut、lateGet が成立 |
| 6 | 意味保存と専用経路の廃止 | 専用の Lean 検査を廃止。UK4 は実行成功時に VM と核の観測一致を保証。ソースからの翻訳全体の意味保存は未証明 |

## 信頼境界

ModelInput.lean(`YutaLang/ModelInput.lean`) が Spec・Impl・Proof の対応、公開操作、宣言形状、法則の一覧と証明の過不足を検査する。Lower.lean(`research/UKModel/Lower.lean`) は UK35.Bridge の登録済み宣言を参照し、実装の本体を展開する。型、引数、関数本体、観測用の定義、法則、補題の文は FIFO.yuta(`Examples/P1/FIFO.yuta`)、Ring.yuta(`Examples/B63/Ring.yuta`)、Proof.yuta(`Examples/P1/Proof.yuta`) から取得する。

対象は単一の具体化、単項自然数、単一の要素型の列、非依存のモデル対、直接再帰と限定したパターンである。証明スクリプト全般を自動変換する機能はない。Proof の指示が証明生成手順を選んでおり、関数の形や引数順に制限がある。実装や法則の名前で受理を決める規則は追加していない。UK2 の原始規則は変更していない。

Driver.lean(`research/UKModel/Driver.lean`) は各宣言から Receipt(`research/UKModel/Coverage.lean`) を作り、入力の法則一覧に沿って全件を回収する。各 Receipt の型が環境と名前を固定する。Receipt.sound は要求型との対応、環境監査、UK3.Judges、資源需要と予算充足を導く。replay は定義展開と正規化後にも再検査する。条件付き証明を未適用のまま渡す試験は型不一致で失敗し、3 法則しか渡さない試験は open goal history で止まる。

この保証は翻訳された型に相対的である。原言語の異なる観測が同じ項に翻訳されるバグは Receipt.sound だけでは検出できない。公開欄 events の位置は受信側の要求から選ぶ。内部表現を抽象列にする observe は提供者の定義である。実行時には [UK4.Program.invoke_success](../research/UK4/Driver.lean) の範囲で VM と UK25 の観測を照合する。独立の Lean 定義との二重実行は廃止した。

## 観測と資源

- 各コンストラクタで、宣言型が一致するフィールドがちょうど一つであることを要求する。位置を UK2 の枝の変数へ変換し、元のフィールド順から独立に作った投影等式を全フィールドについて検査する。異なる位置に Shade を持つ二つのコンストラクタでも確認した。
- 数学的な観測は型の添字に置ける。残りの線形フィールドを捨てる events の実行は拒否される。含意で前提を弱めるには共有可能性の検査が必要である。存在証人は線形な Σ の値として構成し、論理的な等式の添字で実行権限を増やさない。
- View.lean(`research/UKModel/View.lean`) は各代数型 A に V : A → U₀ を生成する。x を一度消費して V(x) を構成する。場合分けではタグとその一致証明に加えて V(x) も返す。復元は Π x:index A. V(x) ⊸ Σ y:A. Eq(y,x) の項として再検査する。実装の 13 型全てで成功した。x が添字しかないときに同じ生成器を呼ぶ試みは拒否された。View の往復だけでは、各操作後の観測証拠が生成できることまでは言えない。

## 保存の証明

Certificates.lean(`research/UKModel/Certificates.lean`) は等式の移送、帰納法、証拠の射影、構成子の検索を用いる。初期状態の参照式もソースから取得する。初期化は全容量、操作後の不正な拡張は全履歴に対する証明である。初期化の補題 initForm、seedOK、readOK、eventsOK が通った。二分木の再構築にも同じ等式の帰納法を適用した。

Instances.lean(`research/UKModel/Instances.lean`) では返り値を添字に持つ帰納仮説を消去し、任意のキューで first を証明した。具体例用の検査は操作前の Rel の証拠と操作後の Rel の証拠を別々に要求する。前提が偽の例を成功と数えない。

旧 Guard.lean（現在は `Std/Length.yuta`） は列を一度消費し、長さと上限の比較結果を場合分けする証拠と、末尾に一要素追加した長さが一つ増える等式を同時に作る。Equations.lean(`research/UKModel/Equations.lean`) の帰納法と組み合わせ、任意の引数に対して次を再検査した。

- total(put(n,m,x)) = total(m) + 1
- total(get(m)) = total(m)

[Operations.lean](../research/UKModel/Operations.lean) にも自然数列についての連結長、長さゼロからの空列、空きの証人からの不等式の独立した検証がある。これらの有限例だけから一般的な算術の完全性は主張しない。

## 線形な帰納仮説を依存対にする

反例は、履歴 p について収支の等式だけを仮定し、次の段階で fifo(n,p) を再計算する項である。以前の p は添字でしか参照できず、能動的な使用で binder usage となる。テスト(`Tests/UKModel.lean`) は数学的な型の一致と能動的な使用の拒否を両方確認する。

1. **balance**　旧 Carry.lean（現在は `Examples/P1/Proof.yuta`） は履歴の代わりに、列 xs、履歴ログ h、fifo(n,p) = (xs,h) の等式を入れた依存対と、収支の等式を一緒に返す。各枝は前の対を一度分解し、putTotal または getTotal で次の収支を導く。末尾で収支だけを取り出す。
2. **pushOK と popOK**　Proof.yuta(`Examples/P1/Proof.yuta`) が状態の分解、場合分け、使用する等式を指定する。Steps.lean(`research/UKModel/Steps.lean`) は場合分けの対象を含む前提をまとめて一般化する。Algebra.lean(`research/UKModel/Algebra.lean`) が連結長、後続子の単射性、比較の相殺、空列の判定などを帰納法と等式移送で導く。取り出しでは first の結果に沿って観測式も書き換える。
3. **simulation**　旧 Simulation.lean（現在は `Std/History.yuta`） は線形な状態 s、Rel、各操作をもう一つ続けたときの評価等式、現在の実行結果の等式を保持する。次の操作の数と引数は履歴型の構築子から得る。初期化の証明と二つの保存補題を実際に適用し、最終状態と証拠を返す。
4. **公開法則**　history は simulation の証人から readOK と eventsOK を適用する。resources はさらに balance を同じ容量と操作列に適用する。必要な数学的入力は再構築した値との同一性を用いて移送する。いずれも外部仮定を登録しない。

共有の対象は構造を確認したデータに限る。Spec または Proof の shape と natural を実装と照合し、証明環境で storedSafe、declareData、audit を通す。共有する値を線形引数から得る場合は構造帰納法で「再構築した値と元の値の等式」を作る。実行用の宣言環境や引数モードには手を加えない。任意の線形資源を複製できるという結論は得られない。

生成器は二成分のモデル、履歴の先頭にある基底構築子、再帰引数を先頭に持つ一段の操作、列挙型の追加引数などを仮定する。対象外では生成を断念する。受理規則にはこれらの形を追加していない。

## 再現

~~~sh
lake build UKModelReview
bash Tools/verify-p1.sh
~~~

前者は UK2 の一般証明、条件付き証明、反例、容量 1 と 2 の 17 接頭辞での具体例を含む。後者は前者に加えて通常の verify と exchangeを検査し、278 接頭辞の実行比較、木の交換、14 件の型の通る改変、線形性違反や不足証明の拒否を確認する。両経路の検査数を合算しない。
