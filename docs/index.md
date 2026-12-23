# yuta 本体の研究・開発索引

まず [数学から設計への接続](math.md) を読み、[基本設計](architecture.md) と [開発計画](plan.md) で採用状況を確認する。過去の文書の「次」は当時の判断を指す。

## 研究側と照合する

2026-12-23 に本体 `b7cda4f` と別リポジトリ `cs-next` の `c29e3c3` を照合。研究側の入口は `cs-next/docs/research/index.md`。研究側の初期 B 番号と本体の B 工程は別系列。下表のパスは研究側の `docs/research/` を基準とする。共同研究の原文はそちらで管理し、本体には採用条件と再現できる例を残す。

| 問い | 研究側の記録 | 本体での接点 |
|---|---|---|
| 何を観測し誰が選べるか | F19〜F21、B2〜B9、R1 | [本体にある原記録と再検算](../research/foundations/README.md)・[統合レビュー](../research/foundations/review.md) |
| 仕様をどこで分割できるか | CS1〜48、construction/semantic-type.md | [要求文脈](requirements.md)・[モジュール](module-boundary.md) |
| 何を消費し何を共有できるか | T〜X、Z1、resources/permissions.md | [束縛契約](grade-contracts.md)・[捕捉](a13.md) |
| 構築から実行に何を渡すか | Z2〜5、integration/z5-type.md | [置換](a14.md)・[値の束縛](b22-substitution.md) |
| どの情報を残せば更新できるか | C1〜15、resources/residual.md | [累積引数などの探索](b32f.md)・[要求の再利用](b32g.md) |
| 保証をどう実例で試すか | E9、OS1〜7、applications/README.md | [バッファの局所更新](buffer.md)・[失敗時の返却](dialog-boundary.md) |
| 解を一つ得ることと全候補の保存の違いは何か | mathematical-foundations.md 第13〜15章、math-audit.md、construction/elaboration.md | [補完の数学](math.md)・[保留と再開](b32l.md) |

B4.2 の前に再検査した Lean ファイルは研究側の `research/math/Unify.lean`、本体の [UsageLaws](../YutaCore/UsageLaws.lean)、[Integration](../YutaCore/Integration.lean)、[ContextGoals](../research/ContextGoals.lean)、[Propagation](../research/Propagation.lean)。各リポジトリのビルド済み依存物を使い、対象ファイルを Lean で再検査した。研究側44記録全体の再実行は含まない。

## 本体の原記録を問いから探す

### 現在の判断と研究の読み方

- [yuta の数学的な研究から本体設計へ](math.md)
- [yuta の基本設計](architecture.md)
- [yuta 本体の開発計画](plan.md)
- [A0 最終レビュー　K10.Zero から何を継承するか](core-review.md)
- [A8 後の開発案　自分のプログラムを yuta で書き、他者の実装に交換する](practical.md)
- [B2.6 の次に何を作るか](after-b26.md)

### 誰が何を決め、残りをどう伝えるか

- [B4.0　AI が仕様まで書くとき、誰が何を決めるか](b40.md)
- [B4.0a〜f　未完成の宣言に何を残すか](b40af.md)
- [B4.1　未完成の分岐から、次に必要な式を読む](b41.md)
- [B4.2　複数穴の候補と証拠、保留と再開](b42.md)

- [B4.2a　仕様の復元と未完成時の保証](b42a.md)

- [B4.2b〜f　未完成のまま何を約束できるか](b42bf.md)

- [B4.2g　補完の関係を yuta の型で表す](b42g.md)

- [B4.2h〜m　補完の近似と交換、添字の安全性](b42hm.md)

- [B4.3　実装と証拠の局所補完、キューへの投入と取り出し](b43.md)

- [B3.2k　依存型・線形性・消去を扱う共通 Elaborator](b32k.md)
- [B3.2l　依存する要求をいつ解くか](b32l.md)

### 依存型、置換、実行の根拠

- [A1.2　文脈と型の成立、計算による型保存](a12.md)
- [A1.3　線形性・捕捉・消去](a13.md)
- [A1.4 開いた項を埋めるとき、何が保存されるか](a14.md)
- [A2　検査器が保証すること](a2.md)
- [A3　提供者を選ぶ前に利用側を検査する](a3.md)
- [A4　名前の付いた仕様・実装・証明を書く](a4.md)
- [A5　拒否されても権限を回収できる更新](a5.md)
- [A6　検査した二セル更新を配布して実行する](a6.md)

### 線形性と分岐で失う情報

- [型を具体化しても使い方の約束が変わらないために](contracts.md)
- [UG1〜8　束縛の規則を使用量から導出する](grade-contracts.md)
- [第六の束縛 (ω,1) は何を約束するか](mixed-use.md)
- [K11.H　線形束縛と実行時の所有権を接続する](allocation.md)
- [B2.1a の前提検証　分岐で捨ててよい情報](branch-review.md)
- [B2.1a 事前研究　資源使用の意味論と抽象解釈](resource-ai.md)

### 部品の同一性と仕様の境界

- [部品を替えたとき、何を同じと見なせるか](identity.md)
- [コンポーネント間で何を共有するか](component-boundary.md)
- [CS1〜CS8　構成から仕様を書く](construction-spec.md)
- [CS9〜CS16　仕様を要求文脈で扱う範囲](requirements.md)
- [B0 の前提案　モジュールを何として検査するか](module-boundary.md)
- [B0　提供者を選ぶ前に利用側を検査する](b0.md)
- [B1　プロジェクトを検査し、型から入出力を決めて実行する](b1.md)

### 帰納型と実行の接続

- [B2.0　分岐と帰納法を現在の核へどう入れるか](b20.md)
- [B2.1a・B2.1b　分岐前の使用量と構築子の導入](b21.md)
- [B2.2　非再帰の依存 case を検査して実行する](b22.md)
- [B2.2a〜f　yuta を使って yuta を拡張する](b22-extension.md)
- [B2.2p　実行安全性・部分正当性・停止性](b22-guarantees.md)
- [B2.2g〜i　帰納型の値を関数で渡し、分岐後の処理を共有する](b22-join.md)
- [B2.2j　検査した分岐と共有コードの意味保存](b22-meaning.md)
- [B2.2k　置換と値の束縛が一致する条件](b22-substitution.md)
- [B2.2l　Ready はどこから来るか](b22-ready.md)
- [B2.2m　論理型から実行型をどこまで導けるか](b22-derive.md)
- [B2.2n　同じ部品を複数の型で利用する](b22-realization.md)
- [B2.2o　型変換と実行契約の具体化](b22-residual.md)
- [B2.2 統合レビュー　帰納型の本体開発へ戻る](b22-review.md)

### 帰納型の本体と交換

- [B2.3a　関数と対の中を通る Result](b23a.md)
- [B2.3b　直接再帰する子と構造的な減少](b23b.md)
- [B2.3c〜h　論理的な木から実行と資源使用を考える](b23c.md)
- [B2.4　構築子の宣言から case と fold を実行する](b24.md)
- [B2.5　構築した項から依存する結果まで](b25.md)
- [B2.5a　宣言から実装と証明を一緒に作る](b25a.md)
- [B2.5b・c　何を受け取り、どう子を使うか](b25bc.md)
- [B2.5d〜f　Vector の添字、公開範囲、表現交換](b25def.md)
- [B2.6　ファイルから帰納型を定義して実行する](b26.md)
- [B2.7　検査した関数の出力を次の関数に渡す](b27.md)
- [B2.8　変換を拒否したら原本を返す](b28.md)

### 仕様から実装と証拠を求める

- [A7　仕様から実装と証明を作り、仕様の不足を調べる](a7.md)
- [A7.13〜18　どの性質を残せば、別の実装を生成できるか](a713.md)
- [A7.6〜A7.12　実装を参考に別の実装を作る](a76.md)
- [A8・A7.19　旧データを保ってストアを交換する](a8.md)
- [B3.0　仕様だけから実装と証明を作る](b30.md)
- [B3.1　結果の条件から部品の合成順を発見する](b31.md)
- [B3.2a　可変長の入力を列挙せずに関係を合成する](b32a.md)
- [B3.2b　局所証明から合成した関数の保証を作る](b32b.md)
- [B3.2c　最終仕様から必要な中間仕様を逆算する](b32c.md)

### 再帰、補助状態、残る要求を発見する

- [B3.2d 予備検証　子の要求から再帰呼び出しと帰納仮説を作る](b32d-pilot.md)
- [B3.2d 再利用できる要求を発見する](b32d.md)
- [B3.2e　反例から内部仕様の表現を発見する](b32e.md)
- [B3.2f　生成が止まったとき、計算を足すか、情報を足すか](b32f.md)
- [B3.2g　残された要求からどこまで導出できるか](b32g.md)
- [B3.2h　残された要求から計算順序と部品の分割を選ぶ](b32h.md)
- [B3.2i.1〜3　長さの上限を置かずに、残る要求から累積引数を作る](b32i.md)
- [B3.2j　異なる要求を同じ仕組みで補完できるか](b32j.md)

### 世界、資源、相互作用の意味論

- [yuta が提供する原理と、製品が選ぶ実行世界](open-programs.md)
- [yuta の世界と状態遷移](worlds.md)
- [世界・状態・資源・環境・履歴の設計](world-semantics.md)
- [K11.H　資源の合成と操作の実行をどこから導くか](resource-principles.md)
- [K11.H　応答を受けて次の操作を決める](dialog.md)
- [K11.H　応答の型、再開権、失敗時の資源返却](dialog-boundary.md)
- [K11.H　構築した部品を交換しても振る舞いを保てる条件](h1-h7.md)

### 交換・再検査の原型

- [K10.0　最初のソースファイルを検査して実行する](k10.md)
- [K10.1　同じ型の実装を法則で区別する](k101.md)
- [K10.2　拒否されたときだけ権限を受け取り直す](k102.md)
- [K10.3　保存方法を変えても利用側の証明を使えるか](k103.md)
- [K10.4　保存部品を交換するとき、どの証拠を補えるか](k104.md)
- [K10.5　読み出し実装を交換しても、借りたバッファを一度だけ返せるか](k105.md)
- [K10.6a〜d　yuta 自身で書ける範囲](k106.md)
- [K10.6　論理核と部品の結合方式を選ぶ](k106-results.md)
- [K11　実装を展開せずに呼び、交換で何が残るかを調べる](k11.md)
- [K11.8　提供者の証明を利用側で繰り返し使う](k118.md)
- [K11　証明済みの宣言を共有して実装を交換する](linker.md)
- [K11.H　所有、操作、再開、回収の共通規則](authority.md)
- [K11　独立配布した部品の再検証と結合](delivery.md)
- [K11.H　左のバッファだけを書き換える](buffer.md)
- [K11.H　バッファの仕様・実装・証明を yuta で書く](verified-buffer.md)

### 旧設計と論理核の比較記録

- [旧候補と実験の記録](history.md)
- [yuta の基本設計　部品を交換しても保証を維持する（A0 以前の記録）](architecture-pre-a0.md)
- [yuta の開発計画と設計の判断基準（A0 以前の記録）](plan-pre-a0.md)
- [yuta の論理核に何を仮定し、何を導くか](principles.md)
- [論理核の設計](kernel.md)
- [yuta の論理核は何を保証するか](kernel-design.md)
- [yuta の論理核を置換から設計する](kernel-direction.md)
- [R4 の続き　型変換規則の採否をどう決めるか](conversion-plan.md)
- [M0 の実装と保証範囲](m0.md)
- [K2　置換から組み立てる依存型論理核](k2.md)
- [K3　項に一意に対応する情報と、実行可能性](k3.md)
- [K7　原始 Σ を持つ論理核の開発候補](k7.md)
- [Candidate　Σ を含む以前の論理核候補](candidate.md)
