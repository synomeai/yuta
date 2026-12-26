# yuta 本体の研究・開発索引

## 最初に読む

- [yuta の原則](principles.md)　エコシステムの判断で迷ったときに引く。根拠の定理と、まだ言えないことを並べる。
- [一つの言葉での書き方](language.md)　Spec、Impl、Proof を同じ構文で書く。コマンドは `yuta`。
- [理論の地図](theory.md)　定義、判定規則、主定理を依存の順に並べ、証明の状態と対象の核を示す。
- [仮説と検証結果の一覧](hypotheses.md)　成立、反証、条件付き、未決着と、その根拠。新しい仮説の試し方もここにある。
- [完成条件と実装順序](v5-completion.md)

2026-12-25 に、今の核、`Surface/`、証明、手順のどれも説明していない開発記録を消した。残した結論と反例、消した文書の読み方は[消した文書と、残す結論](archived-docs.md)にある。タグは `archive/old-docs`。ほかの文書に `docs/b32h.md` のようにリンクなしで書いてあり、`docs/` にないものは、次のように読む。

```sh
git show archive/old-docs:docs/b32h.md
```

2026-12-26 に、UK より前の試作核と、使われなくなった証明の Lean ファイルを消した。タグは `archive/before-proof-cleanup`。文書や `research/notes/` にリンクなしで書いてあり、main にない Lean のパスと `lake build` の対象は、このタグで読む。何を消し、何を候補として残したかは[理論の地図](theory.md#消した証明と残した候補)にある。

```sh
git show archive/before-proof-cleanup:K2/Typing.lean
git switch --detach archive/before-proof-cleanup   # 当時のコマンドを動かす
```

## 処理系と書き方

- [名前が何を指すか](surface-names.md)　局所束縛、モジュールの可視性、自由参照と再帰の関係。S1。
- [Surface の情報消去と要求の合成](surface-results.md)　S1〜S6 の証明、反例、実装範囲と未解決点。
- [名前解決の後に何を残すか](after-names.md)　局所参照の位置、実行機械での名前消去、復元できない観測。

- [穴を埋める、比べる、交換する](one-search.md)　仕様からの生成、候補の探索、仕様の比較、状態の交換を1つの操作にした。UK-H22。
- [以前の例の行き先](one-examples.md)、[一つの言葉にする設計](one-language.md)
- [不要だった制限](one-limits.md)　外した制限、残した制限と理由。UK-H19。
- [入力の深さの上限](input-size.md)　長い入力で止まる原因と、環境による正規化。UK-H14、UK-H17。
- [評価と正規化の実装](evaluators.md)　UK-H23 の整理と、その後に導入した M1 の直接正規化。
- [yuta で書いたコード生成](yuta-codegen.md)、[字句解析](yuta-lexer.md)、[構文解析](yuta-parser.md)　処理系の部品を yuta で書き、正しさを yuta で証明した例。
- [仕様に実装が入り込むか](spec-leak.md)　状態の表す関係を仕様の穴にする書き方。UK-H36。
- [外の世界とつなぐ](outside.md)　道具を1歩の関数、外の世界を選択を受け取る関数で書く。UK-H41。
- [バイト列と機械の数](bytes.md)　検査は1回、適用は何度でも。バイトの速い実装は、元のコードと全部のバイトで照合する。UK-H42。
- [構成子を関数として渡すことと、数の書き方](short-forms.md)　型から決まる短い書き方を、完全な形に書き下してから読む。UK-H45、UK-H46、UK-H47。
- [本の貸し出し管理を .yuta だけで書く](uk-h8-lending.md)、[内部の形を仕様に書かずに部品を交換する](uk-h3.md)
- [外したコマンドと、失われた機能](removed-commands.md)　作り直すときの出発点。[旧核から UK への移行の記録](uk-migration.md)

## 核 UK の定理

- [強正規化と無矛盾性](uk-normalization.md)
- [置換の統一](uk-substitution.md)　代入、穴埋め、定義の展開、部品の接続を1つの定理にした UK-H13。
- [宣言 Σ を1本の列にする](declarations.md)　UK-H27。
- [1つの文脈](one-context.md)　`yuta` が今使う検査器、接続、実行。大域の定数と局所変数を同じ文脈に置く。規則、証明したこと、残っていること。UK-H39。
- [接続](uk-linking.md)　つないだ後の監査を省いた UK-H21。
- [穴を埋める順序](uk-hole-order.md)　並行に埋めた穴を合わせられる条件と、作業の決まり。UK-H15。
- [観測の統一](uk-observation.md)　交換、状態の移行、コンパイラの正しさを1つの関係で扱う UK-H16。
- [使用回数を数えない法則](uk-uncounted.md)　UK-H18。[型を返す match](large-elimination.md)　UK-H24。[待っている match の型の共有](shared-matches.md)　核の共有の規則を広げる検証と、今の核で書く深い再帰。UK-H25。[再帰した部品を、結果と一緒に使う](kept-parts.md)　UK-H28。
- 保存則: [全体](uk3.md)、[置換](uk3-substitution.md)、[簡約](uk3-reduction.md)、[資源と実行](uk3-execution.md)、[計算の証拠](uk3g1-9.md)
- 共通項の再利用と実行: [UK3.5](uk35.md)、[再生と実行の接続](uk35-integration.md)、[UK4](uk4.md)
- 統一仮説: [受理の統一](uk-unification.md)、[部分解の引き継ぎ](uk-handoff.md)、[交換後に何が解けるか](uk-residual-exchange.md)、[モデルを証明項に還元する](uk-model.md)
- 規則を決めた経緯: [UK0](uk0.md)、[UK1.0](uk10.md)、[UK1.1](uk11.md)、[UK2](uk2.md)、[UK2.G1](uk2g1.md)、[UK2.G2〜G8](uk2g2-8.md)、[UK2.G9〜G13](uk2g9-13.md)、[UK2.5](uk25.md)

## M1　自己適用に必要な論理核

- [M1](m1-kernel.md)　生成器を信頼せずに要求列を受理する条件。
- [M1-K4](m1-k4.md)、[部品を安全な置換で表す条件](m1-wires.md)　合成、共有、循環のどこまでが置換か。
- [M1-K6〜K8](m1-boundaries.md)　交換の条件、必要な情報、独立に選べる最細分割。
- [M1-N1](m1-fuel-free.md)　燃料なしの型判定。[M1-N2〜N4](m1-admission.md)　統合判断。[M1-N5](m1-audit.md)　空環境からの監査。
- [M1-N6](m1-unified.md)　型と使用量の同時導出。[M1-N7](m1-preservation.md)　部品の契約の導出。[M1-N7a〜f](m1-direct-normalization.md)　正規化の統合。
- [M1-A10](m1-batch.md)　同時要求と合計予算。
- [Phase B](phase-b.md)　全体の要求から部分の契約を導く。最弱条件、有限化、必要な依存、独立分割。
- [Phase B′](phase-b-prime.md)　受理の再構成、捕捉と反復、資源代数、実際の利用文脈。
- [本番の検査器と M1 の比較](one-checker.md)　合否の食い違いは0件。型と使用量を1回の走査で判定する方法、時間、置き換えに残る条件。UK-H26、UK-H29。

## 仕様と部品の境界

- [AI が仕様まで書くとき、誰が何を決めるか](b40.md)、[仕様が変わったときに再利用できるもの](b45.md)
- [仕様から、機械で進める仕事と判断を求める仕事を分ける](b43e.md)
- [コンポーネント間で何を共有するか](component-boundary.md)、[何を同じと見なせるか](identity.md)
- [構成から仕様を書く](construction-spec.md)、[仕様を要求文脈で扱う範囲](requirements.md)
- [補完の数学](math.md)、[未完成のソフトウェアの共通表現](open-program.md)、[処理系自身の設計案](toolchain.md)
- [yuta が自分自身を作り替え続けられる条件](ecosystem.md)　変更の後も保守を続けられることを最大不動点で表す提案。[yuta を一つの言語体系にする](yuta-integration.md)　統合の提案と、その後に実現した部分。

## 資源と外の世界

これから入出力を設計するときに読む。模型の結果で、今の `yuta` にはまだ入っていない。

- [提供する原理と、製品が選ぶ実行世界](open-programs.md)、[世界と状態遷移](worlds.md)、[世界・状態・資源・環境・履歴](world-semantics.md)
- [所有、操作、再開、回収の共通規則](authority.md)、[資源の合成と操作の実行](resource-principles.md)、[線形束縛と実行時の所有権](allocation.md)
- [応答を受けて次の操作を決める](dialog.md)、[応答の型、再開権、失敗時の返却](dialog-boundary.md)、[交換しても振る舞いを保てる条件](k11-h1-h7.md)
- [独立配布した部品の再検証と結合](delivery.md)
- 束縛の規則: [使用量から導出する](grade-contracts.md)、[第六の束縛 (ω,1)](mixed-use.md)

## 以前の核の記録

以前の核の証明が main に残っているもの。[M0](m0.md)、[K2](k2.md)、[K3](k3.md)

## 研究フォルダ

[案内](../research/README.md)　ノート、実験、スクリプトを種類から探す。[CS・T〜Z の研究総覧](../research/notes/csz/README.md)、[基礎研究の索引](../research/foundations/README.md)、[統合レビュー](../research/foundations/review.md)
