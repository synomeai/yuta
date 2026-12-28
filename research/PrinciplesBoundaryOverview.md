# yuta 研究総覧

2026-12-22　F19〜R1、CS1〜48、T〜X、Z1〜Z5補論を整理。本体は B2.5b・c(`docs/b25bc.md`) まで照合した。

**同じ問いを再度立てる前に、何を変えて何を保存するのかを照合する。** 例えば「同じ型なら交換できるか」には反例がある。「どの公開保証を残せば、旧データを新しい実装で読めるか」には、旧書込みと新読取りの合成を調べるという具体的な答えがある。

[重複していた問いと未解決点](PrinciplesOpenQuestions.md) · [共通実用例 E1〜E10](WorldGuarantee.md) · 本体の基本設計(`docs/architecture.md`) · 開発計画(`docs/plan.md`)

## まず押さえる結論

ソフトウェアについて、誰が何を選べるか、どの環境で動かすか、何を観測するかを決める。これらを固定すると、区別すべき状態、公開すべき情報、交換を許せる範囲を求められる。選択権や観測を変えると答えも変わる。研究全体で唯一の最小コアが決まったという結論は出ていない。

| 知りたいこと | 現時点の答え | 証明・反例への入口 |
|---|---|---|
| 可能な動作を全て列挙すれば保証が分かるか | 選択する主体と時点を失うと、環境に対して必ず成功できるかが分からない | [F19](EarlyIndependentExchange.md)・[R1](EarlyPrimitiveNarrowed.md) |
| 構成も振る舞いとして扱えるか | 許した変更と実行で区別できない二構成に、同じ合否を返す条件なら扱える。由来や非公開の依存は消える場合がある | [交換してから実行すると、構成の何が分かるか](ExchangeDesignIntervention.md)・[Spec・Impl・Proof は数学的に必然か](WorldContract.md) |
| 状態や公開情報は最小化できるか | 将来の質問に決まった答えを返す場合は、答えの違いで分類できる。複数の正答から選べる場合には最も粗い分類が存在しない例がある | [将来の変更からインターフェースを逆算する](ExchangeProtocol.md)・[履歴・操作・観測から状態を導く](WorldHistory.md) |
| 型が同じなら交換できるか | 順序を逆にした対は型も使用量も同じ。順序が公開保証なら区別が必要 | [yuta の研究成果と数学的前提の棚卸し](PrinciplesPremises.md)・[Z5補論](WorldContractTypes.md) |
| 使用量は何種類必要か | 現行の需要は6種類、束縛モードは5種類。適合判定だけに限る場合と、実行側の使用上限まで問う場合では必要な区別が違う | [X](ResourcesPermissions.md)・[yuta の研究成果と数学的前提の棚卸し](PrinciplesPremises.md)・[混合使用](../docs/design/mixed-use.md) |
| 使用量だけで借用を検査できるか | 返却 A、返却 B、書込み W の順を ABW から AWB にすると合否が変わる。需要と消去後の W は同じ | [U](ResourcesUsageTrace.md)・[合成から置換をどこまで復元できるか](WorldHistoryCompose.md) |
| 合成と置換は同じか | 任意の出力の組と各出力の選択があれば相互復元できる。恒等・結合則だけから複製許可は出ない | [合成から置換をどこまで復元できるか](WorldHistoryCompose.md) |
| Spec・Impl・Proof を核で三分割する必要があるか | 型族で書ける保証は依存対にまとめられる。未実装の仕様、証拠の参照先、どの実装への証明かは、必要に応じて保持する | [CS9〜16](../docs/design/requirements.md)・[Spec・Impl・Proof は数学的に必然か](WorldContract.md) |
| 型付けで全て検査できるか | 現行の HasType には全期待型で同じ合否になる線形使用と重複使用がある。Accepted は使用計画と予算も検査する | [Z5補論](WorldContractTypes.md) |
| どの検査を再利用できるか | 論理証拠の移送と予算付き検査結果の再現は別。全リンクの結果一致には現在の選択・資源監査を残した | [型の導出と CS41〜CS48　どの区別を残せば証明を使い回せるか](PrinciplesSemanticType.md)・[Z5補論](WorldContractTypes.md) |

## 研究記録の置き場所

| 系列 | 扱う範囲 | 証明と実験 |
|---|---|---|
| [基礎研究 F19〜F21・Basis・Primitives・Bridge・B2〜B9・R1](EarlyFoundations.md) | 構築、対話、変更、戦略、進行性 | 初期15本の原記録と K11 統合レビュー。R2 は下書き |
| [構成・変更 CS1〜48](ExchangeDesign.md) | 部品の境界、分業、変更、最小の公開情報、増分検証 | 6本と関連する Lean・Python |
| [型・資源 T〜X](ResourcesOverview.md) | 使用量、置換、権限保存、捕捉と再利用 | 5本と関連する Lean・Python |
| [統合研究 Z1〜Z5補論](WorldIntegration.md) | 共通例、状態、合成、契約、型と項 | 6本と関連する Lean・Python |

シリーズ名の衝突に注意。例えば[基礎研究の B2](EarlyPartsVerified.md) は局所証明と公開型を扱う。本体の B2(`docs/b20.md`) は実装の工程である。古い [K10.6 Zero](EarlyZeroUse.md) は過去の判断を追うときに読む。報告用のパッチや単独の写しは作成時点の記録であり、最新版はこのリポジトリから参照する。

## 証明を読むときの区別

- **本体に対する定理**では YutaCore や YutaRun の実定義と仮定を見る。例は Pair.resourceGap(`research/CSZ/Z5Type.lean`)。
- **数学モデルの定理**では対象範囲を見る。例は [State.corresponds](WorldContractState.lean)。決定的な部分状態変換での結果を実メモリに移すには対応証明が要る。
- **具体例と有限検算**では入力範囲を見る。例は Buffer の検査(`research/CSZ/Z5System.lean`)と[有限状態の列挙](scripts/finite/z5_type_finite.py)。
- **採用判断**は基本設計(`docs/architecture.md`)と本体の計画(`docs/plan.md`)で確認する。証明があることと本体への採用は区別する。

## 次に記録を追加するとき

同じ問いの前提・観測・反例が変わらなければ既存の記録に追記する。新しい結果には、既存のどの結論を引き継いだか、差分、成立条件、反例、検証範囲、再現方法を残す。系列の README から原記録とコードへリンクし、結論が変わればこの表と[未解決点](PrinciplesOpenQuestions.md)を直す。開発順序や採用判断が変わったときに本体計画を更新する。

索引と参照先はリポジトリのルートで `python3 research/scripts/foundations/check.py index` により確認できる。証明と実験は各系列の再現手順で別途実行する。
