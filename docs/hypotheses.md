# 仮説と検証結果の一覧

仮説を1行ずつ並べ、結果、根拠、結論を更新した文書を引けるようにした。経緯と限界の詳細は、各節の見出しの下にある元の文書に書いてある。リンクのない `docs/x.md` は消した文書で、`git show archive/old-docs:docs/x.md` で読める。

## 仮説の試し方

本体を散らかさないため、実験は1つの仮説につき1本のブランチで行う。**登録と結果は、どちらも必ず `main` のこの文書に書く。** ブランチを消しても結論が残る。

1. 始める前に、`main` の「検証中の仮説」へ番号、主張、判定基準、ブランチ名を書いてコミットする。
2. `main` から `exp/<番号>` を切り、実験のファイルはそこにだけ置く。例は `exp/UK-H12`。
3. 結果が出たら、`main` の「検証中の仮説」から行を外し、該当する系列の表に結果と根拠を書く。
4. 成立して本体に使う場合は、必要な定理だけを `main` に書き直す。実験ブランチはマージしない。
5. 実験ブランチの最後のコミットに `archive/<番号>` のタグを付け、タグ名を表の根拠に書いてからブランチを消す。反証や未決着でも同じにする。

タグから当時のファイルを開くには `git switch --detach archive/UK-H12` を使う。

## 検証中の仮説

| 番号 | 主張 | 判定基準 | ブランチ |
|---|---|---|---|
| なし | | | |

## 読み方

| 結果 | 意味 |
|---|---|
| 成立 | 書かれた範囲で、証明または全数の照合ができた |
| 条件付き | 前提や対象を絞れば成り立つ。または一部だけ確かめた |
| 反証 | 反例がある |
| 未決着 | 判定した記録がない、または保留した |

| 根拠 | 意味 |
|---|---|
| 証明 | Lean の定理。`名前` は定理または定義の名前 |
| 実験 | 有限個の例、列挙、CLI の試験、計測。一般の場合は示さない |
| 判断 | 検証を踏まえた設計上の選択 |

「成立」は製品全体の保証を意味しない。多くは試作核や模型の上での結果である。

## 番号の付け方

H で始まる番号が5つの別の系列で使われていたため、系列名を前に付けた。以前のコミットを読むときは次の表で対応を引く。

| 新しい番号 | 以前の番号 | 対象 | 元の文書 |
|---|---|---|---|
| M0-H01〜H21 | H01〜H21 | 最初の論理核の境界 | [H01〜H05](../research/notes/topics/m0-h01-h05.md)、[H06〜H10](../research/notes/topics/post-sigma.md)、[H11〜H15](../research/notes/topics/contracts.md)、[H16〜H21](../research/notes/topics/architecture.md) |
| R4-H1〜H9 | H1〜H9 | 型変換を加えた後の論理核の再検討 | 検証の順序(`docs/history.md`) |
| S-H1〜H9 | H1〜H9 | 評価戦略と消去 | [strategy.md](../research/notes/topics/strategy.md) |
| K11-H1〜H7 | H1〜H7 | 部品の構築と交換 | [k11-h1-h7.md](design/k11-h1-h7.md) |
| UK-H1〜H3 | H1〜H3、統一仮説 1 | 部分解の交換と引き継ぎ | [uk-residual-exchange.md](history/uk-residual-exchange.md)、[uk-handoff.md](history/uk-handoff.md) |

ファイル名と Lean の名前空間も次のように変えた。

| 以前 | 現在 |
|---|---|
| `docs/h1-h7.md` | `docs/design/k11-h1-h7.md` |
| `research/notes/topics/hypotheses.md` | `research/notes/topics/m0-h01-h05.md` |
| `research/notes/topics/h1-sharing.md` | `research/notes/topics/r4-h1-sharing.md` |
| `research/notes/topics/h2-capabilities.md` | `research/notes/topics/r4-h2-capabilities.md` |
| `Yuta.Pilot.H2` | `Yuta.Pilot.R4H2` |

新しい仮説には、系列名と続きの番号を付ける。元の文書で番号のない仮説には、この一覧で表の順に番号を付けた(K76、K80、P0、B62L、UKU、GP)。

過去の仮説には、判定基準を事前に決めた記録がほとんどない。後から補わず、結果だけを載せる。KB1〜KB12 の受入条件は 計画(`docs/kb-boundaries.md`) にある。

## M1　自己適用に必要な論理核

[受理の境界と反例](kernel/m1-kernel.md)

| 番号 | 主張 | 結果 | 根拠 |
|---|---|---|---|
| M1-K1 | 固定した同時要求列の受理は、過不足のない対応・要求形成・候補の推論・型の照合・総使用量の判定で特徴付けられる | 成立 | [boundary と accepted](../research/AdmissionBoundary.lean)。任意の候補推論予算。確認を弱めた反例と16通りの照合。実験タグ `archive/M1-K1`。全構文の最小性は未決着 |
| M1-K4 | 関数適用・DI・リンク・穴埋めを文脈間の置換で説明できる | 条件付き | [証明と反例](kernel/m1-k4.md)。同一環境で安全な置換は合成できる。型だけでは線形資源が衝突し、局所置換だけでは外部名が変わらない。実験タグ `archive/M1-K4` |
| M1-K4a | 外部名を局所変数に変換して充足できる | 条件付き | [結果](kernel/m1-wires.md)。全12構文で直接解決と一致。環境の移送はこの実験では未証明で、その後 UK-H13 の `Yuta.Metatheory.Morphism.typed` が条件付きで証明した。実験タグ `archive/M1-K4a` |
| M1-K4b | 部品を安全な置換として一意に表せる | 条件付き | [結果](kernel/m1-wires.md)。後続結合と可換であることが必要十分。観測同値版、交換後の移行、反例を証明。実験タグ `archive/M1-K4b` |
| M1-K4c | 共有・分岐・並列の合成を同じ規則で扱える | 条件付き | [結果](kernel/m1-wires.md)。同時は線形資源の排他的分配、択一は両枝での使用。単一規則は反証。実験タグ `archive/M1-K4c` |
| M1-K4d | 循環も有限な置換の反復で解決できる | 反証 | [結果](kernel/m1-wires.md)。有界ランクなら一意に収束。循環には解なし、複数解、一意でも振動の例がある。実験タグ `archive/M1-K4d` |
| M1-K4e | 実リンカーを局所置換で置き換えられる | 条件付き | [結果](kernel/m1-wires.md)。全域版の名前置換との一致条件を証明。選択や拒否には別の情報が必要。実験タグ `archive/M1-K4e` |
| M1-K8 | 構築の前後で部品を交換できる | 条件付き | [結果](kernel/m1-boundaries.md)。両側の接続を含む最大の同値を証明。片側だけでは反例あり。タグ `archive/M1-K8` |
| M1-K6 | 判断に必要な最小依存を観測から復元できる | 条件付き | [結果](kernel/m1-boundaries.md)。有限独立な変更で一意。連動する変更に反例。型検査とコード生成の依存を区別。タグ `archive/M1-K6` |
| M1-K7 | 要求から部品境界と最小インターフェースが定まる | 条件付き | [結果](kernel/m1-boundaries.md)。独立な最細分割を証明。Queue の8構成と Surface の全115,975分割を比較。タグ `archive/M1-K7` |
| M1-N1 | 強正規化から燃料なしの変換・型検査を導ける | 条件付き | [結果](kernel/m1-fuel-free.md)。全12構文で型判定の必要十分条件を証明。環境に監査と Schema を仮定。共有の拒否は別。タグ `archive/M1-N1` |
| M1-N2 | 環境監査から Schema が導ける | 成立 | [結果](kernel/m1-admission.md)。監査済みの全環境で auditedSchema、decideType_iff。タグ `archive/M1-N2` |
| M1-N3 | 型・資源・共有・捕捉を統合した宣言的判断を定義できる | 成立 | [結果](kernel/m1-admission.md)。Admits から Judges・Spends・InBudget を導出。共有と捕捉の反例も証明。タグ `archive/M1-N3` |
| M1-N4 | 統合判断と実行可能な検査器の合否が一致する | 監査済み環境で成立 | [結果](kernel/m1-admission.md)。acceptIn_iff。任意の入力では accept_iff の右辺に監査成功が必要。現行 Request.check の完全性は productionGap で反証。タグ `archive/M1-N4` |
| M1-N5 | 空環境から監査と要求判定の固定上限を除ける | 閉じた環境で成立 | [結果](kernel/m1-audit.md)。audit_iff、accepts_admits、checkIn_iff。旧監査の固定上限と Admits 単独に反例。タグ `archive/M1-N5` |
| M1-N6 | 型と使用量の同時導出、置換と簡約の資源保証 | 同値と予算保存が成立。使用量の完全一致は反証 | [結果](kernel/m1-unified.md)。簡約先の Allow は一般に未証明。タグ `archive/M1-N6` |
| M1-N7a〜f（正規化） | 内部燃料・再試行なしの正規化に統合できる | M1 で成立。全生項への拡張は反証 | [結果](kernel/m1-direct-normalization.md)。機械の表示は条件付き |
| M1-N7 | 同時導出の保存と利用側の契約 | 全構文で再受理。予算なしの簡約、Assignment と Safe のみの置換は反証 | [結果](kernel/m1-preservation.md)。資源試験の保存と Within の同値。タグ `archive/M1-N7` |
| M1-A10 | 同時要求の宣言的判断と全域判定の必要十分性 | 共通文脈の独立な非空列で成立 | [結果](kernel/m1-batch.md)。checkBatch_iff、singleton_eq、factors_append、名前付き照合と再受理。タグ `archive/M1-A10` |
| M1-B1 | 全体の要求から部分の最弱条件を得られる | 成立 | [結果](kernel/phase-b.md)。weakest、remaining_iff、finish_eq、exactPart。タグ `archive/M1-B1` |
| M1-B2 | 部分要求の逆算と合成は整合する | 失敗を含めて成立 | [結果](kernel/phase-b.md)。chain_iff、lostPath、stagedBatch。タグ `archive/M1-B2` |
| M1-B3 | 利用文脈から契約を復元できる | 資源残余は三つの試験で識別可能 | [結果](kernel/phase-b.md)。minimalInfo、advance_eq。タグ `archive/M1-B3` |
| M1-B4 | 全利用文脈に対する契約を有限化できる条件 | 有限個の合否パターンと有限識別試験が同値 | [結果](kernel/phase-b.md)。finite_iff、unbounded。タグ `archive/M1-B4` |
| M1-B5 | 型と使用量から共有と捕捉を復元できるか | 型と使用量だけでは反証。局所検査後は同時予算で成立 | [結果](kernel/phase-b.md)。noAccountClassifier、afterFactor。タグ `archive/M1-B5` |
| M1-B6 | 要求から必要な依存を復元できるか | 有限直積で最小依存あり。制約された領域に反例 | [結果](kernel/phase-b.md)。exactSupport、leastSupport、noLeast。タグ `archive/M1-B6` |
| M1-B7 | 二つの部分要求を独立に分けられる条件 | 既存五モードで下限ゼロと同値 | [結果](kernel/phase-b.md)。independentMode、residualCriterion。タグ `archive/M1-B7` |
| M1-BP1 | 判断の再構成に必要な情報 | 受理の証拠は復元可能。監査・許可省略に反例 | [結果](kernel/phase-b-prime.md)。reconstruct、uniqueBill。タグ `archive/M1-BP1` |
| M1-BP2 | 単一と同時の出力規則を一つに統合できるか | 出力条件を統合し旧定義と同値 | [結果](kernel/phase-b-prime.md)。single、batch。タグ `archive/M1-BP2` |
| M1-BP3 | 共有と捕捉を複製可能性から導出できるか | 捕捉の同値と共有証拠の必要条件を導出 | [結果](kernel/phase-b-prime.md)。arbitrary、triggerOnly。タグ `archive/M1-BP3` |
| M1-BP4 | 資源代数を変えても残る原理は何か | 結合則は必要十分。有限上限では二回と任意回は別 | [結果](kernel/phase-b-prime.md)。staging、finiteCap、twiceInsufficient。タグ `archive/M1-BP4` |
| M1-BP5 | 資源契約の識別試験を実際の項で実現できるか | 同一型の三項で一変数の残余を完全識別 | [結果](kernel/phase-b-prime.md)。exactTests、restricted。タグ `archive/M1-BP5` |

## UK 系　統合論理核

### UK-H　部分解の交換と引き継ぎ

[交換](history/uk-residual-exchange.md)・[引き継ぎ](history/uk-handoff.md)

| 番号 | 主張 | 結果 | 根拠 | 後の更新 |
|---|---|---|---|---|
| UK-H1 | 部品を交換しても、完成できた要求は完成できる | 条件付き | 証明 `preserve`。利用者に見える各組について解の存在が保たれることが必要十分。各欄の候補だけの比較では反例 `lostCorrelation` | 証拠の再利用はより強い条件 |
| UK-H2 | 途中まで埋めた引数列を引き継いでも、一括検査と合否が一致する | 条件付き | 証明 `runExact`、`stagedIff`。検査環境を固定し、項・残りの宣言・累積使用量を渡す場合。実験56件一致 | [GP](#gp一般原理) で必要な情報の条件を一般化 |
| UK-H3 | 内部の状態と形を仕様に書かず、操作の結果だけを約束にしても、表現の異なる部品を交換できる。当初の主張「先頭の項を非公開にしても残りの解を保てる」は着手前に書き換えた | 条件付き | 実験。操作列全体の結果だけを約束する仕様では、処理系を変えずに、2つの FIFO の `verify` と `exchange`、誤った部品の拒否、利用側の証明の再利用ができた。順序を誤る部品は7通りの証明をすべて拒否し、法則からの矛盾も yuta 内で導いた。操作を一つずつ公開する仕様は、状態の型の名前だけを公開できず書けない。型名だけを公開する試作では通った。利用側は証明だけを試し、プログラムの接続は未確認。詳細と判定基準は [UK-H3](surface/uk-h3.md)、タグ `archive/UK-H3` | 型名だけの公開は、入口の構文の設計で検討中 |
| UK-H4 | 検査に通ったプログラムと入力では、UK4 の実行結果と `Yuta.Term.norm` の計算結果が一致する | 成立 | 証明 `Yuta.ProgramEvaluation.Agreement.agreement`、`complete`、`converse`、`observeAgrees`。実行の停止も示す。`norm` の停止は示さない。タグ `archive/UK-H4` | [UK4](kernel/uk4.md) の d 節。`norm` の停止も UK-H7 で示せた(`settles`) |
| UK-H5 | UK3 の型の付く閉じた正規形は、型に応じた形をしている(Π なら λ、Σ なら組、帰納族なら構築子、宇宙なら型) | 成立 | 証明 `Yuta.Metatheory.Canonical.value`。環境についての前提は要らない。大域参照は正規形に数えず、先に定義へ展開する(`checkedValue`)。系 `emptyUnreachable`、`equalityValue`、`certifiedEmpty`。実験のタグは `archive/UK-H5` | UK-H7 の強正規化と合わせて無矛盾性が出た |
| UK-H6 | 型を止まる項の集まりとして読む論理関係で、宇宙の階層を区切らずに、UK3 の型付き項の強正規化を Lean で証明できる | 条件付き | 証明 `Yuta.Metatheory.strongNormalization`、`checkedNormalizes`。宇宙、変数、Π、λ、適用だけの項に限る。強正規化から `Yuta.Term.norm` の停止を導く `Yuta.Metatheory.SN.halts` は全構文で成立。Σ、帰納族、大域参照は未証明。登録は結果と同時に行った。タグ `archive/UK-H6` | UK-H7 が全構文に広げた。`checkedNormalizes` は `checkedHalts` に置き換えた |
| UK-H7 | UK-H6 の論理関係は Σ、添字のある帰納族、大域参照まで広げられ、検査に通った項すべての強正規化と、構築子のない型の無矛盾性を Lean で証明できる | 成立 | 証明 `Yuta.Metatheory.strongNormalization`、`checkedStrong`、`checkedHalts`、`canonicity`、`consistency`。環境の監査が前提で、`Request.check` に含まれる。核の規則は変えていない。登録は結果と同時に行った。タグ `archive/UK-H7` | [強正規化と無矛盾性の証明](kernel/uk-normalization.md) |
| UK-H8 | 新しい題材を、処理系を直さずに `.yuta` だけで、約束・部品・証明まで書き切れる | 条件付き | 実験。[本の貸し出し管理](surface/uk-h8-lending.md)で、作りの違う2部品の証明、両方向の `exchange`、不正な部品5件の拒否を確認。Lean の変更は0行。再帰型の欄に自分と1種類の型引数しか置けないため、「どの本を誰に」の履歴を自然な形で書けず、本ごとに操作を分けた。タグ `archive/UK-H8` | UK への切り替え後も同じ結果 |
| UK-H9 | 処理系を書くのに要る形(複数の型の欄、互いに再帰する型、2入力、破棄、複製)は、核を変えずに表せ、止めているのは入口の構文である | 条件付き | 実験。5つの関数で確認し、どれも UK2 の検査に通った。UK4 のコード生成は、複製と互いに再帰する型は通り、2入力と破棄は入力を先に並べた形だけ通る。関数を返す再帰は未対応。登録は後追い。タグ `archive/UK-H9` の `research/tests/ToolchainReach.lean` と `Tests/toolchain.py` | 入口の構文の設計を検討中 |
| UK-H10 | Spec、Impl、Proof を一つの構文と、UK2 への一本の変換で書ける。核は変えない | 条件付き | 核の変更は0行。以前は部品にできなかった6つの形を書いて動かせ、一階の5関数は UK4 と核の計算が一致した。Frame の2部品が同じ Spec に合格し、誤った部品は拒否された。`rewrite` と `match ... as` は、しばらく法則の中でしか受理されなかったが、照合を広げて関数の中でも使えるようにした。等式と無名関数の引数も場合分けできる。確かめたのは例と、わざと間違えた例まで。書いた法則と核の命題の照合は UK-H12。変換と新しい実行機械の正しさの証明はない | [書き方](language.md)、[設計](surface/one-language.md)、`Tests/one.py`、`research/tests/OneCodegen.lean`、タグ `archive/UK-H10` |
| UK-H11 | 書きかけのプログラムも仕様の穴も、文脈と型の付いた穴 `Γ ⊢ ?m : A` という一つの形で、核を変えずに表せる | 条件付き | 核の変更は0行。穴は型が `Γ → A` の未知の定数として置く。使えるものと求める型の表示、穴の中身を待つ等式、1回だけの値の分け方、全部埋めたときの受理を `Tests/one.py` で確認。仕様の穴と書きかけの穴は、中身で真偽が決まる等式の扱い(拒否か保留か)を分ける必要がある。穴の置き換えが型と使用量を保つことは証明せず、全体の再検査で補う。登録は後追い | [設計](surface/one-language.md)、[書き方](language.md)、タグ `archive/UK-H11` |
| UK-H12 | 一つの構文でも、書いた法則、型、関数と、核が検査したものが同じ意味かを、変換と別の手順で照合できる | 条件付き | 核の変更は0行。Examples の全部の例が照合に通り、変換後の項、法則、型を一か所ずつ変えた548件をすべて見つけた。変換の実装に「等式の両辺を同じにする」「両辺を入れ替える」誤りを入れる確認でも、偽の法則と、書いた文と違う命題を拒否した。共有するのは構文解析器、モジュールの見える範囲、型と番号の対応表、`norm`。法則でない関数の中の `match ... as`、`rewrite`、`fn` の引数の `match` は照合できず、拒否する。照合の正しさは証明していない。登録は後追い | [書き方](language.md)、`Yuta/Surface/Reread.lean`、`Tests/OneReread.lean`、タグ `archive/UK-H12` |
| UK-H13 | 代入、穴埋め、大域定義の展開、Spec への Impl の接続は、シグネチャの射による1つの作用の例で、型と、重み付きの和にした使用量を保つ | 条件付き | 証明 `Yuta.Metatheory.Morphism.typed`、`Filled.preserves`、`unfolding`、`Morphism.canonical`。先に反例を探し、受理された約15.4万件で違反0件。条件は、未知の型を elim しないこと、族の添字と構築子の一致、何回でも使える穴の中身が再利用できる資源だけを捕まえること。核の規則は変えていない。検査器の完全性は未証明。登録は結果と同時に行った | [置換の統一](kernel/uk-substitution.md)、タグ `archive/UK-H13` |
| UK-H14 | 入力の深さの上限は、閉じた呼び出しの照合に `Yuta.Term.norm` を使っていることから来る。閉じた項を値呼びの環境で評価すれば、核を変えずに、数千文字の入力を扱える | 条件付き | 証明 `Yuta.Metatheory.Closed.evalStar`、`agrees`。核の変更は0行(どちらの定理も UK-H17 の `Yuta.Metatheory.Compute.*` に置き換えた)。止まるのは照合の `norm 512` で、必要な燃料は深さ `n` に対し `2n` から `4n`。燃料だけ増やすと、スタックで分岐する関数で時間が指数になる。評価器に替えると、yuta で書いた字句解析器が10084文字のファイルを約0.3秒で読む。条件は `--run` の入力であること。法則の中の計算、ソースに書いた定数、添字に深い項がある型には核の上限が残った(UK-H17 で解消)。登録は後追い | [原因と対処](kernel/input-size.md)、`Tests/long.py`、タグ `archive/UK-H14` |
| UK-H15 | 独立した穴は、どの順に埋めても、別々に埋めて後で合わせても、結果が同じになる | 条件付き | 証明 `Yuta.Metatheory.anyOrder`、`Yuta.Metatheory.Merged.accepted`、`Yuta.Decision.Parallel.merge`。先に反例を探し、受理された約23.8万件で違反0件。条件は、他の穴を未知のまま中身を検査すること、参照が循環しないこと、線形資源の持ち主が先に決まっていること。`yuta` では149組中57組が衝突。タグ `archive/UK-H15` | [穴を埋める順序](kernel/uk-hole-order.md) |
| UK-H16 | 部品の交換、状態の移行、コンパイラの正しさは、1つのシミュレーション関係の例である | 条件付き | 証明 `Sim.compose`、`linearClients`、`copyingClients`、`exchange`、`Safe.twice`、`recoverable`、`compiler`。先に小さい機械で反例を探した。状態の関係だけでは足りず、入力と応答の対応と向きが要る。仕様の応答の一意性、中断時に元の状態を読めること、出力の対応の単射性は、関係の外の条件として残る。関数を取る操作の論理関係は合成で閉じない(`arrowGap`)。隠した型についてのパラメトリシティは未証明。登録は結果と同時に行った | [観測の統一](kernel/uk-observation.md)、タグ `archive/UK-H16` |
| UK-H17 | 核の型の比較で使う `norm 96` を、環境と、変数で止まった値を持つ正規化に替えても、比較の意味は変わらず、固定の深さの上限と、蓄積引数で分岐する関数での指数時間がなくなる | 条件付き | 証明 `Yuta.Metatheory.Compute.correct`、`agrees`。検査中の比較1,154,123回と無作為の項384,831個で `norm` との食い違いは0件。既存の定理は主張を変えずに通る。`rev` の1000段の法則は約0.06秒、スタックで分岐する関数の200文字の法則は0.01秒。例の検査時間の増加は最大13%。`compute` が型の付く項で必ず結果を返すことは、このときは未証明だった(UK-H23 で証明)。検査前の項を比べると終わらなくなるので、型付けの後にだけ比べることをコードの確認と試験 `diverging` で確かめた | [原因と対処](kernel/input-size.md)、`Tests/long.py`、タグ `archive/UK-H17` |
| UK-H18 | 法則は、何も消費しない検査で調べても無矛盾で、核を変えずに、資源の補題を何度でも使える | 条件付き | 証明 `Yuta.Metatheory.unspentConsistency`、`Yuta.Metatheory.surveySound`、`Yuta.Metatheory.Good.consistent`。偽の法則を狙った例はどれも拒否した。登録した5つの基準を満たした。条件は、そう調べた法則と、仕様の法則のうち `once` の引数を持つものを、関数から使わないこと(後者は新しい制限)。どの法則を数えないかは `Yuta/Surface/` が決め、`Yuta.Metatheory.survey` が何も消費しない検査で直接調べる(UK-H21 で、定数関数に包む処理をなくした)。タグ `archive/UK-H18` | [使用回数を数えない法則](kernel/uk-uncounted.md) |
| UK-H19 | 再帰の変換、照合、型引数、見える範囲の制限は、核を変えずに外せ、受理された法則の無矛盾性と、書いた文との照合は保たれる | 条件付き | 第1陣の結果。核の変更は0行。空の `match`、`fn` の中と型の中の `match`、型引数の組と関数、総称の相互再帰、見えるモジュール数の上限、ASCII 以外の名前などの制限を外した。隣り合う誤った例は拒否し(`Tests/one_limits.py`)、変換後の項を変えた1228件を照合がすべて見つけた。証明 `Yuta.Metatheory.apart`。照合の正しさは証明していない。続き(UK-H24 の規則の上、核の追加の変更は0行): 添字の情報、起こらない場合、互いに参照する型を、添字についての `match` で計算する動機にまとめた。変換後の項を変えた1492件をすべて見つけた。深い再帰は UK-H28 の規則の上で外した。組の同時の再帰は外していない | [不要だった制限](surface/one-limits.md)、タグ `archive/UK-H19-1`、`archive/UK-H19-2` |
| UK-H20 | 交換の定理は、UK-H16 の `Sim` とその追加条件の例として言い直せる | 条件付き | 証明。`Yuta.EvaluationModel.Unification.exchange`、`PolicyRefinement` の以前の定理、M1-K4b の機械の定理を同じ強さで導いてから消した。残るのは `PolicyRefinement.exchange` と、有限の証明書から使う `Yuta.ProgramEvaluation.Certificate.exchange`。M1-K8 の同値は、前後の接続を操作とする系の履歴の一致(`asSystem`)。どの接続を許すか、指定した抽象化に従うことは、履歴の包含からは出ない | [以前の定理との関係](kernel/uk-observation.md#以前の交換の定理との関係)、タグ `archive/UK-H20` |
| UK-H21 | 接続を UK-H13 の射として計算し、その条件だけを判定する関数が通れば、接続後の各定義の型と使用量は再検査なしで成り立つ | 条件付き | 証明 `Yuta.Metatheory.surveySound`、`Yuta.Metatheory.weaveSound`、`Yuta.Metatheory.weaveShares`、`Yuta.Metatheory.Good.consistent`。接続後の監査を `yuta` の通常の経路から外した。約56万個の部品で反例を探し、受理した約34万件に見直しで誤り0件。登録した基準(監査をしたときの合否と一致)は、1つの場合を除いて満たした。例外は、組の等式の番号の順が部品で違うプログラム(`Tests/OneLink.lean` の `numbered`)。以前は正しいのに拒否し、いまは受理する。つないだ結果は全体の監査に通るので、以前の接続の誤りとして直した。逆に、正しいのに拒否する誤りが導入後に1つ見つかり、直した(仕様が穴の上に書いた定義を両側が使う場合)。Codegen の検査は145秒から80秒になった。条件は、`Yuta/Surface/` が作る穴と中身の対応の正しさは証明していないこと。タグ `archive/UK-H21` | [接続](kernel/uk-linking.md) |
| UK-H22 | 仕様からの生成、書きかけの穴の候補探索、2つの仕様の比較、動いている状態の交換は、どれも「シグネチャの穴を埋め、通常の検査と照合で受理する」という1つの操作の例として、核を変えずに書ける | 条件付き | 実装と有限の試験。4つとも、見つけた項を文字にし、通常の構文解析、核の検査、照合をやり直して受理する。専用の受理の経路はない。乱数の900件を総当たりの正解と比べ、誤った答えは0件。以前の構文、変換、照合を消し、`UK4`、`UK35`、`Yuta.EvaluationModel.Unification`、`Yuta.Decision.Refinement` の定理は、検査済みの環境か入口の検査を引数に取る形で残した。条件は、探索が完全でないこと(比較の300件中130件は未決着)、交換できる状態が型の引数と添字を持たないこと、隠した型のパラメトリシティが未証明なこと | [穴を埋める、比べる、交換する](one-search.md)、[消えた定理と移した定理](kernel/uk-migration.md#以前の構文の撤去)、`Tests/search.py`、`research/tests/OneIncrement.lean`、タグ `archive/UK-H22`、`archive/yuta-old`(消す直前) |
| UK-H23 | `Yuta.Term.compute` は型の付く項で必ず結果を返す。これにより、検査器の比較から `Yuta.Decision.Total.nf` などの別の正規化を外せる | 条件付き | 証明 `Yuta.Metatheory.Compute.ends`、`Yuta.Metatheory.checkedComputes`。反例探しは UK-H17 の比較を使い、`norm` が結果を返した項で `compute` が返さなかったものは0件。`Yuta.Decision.Total.nf` は `compute` を呼ぶ形になり、`Yuta.Decision.Total` の定理は主張を変えずに通る。実行機械は役割が違うので残し、結果の一致 `Surface.Machine.agrees` を証明した(必ず結果を返すことは UK-H33)。条件は、上限が項ごとに十分大きいこと(固定の `2^40` で足りることは示していない)。`UK4` は増分コンパイルの定理が使うので残した。タグ `archive/UK-H23` | [評価の実装](kernel/evaluators.md) |
| UK-H24 | 大きな除去(`match` で型を返すこと)を核に入れても、強正規化、無矛盾性、使用量の保存は保たれる | 成立 | 証明。動機の値域を任意の `Typeₗ` に緩めても、強正規化、無矛盾性、型と使用量の保存、M1-N1〜N4 の完全性が `sorry` なしで通る。以前の導出は `l = 0` としてそのまま残る。先に反例を探し、狙った例は全部拒否した。本人の決定で核に入れた(2026-12-25)。欄の中の関数の引数側に自分自身を入れる制限は、外すと `Empty` の閉じた項が作れるので残す(`paradox`)。本番の検査器の受理から M1 の統合判断が従うことは、その後に証明した(UK-H32) | [型を返す match](kernel/large-elimination.md)、`UK3/ReducibleTests.lean`、タグ `archive/UK-H24` |
| UK-H25 | 核の `shareShape` を、変数で止まった `match` の型にも広げ、枝がすべて共有できるなら共有できるとしても、強正規化、無矛盾性、使用量の保存は保たれ、深い再帰と組の同時の再帰を1つの変換で書ける | 条件付き | 前半は証明。共有の判定は代入、簡約、接続で保たれ、閉じた具体例では以前の規則の形になる(`Yuta.Metatheory.Shares.anywhere`、`par`、`moved`、`closed`)。UK3 と M1 の定理は主張を変えずに通る。先に型6万個と閉じた具体例104,836個で反例を探し、0件。誤らせた4つの規則では見つかる。後半は、この規則がなくても今の核で書けた(`research/tests/DeepRecursion.lean`)ので、規則は main に入れない。`.yuta` からの変換は UK-H28 の後に入れた | [待っている match の型の共有](kernel/shared-matches.md)、タグ `archive/UK-H25` |
| UK-H26 | 上限に達しない入力では、本番の検査(`Env.extend`、`declare`、`declareData`、`Request.check`、`survey`)と `Yuta.Decision.Total` の判定(`globalR`、`familyR`、`decideRequest`)は、宣言1つごと、要求1つごとに同じ合否を返す。未解決の宣言(`.external`)を型だけ検査した仮定として環境に加え、数えない法則を `Allow` の `live = false` で調べるようにした M1 でも、`survey` と一致する | 条件付き | 実験。元の宣言と要求9,211件、1か所変えた332,198件、名前の参照529,200件で食い違い0件。数えない法則のない閉じた環境全体240件も一致。M1 の条件を1つずつ外す対照では、7つの条件で食い違いを検出した(`fixedAt` は型付けから従うので0件)。条件は、未解決の宣言を含む比較で古い宣言の `Ready` を公理として仮定したこと、400節を超える宣言は変えていないこと、127本中2本(構文解析器)は M1 が300秒で終わらず未完だったこと。M1 の使用量の判定は本番の100倍以上遅く、主因は適用ごとの文脈の再検査。「本番が受理すれば M1 も受理する」は、その後に閉じた環境について証明した(UK-H32) | [本番の検査器と M1 の比較](kernel/one-checker.md)、タグ `archive/UK-H26` |
| UK-H27 | 大域の宣言 Σ を1本の依存する列にし、帰納型の宣言と `c :^ρ A [:= t]` の2種類にすれば、隠した型(今は構成子0個の帰納型)、穴、定義、使用回数を数えない法則を、核の外の検査なしで区別できる。型付け、使用量、共有の判定は、宣言を中身で置き換える射で保たれる | 条件付き | 証明と実験。`yuta` の検査器を、この1本の列の検査器に置き換えた(2026-12-26 に main へ入れた)。穴の残る列も含めて、型と使用量の保存(`Yuta.Typing.multiType`、`multiUse`)、強正規化(`Built.strong`)、検査器の健全性と完全性(`push_iff`)、穴を埋めても受理が保たれること(`Linked.data`、`Linked.const`)を証明した。`sorry` なし、公理は標準の3つ。穴、定義、使用回数を数えない法則は、核の外の検査なしで区別できる。隠した型はまだ構築子のない族で表し、除去を核の外の `keepsHidden` で禁じているので、主張のこの部分は成り立っていない。その後 UK-H39 で `yuta` はこの列から1つの文脈へ移り、隠した型は変数になって `keepsHidden` はなくなった。反例探しは無作為な列160,000本で食い違い0件。前の main はタグ `archive/before-UK-H27`、実験は `archive/UK-H27` | [宣言 Σ を1本の列にする](kernel/declarations.md) |
| UK-H28 | `elim` の枝で、再帰した欄が何度でも使える型なら、欄そのものも元の使い方のまま、再帰の結果と一緒に使える(今は欄が `index` になる)。核の規則は `Binder.descend` の1か所だけが変わる | 成立 | 証明。登録は試作の後に行った。使用量と型の保存、UK4 の生成コードと `--run` の機械の一致、M1 の定理が、主張を変えずに `sorry` なしで通る。残せる使い方はこの規則が最大(`Tests.KeepSearch.most`)。先に再帰10万個で反例を探し、0件。わざと弱めた3つの規則では2万個のうち45〜98件見つかる。1回だけの部品を結果と一緒に使う項は拒否する(`Tests/one_limits.py`)。`Yuta/Surface/` は190行減り31行増え、作り直しの処理がなくなった。コード生成の証明の検査は34.8秒から12.6秒 | [再帰した部品を、結果と一緒に使う](kernel/kept-parts.md)、タグ `archive/UK-H28` |
| UK-H29 | `Yuta.Decision.Total` の使用量の判定は、型の推論と同じ1回の走査で計算でき、仕様(`Allow`、`RequestOK`、`GlobalOK`、`FamilyOK`、`Built`)を変えずに、`audit_iff`、`accepts_iff`、`checkBatch_iff` がそのまま成り立つ | 成立 | 証明と実験。`Yuta.Decision.Total.walk` が部分項を1度だけたどり、型と、`Allow` と同値な使用量の計算を返す。以前の `allowR` は消した。仕様と3つの同値の主張は変えていない。`sorry` なし。UK-H26 と同じ比較は128本すべてが終わり、元の宣言と要求9,917件、1か所変えた354,705件、名前の参照554,850件で食い違い0件。定義の合計時間は本番の1.9倍(以前は100倍以上)。未解決の宣言を含む比較で古い宣言の `Ready` を公理として仮定する点は UK-H26 と同じ | [本番の検査器と M1 の比較](kernel/one-checker.md)、タグ `archive/UK-H29` |
| UK-H30 | 弱化、代入、大域定義の展開、穴埋め、接続は、代入とシグネチャの射の1つの作用の例で、型、使用量、共有の印のそれぞれについて1回の帰納法から全部が従う | 成立 | 証明 `Yuta.Typing.actsOn`（任意環境では `Sends.links` と `Signature.tidy` を使う）、`Yuta.Metatheory.carry`、`Yuta.Metatheory.Evident.move`、`Evident.sub`。型の帰納法は3つから1つ、使用量の帰納法も3つから1つに減った。UK-H13 の主張は変わらず、その系になる。共有の印の重複した定義(M1 の `Permit`、`Core`、`Clean`)は `Share`、`Evident` に合わせて消した。登録は結果と同時に行った | [理論の地図](theory.md) |
| UK-H31 | 受理(`accepts`)は、全構文で、簡約と穴埋めの後も再検査なしで保たれる | 条件付き | 証明 `Yuta.Decision.Total.account_iff`、`readmission`、`RequestOK.fill`、`linkedBuilt`、`linkedRequest`。接続した環境は再監査なしで `Built` になる(使用回数を数えない法則を含まない場合)。簡約は無条件。穴埋めは、埋めた環境が `Built`、未知の型を elim しない、共有の印を保つ、予算を保つことが条件。先に反例を探し、除去の合計の規則が緩いこと(`paysLoose`)と、印の条件が要ること(`marksNeeded`)が見つかった。規則を `Yuta.Metatheory.Bill` に締めた。検査器の計算は変えていない | [M1-N7](kernel/m1-preservation.md) |
| UK-H32 | 本番の検査器が通した要求は、M1 の `accepts` も通す | 成立 | 証明 `Yuta.Decision.Total.production`、`auditBuilt`。環境の監査を含む。未解決の宣言(`.external`)は、閉じた監査の対象外なので含まない。逆は固定の上限では偽(`productionGap`) | [理論の地図](theory.md) |
| UK-H33 | 検査に通った閉じた項では、`yuta --run` の実行機械が必ず結果を返し、核の計算と一致する | 成立 | 証明 `Surface.Machine.runs`、`Surface.Kernel.runs`。UK-H39 で1つの文脈の形について証明し直し、場所は `Yuta/Kernel/Runs.lean` になった。接続した部品も同じ定理に含まれ、`runsLinked` は要らなくなった。`sorry` なし、公理は標準の3つ。先に反例を探し、以前の機械で5種類見つかった。1つは普通の `.yuta` で起きる(`ghost` の値を計算して `ghost` の引数に渡す)。機械の規則を、実行時に無い値は無いまま伝える形と、`elim` の枝を関数として欄を渡す形に直した。核は変えていない。条件は、上限が項ごとに十分大きいこと(固定の `2^40` で足りることは示していない)。yuta で書いたコード生成器と証明も同じ形に直した。登録は結果と同時に行った。後で UK-H35 が、法則の名前を展開せずに機械へ渡す実装の誤りを見つけ、直した | [評価の実装](kernel/evaluators.md)、`Tests/OneMachine.lean` |
| UK-H34 | 隠した型を場合分けしない利用側は、全部の操作が保つ関係で結ばれた実装を区別できない(パラメトリシティ) | 成立 | 証明 `Yuta.Metatheory.Many.abstraction`、`interchange`。`sorry` なし、公理は標準の3つ。核は変えていない。先に反例を探し、検査を通った乱数の利用側8,045個で食い違い0件、関係のない実装では924件。定義の案を3つ反例で直した。条件は、宣言の型も隠した型を elim しないこと、答えの型が公開の一階データであること、操作が関係を保つこと。`.yuta` からの変換は含まない。登録は結果と同時に行った | [隠した型](kernel/uk-hidden-types.md)、タグ `archive/before-proof-cleanup` の `research/UK3/Interchange.lean` と `Tests/HiddenExchange.lean`。今の核での証明は UK-H37 |
| UK-H35 | `.yuta` の構文に核の項を使わずに意味を与えられ、受理されたプログラムの核の計算はその意味と一致する | 条件付き | 定義 `Surface.Meaning`、変換の仕様 `Target.Faithful`(Σ の形によらない)。値が高々1つであることは証明 `Runs.unique`。一致は試験だけで、例の1,628件と無作為な4,000本の305,456件の呼び出しに違い0件。証明はしていない。反例探しで変換、照合、`--run` の誤りを5件見つけて直した。受理したプログラムが違う結果を返す例はなかった。照合が保証するのは「ソースに値があれば核と同じ」まで。登録は結果と同時に行った | [構文の意味](kernel/uk-source-meaning.md)、`Tests/SourceSearch.lean`、`Tests/SourceGaps.lean` |
| UK-H36 | 状態が何を表すかの関係を仕様の穴にすれば、状態の表現も証拠の欄も仕様に出さずに、作りの違う部品を差し替えられる | 条件付き | 2つの題材で確かめた。容量付きキュー(実装3つ)と貸し出し(実装2つ)が、同じ仕様と同じ利用側の証明で検査を通り、キューは乱数の操作列36回で列1本の模型と一致した。どの題材でもこの形で書けること、到達する状態に限った法則と同じ強さであることは、yuta では証明していない。Ring の `late_put` と `late_get` に当たる法則は、新しい仕様に容量を増やす操作がないので含まない。処理系は変えていない。登録は結果と同時に行った | [仕様に実装が入り込むか](surface/spec-leak.md)、`Tests/spec_parts.py` |
| UK-H37 | 隠した型を文脈の変数にすると、パラメトリシティの証明から、利用側と宣言が隠した型を `elim` しないという条件と、隠した型の2通りの解釈が消える。型引数のある `data` も対象に入る | 成立 | 証明 `Many.abstraction`、`interchange`、`modules`。`sorry` なし、公理は標準の3つ。先に反例を探し、受理された乱数の利用側8,251個で食い違い0件、関係のない実装では1,410件。残る条件は、操作が関係を保つことと、答えの型が一階のデータであること。`.yuta` からの変換の主張 `Right` も、穴と型引数を含む形に書き直した。以前の `Faithful`(UK-H35)を偽にするプログラムが2種類見つかり、仕様を直した。`Right` は未証明で、無作為な8,000本と例では違い0件。登録は結果と同時に行った | [隠した型](kernel/uk-hidden-types.md)、[構文の意味](kernel/uk-source-meaning.md)、`Tests/ContextHidden.lean`、`Tests/ContextExchange.lean` |
| UK-H39 | 大域の宣言と局所変数を1つの文脈 `Γ ::= · \| Γ, x :ᵐ A [:= t]` に置き、穴、法則、隠した型、定義を全部その変数にすれば、弱化、代入、穴埋めは1つの定理になり、受理された項は型、使用量、複製の証拠を保って必ず値まで計算できる。`yuta` は受理した項と同じ項を実行できる | 条件付き | 証明と実験。本人の決定(2026-12-26)で `yuta` の検査器、接続、`--run` をこの形に置き換えた。証明は `Admit.move`、`Built.safe`、`Built.fill`、`Built.consistent`、検査器の健全性と完全性(`push_iff`、`termR`、`dataR`)、接続(`linkAll`、`Linked.term`)、実行が必ず答えを返すこと(`Surface.Kernel.runs`)。`sorry` なし、公理は標準の3つ。反例探しは無作為な572,021項で違反0件。前の main との比較は、`yuta` の実行464回と書き換えた700個のソースで合否の違い0件。main に入れた後で、この比較が見逃した反例が見つかり、直した。`data D[T] { K(D[N]); M(T); }` のように、型引数を持つ `data` が自分自身を決まった型で使うと、検査が終わらず、隠した型も使うと余分に拒否した(健全性には関わらない。例は `Tests/one_limits.py`)。条件は、上限が項ごとに十分大きいこと(固定の `2^40` で足りることは示していない)と、`.yuta` から核の項への変換の正しさが未証明であること。Codegen の証明の検査は約21秒から約25秒に延び、Ring、Sort、Parser は短くなった。前の main はタグ `archive/before-UK-H39`、実験は `archive/UK-H39`。登録は結果と同時に行った | [1つの文脈](kernel/one-context.md) |
| UK-H38 | 照合に通ったプログラムでは、核が受理した項は、書いたソースの値を表す(`Surface.Translation.Right`) | 条件付き | 項目を足しても、前からある名前の項が同じ場所を指すことを証明した(`Kernel.entryExtend`)。照合が通れば、どの閉じた引数でも、核の項と、照合がソースから読んだ項が等しいことを証明した(`compared`)。読んだ項がソースの値を表すこと、呼び合う関数の全部で、ソースに値があれば核の項がその値を表すことも証明した(`speaks`、`Program.right`、前提付き)。`compared` の以前の条件は実質的に満たせず、直して証明し直した。`Program` の前提も、等式か型引数付きのデータを使うと成り立たなかったので、主張を広げて証明し直した。前提はプログラムごとに `certify` が判定し、例の19組のうち17組で成り立つ。残りは、前提がどのプログラムでも成り立つこと、本体に `fn(...)` がある関数(向き合う核の項を値にする案は反例で落ちた)、接続するときの対応、構造的な再帰に値があること | [構文の意味](kernel/uk-source-meaning.md)、`Tests/Certified.lean`、タグ `archive/UK-H38` |
| UK-H40 | 照合に通り、構造的な再帰だけを使うプログラムでは、関数は型に合う引数の全部で値を持つ | 条件付き | 証明 `Program.halts`、`Program.total`(`Tests/SourceProof/Halts.lean`)。`sorry` なし、公理は標準の3つ。核も `yuta` の受理も変えていない。先に反例を探し、受理される再帰の形に値のないものは見つからなかった。前提は `certify` の前提と、構文の判定 `structured`。`total?` がプログラムごとに判定し、`Examples` の17組で成り立ち、関数105個のうち103個が入る。引数も与えて前提を全部満たす例が `Tests/Certified.lean` にある。対象外は、引数で受け取った関数を呼ぶもの、パターンで取り出した値を組み立て直して渡す再帰、`fn(...)`、引数の一部だけを渡す呼び出し | [値があること](kernel/uk-source-meaning.md#値があること) |
| UK-H43 | 部品を接続しても、核が受理した項は、書いたソースの値を表す | 条件付き | 証明 `Ground.here`、`linkedEntry`、`Program.join`(`Yuta/Surface/Parts.lean`)。`sorry` なし、公理は標準の3つ。核も `yuta` の受理も変えていない。先に反例を探し、例と、穴を含む無作為な4,000本で値の違いは0件。部品は穴を知らないまま1回だけ調べ、接続では埋める項の型と名前の対応だけを調べる。前提は `certify` がプログラムごとに判定する。`Examples` の17組(うち3組が複数の部品)と、型引数の型が Library の型と互いに参照する例(`fits` が偽)で成り立つ。無作為な100本では、`fn(...)` を含まない59本の全部で成り立つ。対象外は `fn(...)` を含む本体。互いに参照する例は、UK-H44 で `yuta` も受理するようになった。タグ `archive/UK-H43`、[構文の意味](kernel/uk-source-meaning.md#部品を接続するとき) |
| UK-H44 | 照合を部品ごとに行っても、接続した全体の照合が見つける誤りを見逃さない | 条件付き | 部品の照合だけでは反証。同じ型の関数を取り違えて穴に入れる誤りを見逃す。接続の対応を見る `joined` を足すと、例6組と無作為な40本を1か所ずつ変えた試験で、全体の照合だけが見つける変更は0件。受理した変更の後の呼び出し約74万回で、値の違いは0件。無作為な4,000本は、以前と今の照合の両方が全部受理する。型引数の型が Library の型と互いに参照する例を新しく受理するので、書けるプログラムは増える(sanami さんが了承)。試験の結果で、証明ではない。`yuta` の照合から `Program.join` の前提が出ることも示していない。Codegen の照合は約1.4秒から約1.9秒に延びた | タグ `archive/UK-H44`、[照合も部品ごとに行う](kernel/uk-source-meaning.md#照合も部品ごとに行う)、`Tests/PartReading.lean` |
| UK-H41 | 道具を1歩の関数、外の世界を「選択を受け取る全域関数」として書けば、核、構文、実行機械を変えずに、本物のファイルを扱い、どんな応答の列でも成り立つ性質を証明できる | 条件付き | 証明は `.yuta` の `Promises.always` と `Safe`。先に選択の列を総当たりし、変えた道具6個の全部に反例、書いた道具には反例なし。本物のファイルで故障を入れた125回が模型と一致。条件は、本物の振る舞いが模型の選択のどれかに当たること、外側のループを信じること。登録は結果と同時に行った。タグ `archive/UK-H41`。2026-12-27 に約束 `Careful` を直した。前の4つの法則は、失敗がなくても成功しない道具にも示せた(Codex の反例8個)。今は、外の世界だけが書く具合の記録で番号の意味を言い、`Promises.finishes`(何も失敗しなければ、全部を置いて止まる)を1度だけ証明した。`Copy`、wc、grep がこの約束を満たす | [外の世界とつなぐ](surface/outside.md)、`Tests/outside.py`、[Careful の証明と反例](../research/Record/RESULT.md) |
| UK-H42 | 機械の数とバイト列を速く扱うのに、言語と核への追加は要らない | 条件付き | 遅さの9割以上は、1歩ごとに文字へ直して検査し直す部分だった(ビット8個で持つためという見立ては反証)。値のまま渡すループは証明 `Fed.apply`、`Fed.shows`(`Yuta/Surface/Feed.lean`)、20,000バイトで 1,933 ms から 7 ms。バイトを1語で持つ機械は証明 `packed`、`packedLoadOK`(`Yuta/Surface/Packed.lean`。main に入れず、タグ `archive/UK-H42` に残した)、速い実装は65,536通りの照合に通ったものだけを使い、5〜20倍。`sorry` なし、公理は標準の3つ。桁あふれの反例3つは仕様の側の誤り(`Limits.yuta`)。64ビットの数、続いた領域の配列、`yuta --run` への接続は未着手。核に数を足す案は試作していない。[bytes.md](surface/bytes.md) |
| UK-H45 | 構成子を関数として渡すのに、核、意味の定義、証明の変更は要らない。型から決まる短い書き方を、完全な形に書き下せば足りる | 成立 | `map(S, l)`、`Cons(3)`、資源を取る構成子、後の欄の型が前の欄を参照する構成子が通る。違う型、欄の数の違い、資源の2回使用は断る。型の引数を黙って無視する不具合も直した。渡した関数は `Program.right` の対象外(`fn(...)` と同じ) | [決まりと反例](surface/short-forms.md)、`Tests/one_limits.py`、`Tests/ShortForms.lean` |
| UK-H46 | 数の書き方は、UK-H45 と同じ仕組みと、構成子の名前だけで決まる決まりで足りる | 成立 | `250 : Byte`、パターンの `250`、`3 : N` が通り、`256 : Byte` は検査の時点で断る。並び順を数とみなす案は `3 : Day` を受理するので採らない。数の記録は信じず、宣言から数え直す。`Program.right` は数を使うプログラムでも使える。`U64` を `Byte` 8個で書く形は未対応 | [決まりと反例](surface/short-forms.md)、`Tests/one_limits.py`、`Tests/ShortForms.lean` |
| UK-H47 | 数の3つの決まりは、構成子に始まりの数を書けば1つの式にまとまり、`U64` のように桁の型自身が数である型も同じ式で書ける | 成立 | `U64`、大きさの違う桁、終わりのない2進数、`N`、`Bit` が同じ式で通る。形だけで決める案は `Pair(Byte, Byte)` を数にし、並び順で決める案は `More(0, 1)` を黙って違う値にするので採らない。構文 `= 1` が増え、UK-H46 で通っていた `B(Bit, ...)` と `S(N)` には始まりの数を書く必要がある。一緒に、入れ子のパターンの後ろで `_` を使う正しいプログラムを断る不具合を直した。照合が追う場合分けの深さを 64 から 256 にした | [決まりと反例](surface/short-forms.md#数の決まり)、`Tests/one_limits.py`、`Tests/ShortForms.lean` |
| UK-H48 | 1語の数、配列、外の世界、普通の順番の書き方は、型の表現 `intro`、`out` についての1つの条件(`out` が `intro` を元に戻す)で扱え、核にも構文にも足さなくてよい | 途中 | 試作が動き、`.yuta` で書いた `wc` と `grep -F` が本物の道具と一致。100万バイトを約1秒(以前の機械の40倍以上)。機械から数と配列の場合分けは消えたが、速い関数の見つけ方は3つの形のまま。正しさの証明はない。[machine.md](surface/machine.md) |
| UK-H49 | 誤りも書きかけの穴と同じ `Γ ⊢ ?m : A` で表せ、判定と受理の時間を変えずに、1回の検査で複数の誤りとその場所を示せる | 成立 | 測定による。証明はない。例と、例を1か所変えたプログラムで、受理と拒否が以前と一致する。拒否の時間は延びる。最後まで読むので、上限は受理の時間に、場所と反例を探す時間を足したもの(コード生成の証明で 10.0 → 12.7 秒)。誤りは、見つけた宣言を読み終えた時点で示す(始めの方に誤りがあると、最初の誤りは 0.5 秒で出て、読み終わりは約16秒。以前は 0.4 秒で止まった)。構文、宣言の型、部品の接続、照合の誤りは、最初の1つで止まる | [診断](surface/diagnostics.md)、`Tests/diagnostics.py` |
| UK-H50 | 引数を順に `match` する辞書式の再帰は、核を変えずに、既存の再帰の入れ子として作れ、ソースの停止性の定理も保てる | 条件付き | `ack` と `merge` をそのまま受け付ける。`Program.halts` と `Program.total` の主張と前提は同じ。計画が比べるのは連続する2つの引数で、構成子で組み直した引数(`S(j)`)の大きさは追わない。呼び出しごとに小さくなる引数を選んでよい案は、止まらない関数を通すので採らない。前の版との合否の比較で、新しく断るものは0 | [決まりと反例](surface/lex-recursion.md)、`Tests/one_limits.py`、`Tests/lex_search.py` |
| UK-H51 | 複製できる型の判断 `Copyable` から「正規形である」という条件を外しても、受理されるものは変わらない | 成立 | `copies` が簡約で保たれるので、正規形は判定の手続きだけに要る。前の規則との同値を、表、モジュール、項、使用量について証明した(`program_iff`)。強正規化する型に限らなければ2つの判断は違う(`differ`) | [前の規則との比較](../research/Copyable/Acceptance.lean)、`Tests/OneContext/Copies.lean` |
| UK-H52 | 何を受理するかの規則は、検査器にも計算の実装にも触れずに書ける | 成立 | `TermOK`、`ItemOK`、`Built`、`Copyable`、`DataOK` と、それらが使う定義を `Yuta/Kernel/Terms.lean` と `DataRules.lean` からたどれるようにした。import するのは項の構文と使用量の代数だけで、`Tests/SpecBoundary.lean` がビルドのたびに確かめる。定義の中身は前と同じで、合否は変わらない | [核の案内](../Yuta/Kernel/README.md)、`Tests/SpecBoundary.lean` |
| UK-H53 | 仕様の矛盾は、穴 `Γ ⊢ ?no : Never` を埋める探索として、核も受理の検査も変えずに示せる | 条件付き | 見つけた矛盾は `Never` の証明として出し、普通の証明と同じ検査を通ったものだけを示す。矛盾を示した部品は、どの実装と接続しても、宣言が全部埋まった形にはならない(`Contradiction.noCompletion`、証明済み)。残る条件は、元の仕様を満たす任意の実装から、表示した部品への接続が作れること。2つの値についての帰納法が要る矛盾と、大きさが減り続けることによる矛盾は見つからない。何も出ないことは、矛盾がないことを示さない。`yuta Spec.yuta` では警告だけで、合否は変わらない | [仕様の矛盾](one-search.md#仕様の矛盾)、`Tests/conflict.py`、`Tests/search.py`、[結果](../research/HoleConflict/RESULT3.md) |
| UK-H55 | 名前が何を指すかは、今いる所が型か値かと、型引数が付くかだけで決まり、変換、照合、評価が同じ1つの決まりを使える | 条件付き | `Syn.free` と `local_` に置いた。組の値のラベルと同じ名前の関数、変数がある所での `f[A](…)` の再帰、組の型の型引数 `L[(n: N, N)]` が、断られずに通る。以前は、ラベルが再帰の呼び出しを隠して、原文では止まらない関数が受理される例もあった。`refs` に出ない変数の値を変えても評価の結果が変わらないことは、2段までの式で確かめただけで、証明はない。型の側は個別の例だけ。型引数は大文字、変数は小文字で始めることにした(型引数が小文字だとスタックがあふれて落ちることがあり、変数が `Z` だと数 `0` がその変数を指した)。`_` は宣言の名前にも式にも使えない(その名前の法則は、止まらない再帰を隠した)。再帰の先頭の `match x as e` は断る。`--compare` は、表示の文字列でなく宣言そのものを比べる(構成子の数だけが違う仕様を同じと答えていた) | [文法](language.md)、`Tests/SurfaceNames.lean`、`Tests/one.py` |
| UK-H56 | 隠した型の中身は、仕様の操作だけから作る少数の候補で足り、法則が決めていない答えは、答えを1つ足した仕様どうしの比較として見つけられる | 条件付き | 候補は観測の組、項の模型、1点の3つ。`Examples` では `Policy`、`Ring`、`Lending` が埋まらずに残る(`Bounded` と `Loans` は UK-H58 で埋まる)。どれも埋まらないことは、仕様が満たせないことを示さない。候補も答えも普通の検査を通ったものだけを使い、核と受理の規則は変えていない。決まっているかどうかは、関数ごとに小さい閉じた入力4個までについてだけ言う | [隠した型の中身](one-search.md#隠した型の中身)、[足りない約束](one-search.md#足りない約束)、`Tests/search.py` |
| UK-H57 | 書かれた名前は、ほかの処理が読む前に1か所で、局所の番号、宣言、構成子のどれかに変えられる。`Talk.next` のようにモジュールを指定する書き方も、比較と交換も、その値だけで済む | 条件付き | 名前のない引数には名前がない(`data B { B; C; }` の `fn f(B): B { B }` はいつも構成子 `B` を返す)。以前は型の名前を引数の名前と読む場所があり、`--compare` と `--exchange` が答えの違う2つの版を同じと答えた(直した。タグ `archive/before-parameter-names` に残る)。直した後、`--compare` は答えを別に計算した300組のうち296組で正しく、4組は時間内に終わらなかった。 `resolve` と `write`(`Yuta/Surface/Resolve.lean`)。`--compare` と `--exchange` は、引数の名前だけが違う宣言を同じとみなす。変換、照合、意味の定義は、まだ書き戻した名前を読む。3つの主張(`resolve` と `write` が逆、変数と宣言が重ならない、書き戻しても評価の結果が変わらない)は、作ったプログラム4,000個で反例がないだけで、証明はない | [名前の前にモジュールを書く](surface/surface-names.md#名前の前にモジュールを書く)、`Tests/Qualified.lean`、`Tests/one_limits.py` |
| UK-H58 | 状態を別の型の中に返す操作の定義も、観測を述べる法則から読める。観測がすべて決まれば状態は1つに決まるので、法則はその操作の1つの場合になる | 条件付き | `Examples` の `Bounded`(約6秒)と `Loans`(約15秒)が、仕様だけから `--fill` で埋まる。観測されない `State` は、見える値と結ぶ関係の残りの場所を中身にする。変えたのは候補と探索だけで、答えは普通の検査を通ったものだけを使い、受理の規則は変えていない。UK-H57 の `--compare` の300組は、時間内に終わらなかった4組も含めて全部正しく答える。法則から1つに決まらない `Policy`、強い補題が要る `Lending` と `Ring` は埋まらない | [隠した型の中身](one-search.md#隠した型の中身)、`Yuta/Surface/Guess.lean`、`Tests/search.py` |
| UK-H59 | 普通の検査で受理されたプログラムでは、閉じた呼び出しごとに、原文の値、核の計算、機械の結果が一致する | 条件付き | 閉じた呼び出しごとの一致は、原文の値と核の項の対応と同値(`boundary`)で、検査器 `check` が成功すればその呼び出しについて成り立つ。「受理したプログラムの全関数に、証明用に書き換えた原文で値がある」と「どの引数でも値がある」は反例で棄却。続編では、受理された世界を1回だけ照合して、その全部の入口で「原文の値があれば核と一致する」を示す検査器 `cover?`(例17組で成功)と、値があることも示す `all?`(17組のうち14組)を作った。未完成の Spec を含む場合と、型は合うが値を返さない引数を許す場合は、反例で棄却。受理だけから全部の正しい呼び出しで意味が保たれることは未証明 | [C3](../research/notes/c3.md)、続編の[初回](../research/C3/acceptance.md)と[続報](../research/C3/progress.md)、`research/C3.lean`、`research/tests/C3.lean` |
| UK-H60 | 証拠の添字の等式は、1段の判定(代入、欄への分解、矛盾、保留)だけで解け、入れ子のパターンと起こらない場合をその1つの形で扱える | 条件付き | 解くのは1段ずつで、循環する等式と、関数を逆に解く等式は保留にして断る。証明したのは1段の判定(`indexStep_bind`、`indexStep_clash`、`indexStep_fields`)で、変換全体ではない。生成した項は毎回、核が検査する。核の規則と原文の意味は変えていない | [証拠の添字と入れ子のパターン](nested-patterns.md)、`Yuta/Surface/Indices.lean`、`Tests/one_limits.py` |
| UK-H61 | 2つの項は、止まっている名前が同じときだけ部分を比べ、だめなら名前によらず部分を比べる順にすると、`mul(x, x)` のような短いプログラムの検査が終わり、前に通ったものも通る | 条件付き | 「等しい」と答えたら等しいことは証明済み(`similarTells`)。前の版で通ったものが通ることは探索で反例がないだけで、証明はない。検査時間とメモリの上限も示していない | [結果](../research/Similar/RESULT.md)、`Yuta/Kernel/Similar.lean`、`Tests/Similar.lean` |
| UK-H62 | 1つの Spec を1つのプログラムで何回でも埋めることは、`use` ごとに射 σ を選ぶことにすぎず、核の規則を足さずに `linkAll` を射ごとに使えば足りる | 条件付き | 設計だけで、`yuta` には入っていない。5つの文のうち `whole`、`keeps`、`apart` は原文どおり証明した。`coherent`(値は埋め方だけで決まる)と `client`(利用者を検査し直さない)には反例があり、条件を足して証明した。`coherent` は穴に入れる番号がつなぐ前の出力の範囲内にあること、`client` は出力の全項目が使用回数0を許すこと。名前の表と実際のつなぎ先が食い違うと別の実体を指す例があるので、表層での安全性は未確定。同じ Spec の実体の間の循環を断ることも、実装がなく未検証 | [設計](../research/Instances/README.md)、[結果](../research/Instances/RESULT.md)、`research/Instances/Claims.lean` |
| UK-H64 | 文脈・判断・置換・簡約から利用、合成、交換、観測と運用を導出できるか | 条件付き | 型付き置換の合成、依存する穴の分解、交換と全結果要求の一致を証明。実リンクで元の使用量を移す必要十分条件は対応元のない各位置でゼロ回を許すこと。核が同じでも公開名を交換すると実行結果が変わり、要求だけでは解や運用方針が一意に決まらない。本体は未変更。 | [結果](../research/Four/README.md)、`research/Four/Tests.lean` |
| UK-H65 | 文脈・判断・置換・簡約はどこまで相互に復元できるか | 条件付き | 変数判断とモード観測から正規代表が一意に定まり、束縛下の弱化と構造保存から置換作用が一意に定まる。型判断と型付き置換は相互復元可能。変換可能性は変数判断で特徴付く。到達・正規形・強正規化まで一致しても一段簡約は異なりうる。 | [結果](../research/Primitive/README.md)、`research/Primitive/Tests.lean` |
| UK-H66 | 循環なく導出するとき保存すべき最小の情報と規則は何か | 条件付き | 構文から19位置を生成し、根の三規則を閉じて一段簡約を再構成。型・資源の規則から TermOK と Built を復元。六モードは固定4問、適応的3問が最小。観測と全後続を保存する最小の商を証明し、リンク・追記・穴・運用に適用した。任意の符号化を許すと原始概念の個数は不変でない。 | [結果](../research/mathematical-foundations.md)、`research/FoundationTests.lean` |
| UK-H67 | 型・資源・計算を一つの原理で循環なく導出できるか | 条件付き | 全10関係を局所規則の最小閉包として復元し、有限導出との同値を証明。最大固定点では U₀ : U₀ が通る。三つの根の計算は一つの同時置換で実行できる。型変換は一段の移送から、引数への課金は線形性と境界条件から導ける。配線順とモード選択には反例あり。 | [結果](../research/Closure/README.md)、`research/Closure/Tests.lean` |
| UK-H68 | Same の有限判定と公開 Spec の compare・exchange は一致するか | 条件付き | 全リンクに対する十分条件と有限公開機械の完全判定を証明。法則の一致だけでは足りない。移行の存在には開始対の一致と全旧状態の挙動の包含が必要十分。4,356組中160組は開始から一致しても移行できない。 | [結果](../research/PublicSame/README.md)、`research/PublicSame/Public.lean`、`Kernel.lean` |
| UK-H69 | 一般の Spec の交換・再利用を観測商の包含から導けるか | 条件付き | 個別の商では反例。有限引数の模型で局所規則の最小閉包と全クライアントの観測一致を同定。親射影と需要を保存する文脈ごとの応答像の包含から一様な移行を復元。二引数で最大関係が消失。現行核の once の識別と肯定的判断の再利用条件も証明。 | [結果](../research/ContextExchange/README.md)、`research/ContextExchange/Tests.lean` |
| UK-H70 | 資源を文脈・置換・観測・局所規則から導出できるか | 条件付き | 経路の合流と置換から許可を保存する最小の五類を導出。再帰枝を含む使用判断を再構成し TermOK の存在と Built の同値を証明。残る経路が一本かも問えば六類。破棄、複製、コピー印は置換だけでは決まらない。 | [結果](../research/ResourceOrigin/README.md)、`research/ResourceOrigin/Tests.lean` |
| UK-H71 | 複製・破棄・消去・コピー可能性を文脈と置換から導出できるか | 条件付き | 一種類の位置で置換に閉じる回数許可を完全分類。加算に安定な観測では周期まで絞れ、複数経路の一本を隠せることが once/reuse の二択と同値。供給と型の依存位置を与えれば五つの経路許可、Copyable、項と宣言列の受理を復元。 | [結果](../research/StructuralOrigin/README.md)、`research/StructuralOrigin/Tests.lean` |
| UK-H72 | `yuta exchange` の法則を「関係する引数には関係する結果」の1つの規則から作れるか | 条件付き | 型の形ごとの規則1つで、隠した型、型引数、関数、添字、増えた構成子を扱う。何回移しても答えが変わらないこと（`grown`）と、任意の関係を2つの射で書けること（`span`）を模型で証明。条件は、残りの仕事が移行先ごとに書けること。条件なしの `grown` には反例。`yuta` の生成器と模型の対応は試験の範囲。 | [結果](../research/OneRule/RESULT3.md)、`Tests/search.py` |

### UKU　受理の統一

[uk-unification.md](history/uk-unification.md)

| 番号 | 主張 | 結果 | 根拠 | 後の更新 |
|---|---|---|---|---|
| UKU-1 | 型検査・証明・生成などの最終結果を、同じ要求と解の形式で受け渡せる | 成立 | 証明 `acceptance`、`sound`。燃料付き検査器についての結果 | 第6節で製品の法則検査に接続 |
| UKU-2 | 個別に受理された解を集めれば、合成も受理される | 反証 | 実験。同じ線形変数を使う二つの項。逆に、個別に失敗し同時なら成功する例もある | |
| UKU-3 | 二つの実装が全操作列で同じ出力を返す十分条件を与えられる | 条件付き | 証明 `exchange`。決定的な仕様、初期対応、不変条件、操作の網羅が必要 | |
| UKU-4 | 提供者は、公開法則が参照する関数の意味を変えられない | 成立 | 修正前は CLI の反例あり(第7.4節)。名前解決の順序を変えて拒否 | 第8.3節で修正済み |
| UKU-5 | 型と使用量だけから Impl と Proof の役割を決められる | 反証 | 証明 `noLocalRole`、`noExclusiveRoles` | 役割は要求の記述から読む |

### Yuta.Term.G1、Yuta.Term.5、Yuta.Metatheory.G　試作核の規則と保存則

[uk2g1.md](history/uk2g1.md)・[uk25.md](history/uk25.md)・[uk3g1-9.md](kernel/uk3g1-9.md)

| 番号 | 主張 | 結果 | 根拠 | 後の更新 |
|---|---|---|---|---|
| Yuta.Term.G1 | 関数・対・帰納型の欄・帰納仮説で、型と使用条件の組を共有できる | 成立 | 証明 `descentDemand`、`linearDescent`。5モード×3経路の試験。再帰回数を一律に数える方式は反例あり | 共有の範囲は [Yuta.Term.G3](history/uk2g2-8.md) で拡張 |
| Yuta.Term.5a | 型付き置換で受理と使用量を同時に移せる | 条件付き | 証明 `typedFlow`。既存核の範囲 | [UK3 の置換](kernel/uk3-substitution.md) で全構文へ拡張 |
| Yuta.Term.5b | 計算後も使用条件が保たれる | 条件付き | 証明 `fixedSlot`。再検査を通った簡約に限る | [UK3 の簡約](kernel/uk3-reduction.md) で検査成功から導出 |
| Yuta.Term.5c | 消去しても観測が一致する | 条件付き | 証明 `silentSlot`、`erasedFields`。同一配置の列まで | [UK3 の実行](kernel/uk3-execution.md) |
| Yuta.Term.5d | 計算後も再利用可能な捕捉条件が保たれる | 条件付き | 証明 `capture`。安全な置換に限る | |
| Yuta.Term.5e | 等式による輸送で観測が保たれる | 条件付き | 証明 `moveView`。一様な観測に限る | |
| Yuta.Term.5f | 予算・合成・不使用・捕捉を一つの関係で扱える | 条件付き | 証明。各構文が条件を満たすことは別に示す | |
| Yuta.Term.5g | 複数の要求をまとめて検査できる | 成立 | 証明 `exclusive`、`checkBatch` の試験 | |
| Yuta.Term.5h | 台帳で所有者の一意性と譲渡後の失効を保証できる | 条件付き | 証明。台帳を分岐させると二重譲渡できる反例 `fork` | |
| Yuta.Metatheory.G1 | 計算結果は、元の入力の計算から得たものに限られる | 成立 | 旧実装に反例。修正後の証明 `Result.unique`、`noSwap` | |
| Yuta.Metatheory.G2 | 結果の型は元の要求と一致する | 成立 | 旧実装に反例。修正後の証明 `canonicalOrigin`、`canonicalTarget` | |
| Yuta.Metatheory.G3 | 検査の成功から型付けの導出を得られる | 成立 | 証明 `checkedType`。全12構文 | |
| Yuta.Metatheory.G4 | 引数の個数や依存先が違っても同じ置換規則で扱える | 成立 | 証明 `arguments`、`instAppend` | |
| Yuta.Metatheory.G5 | 帰納型の計算に必要な構造条件を検査成功から得られる | 成立 | 証明 `declaredBranch` | |
| Yuta.Metatheory.G6 | 再帰時の捕捉の計算は過大である | 反証 | 証明 `leastCharge`。現行の制約での最小解 | 既存の計算を維持 |
| Yuta.Metatheory.G7 | 自己参照する木も共有可能と判定できる | 成立 | 証明 `reusableStorage` | |
| Yuta.Metatheory.G8 | 部品ごとに調べ、使用量の合計に一度だけ予算を適用できる | 成立 | 証明 `batchSound` | |
| Yuta.Metatheory.G9 | 予算不足と型の誤りを区別できる | 成立 | 実験。深さ260の代入が上限512で保留、1100で受理 | |

### Yuta.Metatheory.5 と UK4　共通の項から再生と実行へ

[uk35.md](kernel/uk35.md)・[uk35-integration.md](kernel/uk35-integration.md)・[uk4.md](kernel/uk4.md)

| 番号 | 主張 | 結果 | 根拠 | 後の更新 |
|---|---|---|---|---|
| Yuta.Metatheory.5a | 型付き宣言環境と検査済み項だけで、結合や実行の結果まで決まる | 反証 | 証明 `externalAllocationMatters`。配布先の資源の割当で結合の可否が変わる | |
| Yuta.Metatheory.5b | 共通の判断から各処理を始められる | 条件付き | 証明 `Checked.sound`、`Segment.exactCheck`。境界ごとに追加の関係が要る | |
| Yuta.Metatheory.5c〜j | 法則の再生と実行を同じ項から行える | 条件付き | 証明 `Report.correct`。実験は2実装×104遷移。すべて入力ごとの特殊化で実行 | UK4 で動的に実行し、`yuta verify` を切り替えた |
| UK4a〜c | 帰納族を、入力を受け取る前に生成した一つのコードで実行できる | 成立 | 証明 `compileSound`。実験は2実装×104遷移、代替実行0件 | |
| UK4d | 実行結果は核の計算と一致する | 条件付き | 証明 `Evidence.agreement`。入力ごとに照合する方式。任意の入力での一般定理は未証明 | [UK-H4](#uk-h部分解の交換と引き継ぎ) で証明 |
| BL1〜4 | 変更のない部分の検査結果を再利用できる | 条件付き | 証明 `Q.same`、`Q.historyEq`。存在しない宣言の問い合わせも依存に含める必要がある | 検査器の全構文は未対応 |
| BL5 | 状態を渡す操作の列を、既存の依存関数と予算で扱える | 条件付き | 証明 `sequenceBudget`。効果の集合だけの要約は `handlerOrder` で反証 | |
| BL6 | 有限の証明書から全到達状態の安全性を導ける | 条件付き | 証明 `Certificate.lean` の `soundBy`。操作の網羅が必要 | |
| BL7 | 精緻化型を依存対と等式で表せる | 条件付き | 実験。証明欄のモードで扱いが変わる | |
| BL8 | 再利用したコードの実行は全再生成と一致する | 条件付き | 証明 `incrementalVM`、`cachedRun`。正当な生成証拠が前提 | |

### P0 と P1　部品交換と FIFO

p0.md(`docs/p0.md`)・p1.md(`docs/p1.md`)・[uk-model.md](history/uk-model.md)

| 番号 | 主張 | 結果 | 根拠 | 後の更新 |
|---|---|---|---|---|
| P0-1 | 提供者名が同じなら実行対象を識別できる | 反証 | 実験。同名で内部の異なる二実装 | |
| P0-2 | 候補の検査結果に実行プログラムの型を依存させれば、旧コードの混入を防げる | 成立 | 証明 `Replacement.origin`、`Replacement.success`。通常の交換経路 | |
| P0-3 | 以前と同じ証拠は常に拒否すべき | 反証 | 実験。両実装で有効な証拠がある | |
| P0-4 | 候補が自分の仕様に合格すれば旧保証も保たれる | 反証 | 実験。16入力中15入力で失う | |
| P0-5 | 入口が同じなら依存先の変更は無害 | 反証 | 実験。16入力中14入力で失う | |
| P1-1 | 操作列の帰納法には、一操作の保存を示せば足りる | 成立 | yuta の証明を UK2 で再検査。公開法則5件、補助補題11件 | 専用の生成経路は廃止 |
| P1-2 | 循環バッファを二つの区間の連結として読む関係は、操作で保たれる | 成立 | 同上 `pushOK`、`popOK` | |
| P1-3 | 応答の意味を提供者の読み方だけに任せてよい | 反証 | 判断。履歴の解釈まで変わり得るため、公開側の欄から直接読む | |
| P1-4 | 投入数と返却数の収支を操作列全体で示せる | 成立 | 同上 `balance`。順序は別の法則で保証 | |

### GP　一般原理

GeneralPrinciple(タグ `archive/before-release` の `research/GeneralPrinciple/README.md`)

| 番号 | 主張 | 結果 | 根拠 |
|---|---|---|---|
| GP-1 | 問題と解は別々のデータとして持つ必要がある | 条件付き | 証明 `recover`。候補と受理関係から外延は復元できる。名前や証拠は復元できない `namesLost` |
| GP-2 | 解の有無だけで要求を区別できる | 反証 | 証明 `existenceLost`。追加の述語をすべて許せば復元できる `allTests` |
| GP-3 | 観測を追加の要求として表せる | 条件付き | 証明 `graph`。決定的な値の場合 |
| GP-4 | 合成は候補・観測・単位から自動的に決まる | 反証 | 証明 `missingJoin` |
| GP-5 | 部分解の要約が十分である条件を特徴付けられる | 成立 | 証明 `minimal`、`stable`。十分でも更新できない例 `safeButUnstable` |
| GP-6 | 後ろの文脈だけで比較すれば、任意の位置で部品を交換できる | 反証 | 証明 `notLeft`。前後の両文脈で比べれば成立 `congr` |

## KB 系　Kernel と Verifier の境界

計画(`docs/kb-boundaries.md`)・KB1〜KB19(`docs/kb-results.md`)・KB20〜KB26(`docs/kb20-26.md`)

| 番号 | 主張 | 結果 | 根拠 |
|---|---|---|---|
| KB1 | 検査の結果から、対応する数学的判断を取り出せる | 条件付き | 実験。全4配線で確認。全 API の統合は未実施 |
| KB2 | 仕様充足を依存対と環境条件で表せる | 条件付き | 証明 `pack`。抽象模型 |
| KB3 | 法則が一件欠けた候補を拒否できる | 成立 | 証明 `covered`。24件の削除をすべて拒否。仕様の固定が前提 |
| KB4 | 途中の要求を共通の開いた項で表せる | 条件付き | 実験。穴の型と文脈は取得できる。共通表現への変換は未完 |
| KB5 | 推論・配分・生成で共通の制約表現を使える | 条件付き | 実験4件。探索の完全性は不明 |
| KB6 | 部分解を合成しても要求と資源条件を満たす | 条件付き | 証明。供給と安全性を満たす部品が前提 |
| KB7 | Solver を交換しても判定は変わらない | 条件付き | 実験16件一致。独立した Solver の比較ではない |
| KB8 | 検証結果の形式を共有し、証明範囲を追跡できる | 条件付き | 実験。局所法則は FIFO 全体の保証にならない |
| KB9 | 増分検証と完全検証の判定が一致する | 条件付き | 実験。入力を一つでも無視すると誤判定が出る |
| KB10 | 構築・探索・再検査の費用を別々に比較できる | 条件付き | 計測。CLI 往復の基準値のみ |
| KB11 | 状態の二重実行を含む展開の誤りを検出できる | 条件付き | 証明 `fresh`。展開器全体は未証明 |
| KB12 | 検証の判断を型付きの証拠に移せる | 条件付き | 証明 `covered`、`stale`、`reuse`、`pack` |
| KB13 | 仕様を一つの要求文脈だけで表せる | 反証 | 証明 `noSinglePresentation` |
| KB14 | 消去される証拠も型の対応を検査する必要がある | 成立 | 実験4組中2組だけ受理、証明 `both` |
| KB15 | 二段の補完は、合成した一段の補完と同じ受理条件になる | 成立 | 証明 `stages` |
| KB16 | 閉じたテストだけで、開いた部品の保証が決まる | 反証 | 証明 `closedNotEnough`。すべての追加補完を対象にすれば移せる `keep` |
| KB17 | 残った項だけから、外部入力か未解決の義務かを分類できる | 反証 | 証明 `sameTerm` |
| KB18 | 情報を忘れても判定できる条件を特徴付けられる | 成立 | 証明 `forget`。判定手続きの存在は含まない |
| KB19 | 置換の合成で毎段の再検査を省くと速くなる | 成立 | 計測。128段で約29.8倍 |
| KB20 | 任意の要求を依存型で表せる | 条件付き | 実験。提供元の指定や外部観測は示していない |
| KB21 | 文脈だけから、外部に残してよい入力を判断できる | 反証 | 証明 `distinguish` |
| KB22 | 提供表を部品として検査し、置換で結合できる | 条件付き | 実験。既存の結合と一致。途中状態の自動変換は未実装 |
| KB23 | 途中結果を保存しても結果は変わらず、読み出しが速くなる | 成立 | 証明 `tabulate_eq`、`save_eq`。計測は幅16・64段で約12.6倍 |
| KB24 | 完全に一致する成功結果だけを再利用すれば、元の検査と一致する | 成立 | 証明 `run_eq`、`necessary`。同一プロセス内 |
| KB25 | Verifier を Solver から分離できる | 条件付き | 実験。16通りの選択で既存経路と一致。列挙は指数的 |
| KB26 | 分離しても費用は大きく増えない | 条件付き | 計測。空キャッシュ約1.7%増、準備済み約21.3%減。小さい例一つ |

KB20、KB25、KB26 には元の文書に主張の形の記述がないため、試験の内容から主張を書き起こした。

## B 系　yuta 本体

B6.2 後の検証(`docs/b62lib.md`)・B6.1b(`docs/b61b-review.md`)・B6.1d(`docs/b61d-evidence.md`)・A7.6〜A7.12(`docs/a76.md`)

| 番号 | 主張 | 結果 | 根拠 | 後の更新 |
|---|---|---|---|---|
| B62L-1 | 線形な状態の受け渡しをライブラリで書ける | 成立 | 実験。別モジュールで定義し二度適用 | |
| B62L-2 | 操作で状態の型が変わり、結果が値に依存してもよい | 条件付き | 一操作で確認 | |
| B62L-3 | 操作列の実行を操作の内容から独立に定義できる | 成立 | 関数表現で確認 | |
| B62L-4 | 応答を見てから線形資源を一方だけに渡せる | 成立 | 実験。二つの解釈を比較 | |
| B62L-5 | リングから専用の構文を取り除ける | 成立 | 実験。17,732件一致。型処理の拡張が必要 | |
| B62L-6 | 任意の応答戦略と帰納型を別モジュールから再利用できる | 未決着 | 未達。高階関数の入口と接続されていない | |
| B62L-7 | 専用経路をすぐ廃止できる | 未決着 | 見送り。互換性、深さ、費用に差がある | |
| B6.1b.1 | 本体の実行・再生・統合核で同じ項を使える | 条件付き | 実験。各関数に入力一つ。未対応の関数あり | UK4 |
| B6.1b.2 | 内部関数を共有し、結合後に公開範囲を絞れる | 成立 | 証明と実験 | |
| B6.1b.3 | 実装から得た項で公開法則を照合できる | 成立 | 実験。12法則一致、壊した実装は不一致 | |
| B6.1b.4 | 受理した項は使用量と消去の条件を満たす | 条件付き | 証明 `Uses.noLeak`。VM 全体は含まない | |
| B6.1d.1 | 完成した実装から束縛方法を復元できる | 成立 | 実験。全64組中、受理した9組を復元 | |
| B6.1d.2 | 束縛方法を省略しても受理集合は変わらない | 反証 | 実験。値の再生に限れば省略できる | |
| B6.1d.3 | 定義的等価性だけで通る証明がある | 条件付き | 実験。3実装の同じ法則 | |
| B6.1d.4 | 実装を交換しても証明を再構築できる | 条件付き | 実験。公開法則と検査対象を固定する場合 | |
| B6.1d.5 | 公開観測だけで必要な要求をすべて表せる | 反証 | 必要十分条件の証明と、資源の同一性と費用の反例 | |
| B6.1d.6 | 未解決の要求を型付きで取り出せる | 条件付き | 実験。補題の取り込みと再開は未実装 | B6.1e(`docs/b61e.md`) |
| A7.6 | 検査済みの実装から仕様と証明を抽出できる | 条件付き | 実験。Store に限る | |
| A7.7 | 抽出と再生成を往復しても法則は変わらない | 成立 | 実験。全36通り | |
| A7.8 | 内部表現の違いを仕様から消せる | 条件付き | 実験。出力全体を残すか落とすかに限る | |
| A7.9 | 複数の実装に共通する仕様を残せる | 条件付き | 証明 `mem_common`、`greatest` と実験 | |
| A7.10 | 手書き版と生成版を交換できる | 成立 | 実験。別プロセスで状態も引き継いだ | |
| A7.11 | 固定する場合と探索する場合で機構を共有できる | 条件付き | 判断。観測の選び方は Store 専用 | |
| A7.12 | 自分の記述に合格すれば意図に合う | 反証 | 実験。全36件が合格し、意図に合うのは1件 | |

## K 系　論理核の実験

### K11-H　部品の構築と交換

[k11-h1-h7.md](design/k11-h1-h7.md)

| 番号 | 主張 | 結果 | 根拠 |
|---|---|---|---|
| K11-H1 | 構築を型付き置換で合成できる | 成立 | 証明 `Inst` の単位律と結合律。文脈と射の範囲 |
| K11-H2 | 実行環境を、状態と公開イベントを返す一歩で表せる | 成立 | 証明 `append`、`stop`。失敗時の部分書込みは対象外 |
| K11-H3 | 構築と振る舞いを分配法則で結べる | 条件付き | 証明 `dist`。両方の単位を保つ強い形は `notTwoMonads` で反証 |
| K11-H4 | 置換を合成しても線形性と消去後のコードが保たれる | 条件付き | 証明 `twoStage`。同じ消去計画が前提 |
| K11-H5 | 部品の対応を逐次・縦・並列に合成できる | 条件付き | 証明 `horizontal`、`vertical`、`spatial`。共有メモリは対象外 |
| K11-H6 | 利用側を固定したまま部品を交換できる | 条件付き | 証明 `contextual`。有限で決定的な利用側 |
| K11-H7 | 命令の変換と部品の交換を同じ関係で扱える | 成立 | 証明 `layers`、`distCompile`、`checkedLowering`。準備を公開する版は反証 |

### K9.3 と K9.5　部品の結合

[K9.3](../research/notes/k/k93-next.md)・[K9.5](../research/notes/k/k95.md)

| 番号 | 主張 | 結果 | 根拠 |
|---|---|---|---|
| K9.3a | 公開仕様だけから上位の証明を作れる | 条件付き | 例で成立 |
| K9.3b | 宣言環境を複製可能な定義に限定できる | 条件付き | 外部で割り当てる資源の衝突は判定できない |
| K9.3c | 世界の同一性を型の添字にできる | 条件付き | 照合は成立。名前の新規性は発行側の責務 |
| K9.3d | 仕様・実装・証明を依存対にできる | 条件付き | 例で成立。レコード全体の複製は拒否 |
| K9.3e | 部品の合成を型付き置換で表せる | 条件付き | 例で成立。一般の保存証明は残る |
| K9.3f | 交換後も上位の証明を再利用できる | 条件付き | 証明項は再利用できる。結合器は再検査する |
| K9.5a | 三つの結合方式は一致する | 条件付き | 純粋な例で一致。無条件の一致には反例 |
| K9.5b | 宣言と局所置換を同じ結合判断にまとめられる | 成立 | 構文上の合成を証明 |
| K9.5c | 分岐をまたぐ使用量の相関を判定できる | 条件付き | 相補的な分岐に限り証明 |
| K9.5d | 依存対と共有型を使い分けて表現を隠せる | 条件付き | 独立した二つの提供者で確認 |
| K9.5e | 操作を追加した部品へ状態を移せる | 条件付き | 有限の履歴で検証 |
| K9.5f | 配布した実行物だけで独立に検証できる | 反証 | 実行物の照合はできる。法則の検証には材料と結合の指定が要る |

### K80　操作の置換と線形性

[K8.0](../research/notes/k/k80.md)

| 番号 | 主張 | 結果 | 根拠 |
|---|---|---|---|
| K80-1 | 元の実装より使用量が少なければ常に安全 | 反証 | 証明 `leakFails` |
| K80-2 | 新旧の使用量は完全に一致する必要がある | 反証 | 証明 `compareExact`。再利用可能な成分は差を許す |
| K80-3 | 申告していない捕捉を自由に追加できる | 反証 | 証明 `hidden` |
| K80-4 | 操作ごとの照合を多段の結合に使える | 成立 | 証明 `lift`、`chainOK` |
| K80-5 | 操作の展開と項の置換は交換できる | 条件付き | 証明 `square`。操作が項変数を含まない場合 |
| K80-6 | 型付きの置換だけで資源も保存される | 反証 | 反例。同一変数に二列を代入する行列 |
| K80-7 | 消去後の実行成分だけを見れば十分 | 反証 | 反例。消える線形成分の二重使用 |
| K80-8 | 展開した木だけ検査すれば公開部品も正しい | 反証 | 証明 `unsafeBefore` |
| K80-9 | 資源の保存と意味の保存は同じ | 反証 | 双方向に反例 |
| K80-10 | 全枝の検査から実行の成功が従う | 反証 | ハンドラの停止や応答の欠落は別に扱う |

### K76 と K7.4　小さな核と仕様の書き方

[K7.6](../research/notes/k/k76.md)・[K7.4](../research/notes/k/k74.md)

| 番号 | 主張 | 結果 | 根拠 |
|---|---|---|---|
| K76-1 | 要求と応答の木を、プログラムの共通の模型にできる | 成立 | 証明。bind の結合律と実行保存 |
| K76-2 | 証明付きの変換を合成できる | 成立 | 証明 `Pass`。仕様の宣言と名前解決は別 |
| K76-3 | 実行系から最弱事前条件を導ける | 条件付き | 証明 `wpExact`、`weakest`。固定した実行系の有限計算 |
| K76-4 | 区画ごとの持分で所有権を扱える | 条件付き | 証明 `noClone`、`recover`。発行元の正当性は別 |
| K76-5 | 新しい様相型が必要 | 未決着 | 既存の上下限と等価な整理に留め、導入は保留 `sameTest` |
| K76-6 | 弱めた保証は、強い保証に戻せる | 反証 | 証明 `noUpgrade`。公開した保証は合成で維持できる `product` |
| K76-7 | 値と計算を分ける設計が必要 | 条件付き | 取得時点の反例。完全な偏極論理は未検証 |
| K7.4a〜e | プログラム・仕様・証明・交換を普通の型として書ける | 条件付き | 純粋な小例は K7 で検査。状態を持つ場合は Lean の模型 |

### K45D　部品の差し替えと再利用

[K4.5d](../research/notes/k/k45d.md)

| 番号 | 主張 | 結果 | 根拠 |
|---|---|---|---|
| K45D-1 | 型が同じなら前の実装の木を使える | 反証 | 証明 `staleDenied`。研究用の経路での反例 |
| K45D-2 | 個々に合格すれば組み合わせても合格する | 反証 | 実験 |
| K45D-3 | 同じコードなら以前の結果型も使える | 反証 | 実験 |
| K45D-4 | 簡約の上限を増やしても成功は維持される | 反証 | 実験。上限1で成功、2で失敗、3で成功 |

## R4-H　論理核の再検討

検証の順序(`docs/history.md`)

| 番号 | 主張または問い | 結果 | 根拠 | 後の更新 |
|---|---|---|---|---|
| R4-H1 | 型を計算して見えた外形から共有を判定できる | 成立 | 証明 `equivalent`、`invariant`。[詳細](../research/notes/topics/r4-h1-sharing.md) | K2 の共有判定 |
| R4-H2 | 等価な型と、契約に合う具体化で能力が保たれる | 条件付き | 証明 `Allowed.sub`。等価な型は双方向、具体化は一方向のみ `strict`。[詳細](../research/notes/topics/r4-h2-capabilities.md) | |
| R4-H3 | 使用量を代数で扱える | 条件付き | [K1](../research/notes/k/k1.md)、[K1b](../research/notes/k/k1b.md)、[K1c](../research/notes/k/k1cde.md)。多重集合との一般対応は未検証 | |
| R4-H4 | 線形変数への型の参照と消費を分けられる | 条件付き | [K1b](../research/notes/k/k1b.md)。純粋な添字の範囲 | |
| R4-H5 | 最小の Π 断片で置換と型保存が成り立つ | 条件付き | 証明 `Has.subst`、`beta`。K2(タグ `archive/before-release` の `docs/k2.md`)、K3(タグ `archive/before-release` の `docs/k3.md`)。直接のラムダ適用の簡約 | [UK3 の簡約](kernel/uk3-reduction.md) で多段・全構文へ拡張 |
| R4-H6 | Σ を統合できる | 条件付き | この番号での判定記録はない。[UK3](kernel/uk3.md) の `preserve` が対の一段簡約での型保存を示す | [UK3 の簡約](kernel/uk3-reduction.md) |
| R4-H7 | 消去と評価が対応する | 条件付き | K2(タグ `archive/before-release` の `docs/k2.md`) の `compileSound`、[K3e](../research/notes/k/k3-head.md) の有限回の弱頭簡約 | [UK4](kernel/uk4.md) |
| R4-H8 | 自動判定と明示証拠の境界 | 未決着 | この番号での判定記録は見つからない | |
| R4-H9 | 検査費用と増分検証 | 未決着 | この番号での判定記録は見つからない。関連する計測は KB19、KB23〜26、増分検証は BL1〜4 | |

R4-H5〜H7 の結果は、番号ではなく内容が対応する後の文書から判断した。

## S-H　評価戦略と消去

[strategy.md](../research/notes/topics/strategy.md)

| 番号 | 主張 | 結果 | 根拠 |
|---|---|---|---|
| S-H1 | 使用量から実行成分を取り出す写像は計算と両立する | 成立 | 証明 `hom`、`projected` |
| S-H2 | 実行需要が零なら消去できる | 条件付き | 証明 `kernel`、`support`。変数参照について |
| S-H3 | 検査と評価戦略を分離できる | 成立 | 証明 `sameName`。試作 |
| S-H4 | 両戦略で同一の計画を使える | 反証 | 旧 Plan では反例 `collision`。引数の位置を残す Tree なら生成できる `both` |
| S-H5 | 値呼びでも消去ラムダを正しく扱える | 条件付き | 証明 `waits`、`dummyUnused`。K3e の例を解消 |
| S-H6 | 型付けと使用量の判断を分離できる | 条件付き | 証明 `splitScan`、`splitCheck`。引数モードの受け渡しが条件 |
| S-H7 | 消去で意味が保たれる | 条件付き | 部分検証。全導出についての補題は未証明 |
| S-H8 | 検査済みの項は正規化する | 条件付き | 証明 `normal`。単純な型の形を付けられる断片の弱頭正規化 |
| S-H9 | 抽象機械の実行で需要が保たれる | 条件付き | 部分検証。環境から値を読み続ける機械は未証明 |

## M0-H　最初の論理核

H01〜H05 は Python の有限模型による実験である。

| 番号 | 主張または問い | 結果 | 根拠 | 後の更新 |
|---|---|---|---|---|
| M0-H01 | 型で長さを二度参照すると、バッファを二度使ったことになる | 反証 | 実験。型の参照と値の移動は別に数える。可変メモリの読み取りは型に入れない | R4-H4 |
| M0-H02 | 読み取った値に依存する結果を、継続でも依存対でも渡せる | 条件付き | 実験18件一致。固定した型の結果を返す用途 | |
| M0-H03 | 引数が自由なら、関数自身も二度呼べる | 反証 | 実験27件。消去前に捕捉の契約を伝える必要がある | K2c(タグ `archive/before-release` の `docs/k2.md`) |
| M0-H04 | 同じ命題の証明を同一視して使用を数えてよい | 反証 | 実験15列。束縛ごとに数える | |
| M0-H05 | 展開した本体の変更だけを見れば再利用できる | 反証 | 実験576組。誤った再利用81件。公開設定も依存に含める | BL1〜4 |
| M0-H06 | 簡約後も同じ呼び出し契約で使える | 成立 | 当初の核では反例 | M0.35d(タグ `archive/before-release` の `docs/m0.md`) で修正済み |
| M0-H07 | 置換で消費する束縛は変わらない | 条件付き | 実験。特定の値のみ | [UK3 の置換](kernel/uk3-substitution.md) |
| M0-H08 | 同じ型を違う形で書いても判定が揃う | 成立 | 当初の核では反例 | M0.35a(タグ `archive/before-release` の `docs/m0.md`) で修正済み |
| M0-H09 | 証拠を替えても実行結果は変わらない | 条件付き | 証明 `same_projection`。二つの例のみ | K2e(タグ `archive/before-release` の `docs/k2.md`) |
| M0-H10 | 番地と権限を対で扱える | 条件付き | 実験。権限の二重発行は防げない | 発行元の保証は Yuta.Term.5h でも前提 |
| M0-H11 | ラムダの規則だけで呼び出し契約を制限できる | 条件付き | 実験。変数や適用式では失敗 | M0.35d(タグ `archive/before-release` の `docs/m0.md`) |
| M0-H12 | 制限を明示すれば簡約で型が保たれる | 条件付き | 項の中に関数を足す方法は反例。別の証拠は作り直せば成立 `no_promotion` | M0.35d(タグ `archive/before-release` の `docs/m0.md`) |
| M0-H13 | 型の先頭を簡約すれば M0-H08 の判定が揃う | 条件付き | 実験。簡約の前に引数の検査が必要 | M0.35a(タグ `archive/before-release` の `docs/m0.md`) で採用 |
| M0-H14 | 依存対と高階関数でも契約を制限できる | 条件付き | 実験。対の成分は可。高階の引数の内側は拒否 | M0.35d(タグ `archive/before-release` の `docs/m0.md`) で対への直接格納を受理 |
| M0-H15 | 型の同一性が保つべき条件を列挙できる | 成立 | 証明 `aligned_policy`、`aligned_binder`、`aligned_argument`。36組一致 | |
| M0-H16 | 型引数を具体化しても形成の判定は変わらない | 成立 | 当初の核では Prop を渡す反例 | M0.35b(タグ `archive/before-release` の `docs/m0.md`) で修正。試作 |
| M0-H17 | 数学の仮定は自由に二度使える | 成立 | 当初の核では拒否。規則 Facts で受理 | M0.35c(タグ `archive/before-release` の `docs/m0.md`) で採用 |
| M0-H18 | 線形な入力を証明に変えて複製できない | 成立 | 実験。消去成分の捕捉検査を外すと複製できる | M0.35c(タグ `archive/before-release` の `docs/m0.md`) |
| M0-H19 | 実行時の使用回数だけから現在の判定を復元できる | 反証 | 証明 `runtime_insufficient` | |
| M0-H20 | 型の中で線形な値を眺めるだけなら使用量ゼロでよい | 反証 | 実験。一回限りの計算まで認めてしまう | R4-H4 |
| M0-H21 | 破棄と複製を別々に許す指定が必要 | 未決着 | 既存の指定では表せない `noImplicitAffine`。明示的な取消で代用できるため保留 | |

## CS11〜CS15　要求の意味論

[requirements.md](design/requirements.md) と `research/RequirementLaws.lean`

| 番号 | 主張 | 結果 | 根拠 |
|---|---|---|---|
| CS11 | 全環境での保証を、一つの選択に対する契約として書ける | 条件付き | 証明 `strengthen`。誰がいつ供給するかを別に持つ |
| CS12 | 時間と資源の条件を契約に書ける | 条件付き | 証明 `invariant`、`deadline`。所有の保存だけでは返却を保証しない |
| CS13 | 複数の実行を比べる性質も合成できる | 条件付き | 証明 `composePair`。個別に安全でも、秘密で使い分けると漏れる |
| CS14 | 意図に合う仕様の条件を書ける | 条件付き | 証明 `adequate`、`possible`。意図の自動獲得は扱わない |
| CS15 | 変換と状態の対応を合成できる | 条件付き | 証明 `thenMove`、`thenLive`。観測の包含だけでは結果のない変換が通る |

## CS17〜Z5　部品の境界、資源、統合

クラウドの記録から2026-12-25に統合した。元の文書は番号の範囲ごとに一つの問いを扱うので、ここでも中心の主張だけを載せる。証明の多くは数学の模型についてのもので、本体についての結果はその旨を書いた。全体の要約は [研究総覧](../research/notes/csz/README.md)、残る問いは [既存研究との重複と未解決点](../research/notes/csz/questions.md) にある。

| 番号 | 主張 | 結果 | 根拠と条件 |
|---|---|---|---|
| [CS17〜24](../research/notes/csz/construction/intervention.md) | 部品を交換して観測すれば、どの提供者を使ったかまで分かる | 反証 | 証明 `noOrigin`。局所の試験で足りる条件は `localToGlobal` |
| [CS25〜32](../research/notes/csz/construction/change-boundaries.md) | 独立に更新できる境界を、許す操作と保証から求められる | 条件付き | 証明 `split`、`autonomousCut`。各部品の責任の分け方は別に決める |
| [CS33〜40](../research/notes/csz/construction/protocol.md) | 将来の変更に備える最小の返答を求められる | 条件付き | 証明 `readyIff`、`least`。問い合わせ方法、送信側、許す仕様の範囲を固定する |
| [CS41〜48](../research/notes/csz/construction/semantic-type.md) | 前の検査を再利用しても、本体のリンクの結果は全再検査と一致する | 条件付き | 証明 `exactLink`。準備済みの同じ利用側に限る |
| [T1〜8](../research/notes/csz/resources/type-origins.md) | 依存、線形性、消去、資源を同じ形で合成して検査できる | 条件付き | 証明 `largestDomain`、`exactFits`。必要な入力はそれぞれ違い、共通の最小の公理は出ない |
| [U1〜3](../research/notes/csz/resources/usage-trace.md) | 使用量を集計してから置換しても、履歴を置換した結果と一致する | 条件付き | 証明 `exact`。分岐の相関を捨てた区間では近似になる |
| [U4](../research/notes/csz/resources/usage-trace.md) | 使用量だけで状態の安全性を検査できる | 反証 | 使用量が同じでも、返却と書き込みの順で合否が変わる |
| [V1〜8](../research/notes/csz/resources/obligations.md) | 線形な入力を一度使えば、その資源の義務は終わる | 反証 | 受け取って返すだけの関数。義務の保存は `conserved` |
| [W1〜8](../research/notes/csz/resources/future.md) | 型検査から、将来の資源の移譲を導ける | 条件付き | 証明 `fundamental`、`checked`。線形な束縛と消去の範囲。再利用には反例がある |
| [X1〜8](../research/notes/csz/resources/permissions.md) | 実装の本体から、公開する契約を一意に決められる | 反証 | 同じ恒等関数に四つの契約を付けられる |
| [Z2](../research/notes/csz/integration/z2.md) | 検査に要る情報と、実行に残す情報は同じである | 反証 | 配列の長さの申告値は検査にだけ要る |
| [Z3](../research/notes/csz/integration/z3.md) | 将来の観測から、最小の状態を構成できる | 条件付き | 証明 `distinguish`、`simulate`、`lower`。観測結果が一つに決まる場合。正答が複数あると最小のものがない例がある |
| [Z4](../research/notes/csz/integration/z4.md) | 合成から、同時置換を復元できる | 条件付き | 複数の出力を任意の組で配線し、一つずつ取り出せる場合。値を複製する権利は出ない |
| [Z5](../research/notes/csz/integration/z5.md) | Spec、Impl、Proof の三区分は数学的に必然である | 反証 | 一つの検証済み成果物にまとめても情報を保てる |
| [Z5補論](../research/notes/csz/integration/z5-type.md) | 仕様、実装、証明の関係を、依存型と項で表せる | 条件付き | 本体で証明 `introduce`、`obligations`。条件を型族として書ける場合 |
| [Z5補論](../research/notes/csz/integration/z5-type.md) | 期待する型を選び直すだけで、必要な保証をすべて検査できる | 反証 | 本体で証明 `resourceGap`。線形な使用と重複した使用で、型の合否がすべて同じになる |

## 載せていないもの

- **戻した模型**　UK より前の証明のうち、main に代わりがない6つ。中断、再送、取消、再開、進行性は `research/Recovery`、資源を分け合う部品の一般論と反例は `research/Frames` にある。新しい仮説ではないので番号は付けない。元のファイルはタグ `archive/before-proof-cleanup`。
- **番号や判定の表がない検討**　B1〜B5、ST、K1〜K7 の個別の実験など。[研究・開発索引](index.md) と [research の案内](../research/README.md) から探す。
- **クラウドに残っていた初期の記録と基礎研究**　cloud(タグ `archive/before-release` の `research/cloud/README.md`) と [foundations](../research/foundations/README.md) にある。現在の本体と照合していない。
