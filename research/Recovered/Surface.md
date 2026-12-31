# 受理・名前・状態の交換

比較基準は `beee8a86`。下表の先端はすべて旧実験のもの。旧版の反例は現行の不具合を意味しない。「保留」は未移植の資料を当時の依存関係ごと保存する。この16本はすべて履歴から再現できるため作業用の枝は外す。「整理可」は元の依存と測定記録を復元できる場合に参照を外せる、という判定。

## 現行定義で検査した成果

- [SurfaceScope.lean](SurfaceScope.lean) と [Certificate.lean](../../Yuta/Surface/Certificate.lean) で、穴のない署名において、表で見つかる族の**名前**だけが既知なら型付け済みの主語はスコープ内にあると示した。`entryScopeOfKnown` は既存の相互帰納法をそのまま使い、従来の `entryScope` は系にした。結論の型も主語として型付けできれば同じ推論をもう一度使える。穴を許すと定数 `h` で破れ、型の型付けを省くと β 簡約で消える引数に未宣言の定数と範囲外の変数を入れられる。
- [SurfaceProvider.lean](SurfaceProvider.lean) の `bodyOne` は、モジュール名が一意で、解決された提供元と局所名が同じなら、参照元や表記が異なっても `Meaning.body` は同じ宣言を選ぶことを示す。非修飾の同一表記なら局所名の一致は導ける（`plainOne`）。旧版の文を無条件に使うと、構文木では A の穴 x を埋める B に局所名 A.x も置けるため、同じ表記 A.x が A からは B の x、B からは B の A.x を選ぶ（`dotted`）。この反例は構文解析や受理を仮定しない。
- [SurfaceOwners.lean](SurfaceOwners.lean) の `ctors_iff_queries` は、数以外の同じ表記、重複のない候補列に対して、現行の `Name.ctors` の一致と、提供元を推論する問合せおよび各提供元を指定する問合せの全回答の一致を同値にする。どちらの条件を省いても反例がある。旧規則の「共通候補がある」は `[u], [u,v], [v]` で推論する側が替わる。適応的に次の問合せを変える場合も、各地点で旧規則と推論の成否が一致すれば `replay` が使える。この模型は提供元の選択までを扱う。
- [SurfaceExchange.lean](SurfaceExchange.lean) は [MachineResume.lean](MachineResume.lean) の射影と合成を再利用する。双方向の一歩のシミュレーション、移行可能性、前後の状態述語の保存から、非決定性があっても任意有限回の移行前後で履歴が一致する。中間状態は存在量化する。左右の述語の一方を保証しない場合、あるいは一つの中間状態に逆向きを要求する場合の反例を個別に検査した。さらに `Rekey.sameAnswers` は読み書きの全履歴で値が同じでも毎回鍵を変えられることを、現行の `viewSim` と `machines` から導く。

## 16本の判定

| exp/ 以下と先端 | 根拠・残課題 | 判定 |
|---|---|---|
| accept 1d3e5ae1 | 上記のスコープと反例2件を回収。提供元一意性を修飾名の条件付きで回収。旧 `Shown` のソース評価移送は現在の `Spec` と照合しきれていない。 | 保留 |
| component-specs a48fff5b | 生成96組のうち `equivalent` 45組中19組で片側しか通らない実装あり。比較時の同値性から個々の部品の移植可能性は従わない。旧 `Components/cases` の診断との切り分けを保持。 | 保留 |
| exchange-check 84f1431b | `route`、`through` と反例3件を回収。旧生成器の2回の成功が中間述語の一致を保証しない例は、抽象的な移行定理だけでは代替できない。 | 保留 |
| exchange-public-check 34c564d2 | 値を返す法則 `pick : B` だけを A から Z に変えると、旧判定を通っても `S.see` と `L.read` が変わる。検査対象から外れた関数を通る例を保持。 | 保留 |
| fewer-names-check d34ad5fe | 旧探索で場合分け後の仮定と逆向き書換えが使えなかった。旧64枝・左右32回の探索で約4.35倍という計測はその試作に限定される。現行で `shared` と `back` は成功し、逆に旧試作だけで通る `forth` は型不一致。 | 整理可 |
| filled-once-check bcec0000 | 穴ごとの単一充足は、複数実装にまたがる型の循環停止も部品の独立性も保証しない。旧検査812件中48件が上限。低水準リンクで重複部品の順序依存もある。 | 保留 |
| law-value-check 631e526d | 旧修正版では機械上の可視値の差は未発見でも表示項の index 欄が変わる。値を直接変える上の例と区別して保持。 | 保留 |
| library-spec 68585933 | 穴ゼロ・充足なしの2つでも旧 Spec だけが変更関数に同値証明を要求する。単純な区分廃止では失われる交換条件。99件と変形468件の比較記録を保持。 | 保留 |
| model-spec 05a0f2b9 | 鍵の反転を上記の全履歴の反例にした。元の Allocator の依存型付き鍵、任意の入れ子の読戻し、到達不能状態を除いた Queue の証明までは置き換えていない。 | 保留 |
| named-types-repair 10adad41 | 旧 `SkippedCall` で原文の評価が任意の段数で失敗しても受理される報告あり。名前解決と評価の関係、OneDeclaration の代入・複製の独立した証明は別途要照合。 | 保留 |
| one-filling-check 74e3930a | 別型の同名構築子 B を追加しただけで有効な反証実装を見失う。実行値は B のままで追加法則 `f == A` は破れる。比較の不完全性の例を保持。 | 保留 |
| outside-careful 1646196d | 入力片列ごとに成功する応答列が存在しても、実際に EOF を渡すと1片では失敗、2片では永久に Discard する Gate がある。現行 `Examples/Outside/Careful.yuta` の `finishes` は実際の `play` を明記済み。旧8反例の排除を未照合。 | 保留 |
| qualified-main f4182735 | 再帰パターンの `A.S` による拒否は現行で再現せず。型注釈を省いた引数が `A.next` を隠す例や重なるパターンを未照合。 | 保留 |
| qualified-tests 8ee56cb2 | 短縮時に自由名が局所変数に捕獲される。変換の冪等性だけでは防げない。現行の `Tests/Qualified.lean` に同系統の探索があり最小例は解消。別名展開の順序を含むケースは未照合。 | 保留 |
| reread-both 386af3e4 | 旧 `inAll` 成功時の元状態復帰は現行 `Reader.everywhere`、`Keeps.everywhere_` と `everywhereRestores` が扱う。関数での比較は `Reader.lean` の `equalAt` が未知引数を与えて再帰する。旧のエラー文・燃料ごとの同値性は主張しない。 | 整理可 |
| version-names-tests 0d039b12 | 提供元と整列の定理を回収。匿名引数の `fn(_:x) { x }` の誤受理は現行で `unknown type x`。表示名の新鮮性や評価移送などの独立した証明は未移植。 | 保留 |

## 検証範囲

`lake build research.Recovered.SurfaceProvider research.Recovered.SurfaceScope research.Recovered.SurfaceOwners research.Recovered.SurfaceExchange` で検証する。主要な公理依存は各ファイルの末尾付近に記録した。旧4ファイル（Accepted、Claims、Canonical、Decision）の合計946行のうち選択した主張を現行4ファイル629行と Certificate の差引6行で扱った。除外した主張、新たな主張も含むため差を証明の削減量に数えない。

現行 CLI の再試験は旧 `Library` を `Spec` に置き換え、旧版の実行結果とは分けた。修飾名の試験は `data N { Z; S(N); }` の再帰で `S(k)` と `A.S(k)` がともに入力 `S(Z)` で `Z`、未宣言の `B.S(k)` は拒否。捕獲の試験は `A.x = L`、`A.x' = H`、引数名 `x` で `(A.x, x')` と `(A.x, A.x')` が入力 L でともに `(L, H)`。旧無作為探索と速度の数値は各先端の報告値で、全件再実行していない。
