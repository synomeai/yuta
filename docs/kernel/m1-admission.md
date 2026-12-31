# M1-N2〜N4　何を受理するか

追記　[N5](m1-audit.md) で監査も含む入口 `accepts` を追加した。以下の `accept` は従来の監査を使う N4 の入口である。

**環境の監査が通った後は、型・資源・共有・捕捉をまとめて、燃料を指定せずに判定できる。** 新しい判定器を `Yuta.Decision.Total.acceptIn`、監査を含めた入口を `accept` とした。どちらも実験用で、既存の CLI と `Yuta.Term.Solution` は変更していない。

## N2　環境の正当性から宣言の型を復元する

[ValidEnvironment.lean](../../research/ValidEnvironment.lean) の `ValidEnv` は宣言の変数の範囲、先行する族に対する型付け、透過的なデータの登録と格納条件、大域定義の列を要求する。各大域定義はそれ以前の環境で型と本体を導出し、名前の新鮮さ、共有の根拠、捕捉する資源の再利用可能性と使用量を確認する。

`validSchema : ValidEnv d → Schema d` は監査を仮定しない。[ValidEnvironment.lean](../../research/ValidEnvironment.lean) の `auditSound` が既存の閉じた監査から `ValidEnv` を導く。逆向きは主張しない。監査には固定燃料があり、例えば大域定義の本体についても、宣言的な `Spends` から本体内部の全束縛の共有検査が成功するとは限らない。

[N1](m1-fuel-free.md) は環境の監査と `Schema` の両方を仮定した。`auditedSchema` は `d.audit true = .ok () → Schema d` を任意の環境で証明する。追加の証明を呼び出し側に求めず、再監査も行わない。

| Schema の条件 | 使った事実 |
|---|---|
| globalType | 監査が各大域型の宇宙を確認した時点の導出を、宣言を追加した環境に移す |
| indices、fields | 宣言時の依存する引数列を取り出し、先行する引数の代入が型を保つことを使う |
| result | 構築子の実引数から同時代入を作り、宣言された結果添字へ適用する |
| motive | 添字の変数列を正しい実引数として使い、Π 型で閉じる |
| arm | 再帰時に増える帰納法の仮定を含めて文脈を形成し、元の構築子引数の位置を保つ |
| target | 動機に添字列と対象を順に適用し、結果が宇宙に属することを示す |

[DeclarationInclusion.lean](../../research/DeclarationInclusion.lean) と [TelescopeDecision.lean](../../research/TelescopeDecision.lean) に証明を置いた。特に `growTyped` は再帰するフィールドとしないフィールドが混在する場合も扱う。空環境や列挙型に限る仮定はない。未解決の入力を許す `audit false` は対象外。

## N3　型付けと使用許可を分けてから合わせる

[EnvironmentAdmission.lean](../../research/EnvironmentAdmission.lean) の `Admits d q t` は次の条件の論理積である。

1. 環境が `ValidEnv d` を満たし、文脈と期待型が形成され、期待型で項の導出がある。
2. 文脈内の各束縛と期待型が共有条件を満たす。値を消費しない位置でも、型の中の束縛を検査する。
3. 項について使用量 u を導出でき、局所変数と大域宣言を合わせた各スロットで予算に収まる。

`Allow` は12構文について使用量を関係として記述する。適用と組では型の正規形から引数のモードを取り、引数の使用量に重みを掛ける。分岐ごとの使用量は既存の `charge` で集約する。族の検索・分岐レイアウト・使用量の代数は既存の核と共通であり、これらの定義自体の妥当性を独立に検証する定理ではない。

変換の根拠は共通の簡約先を表す `Join` で与える。`StableForm n` は `n` から到達できる項がすべて `n` に等しいことを表す。共有可能な形は命題 `Shareable` で定める。[AdmissionLayerTests.lean](../../research/AdmissionLayerTests.lean) は四つの判断から定義と構築子の型をたどり、登録した判定器や固定燃料への依存を検出する。これは定義の依存に関するテストで、ファイルの import 制限ではない。

`consequences` はこの判断から既存の `Judges` と `Spends`、`InBudget` を導く。逆向きには共有の検査が欠ける。N1 の `opaqueReuse` には型が付き予算にも収まるが、型変数だけでは再利用の根拠がなく `opaqueDenied` に抵触する。`captureDenied` は、繰り返し呼べる関数が外部の線形変数を使う例を排除する。

## N4　判定できる範囲

[Real.lean](../../Yuta/Kernel/Realization.lean) の `Real p` は実行できる計算と、各値 x について「結果が some x であることと p x が同値」という証明を持つ。関係の合成は中間値の存在で定義し、実行時は Option の bind で計算する。型の正規形の一意性には型の一意性と合流性を使った。使用量は型の推論と同じ1回の走査 `walk` で求める([説明](one-checker.md#1回の走査))。受理条件そのものに新検査器の実行結果は登場しない。

| 入口 | 証明したこと |
|---|---|
| `decideType ok g t a` | 受理と `Formed d g ∧ TypeOf d g a ∧ Judges d g t a` が同値 |
| `acceptIn ok q t` | 監査済みの環境で受理と `Admits d q t` が同値。監査証明 ok は実行時に消える |
| `accept d q t` | 受理と `d.audit true = .ok () ∧ Admits d q t` が同値。監査失敗だけから `¬ Admits` は導けない |
| `Yuta.Term.Request.check` | 全入力について同じ合否になるという主張には反例がある |

### 固定上限の反例

`deep 0 = Type₀` とし、`deep (n+1)` は `deep n` の外側に、値を消費しない Type₀ の引数を一つ取る Π 型を足す。深さによらず Type₁ に属し、資源を消費しない。一方、燃料 n の `Yuta.Term.infer` は内側へ n 回降りると、最後の Type₀ を検査する前に燃料が尽きる。

`everyLimit` は任意の自然数 n に対する反例を与える。`productionGap` はこれを UK-H17 後の `Yuta.Term.limit` に適用した。上限は 2⁴⁰ で、実際にその深さの項を生成する必要はない。証明が示すのは本番が成功を返せないことまでで、時間切れと意味上の拒否は区別する。型の比較に用いる `compute` の停止性とは別の問題である。

### 再現

`lake build Research` で N1〜N4 をビルドし、警告と主要定理の依存公理を確認する。[AdmissionTests.lean](../../research/AdmissionTests.lean) は期待値付き30件、外側と引数のモード各5種・呼出区分2種・本体5種の250件を比較する。さらに推論上限を1にした場合の unknown を検査する。確認対象には添字付きベクトルの再帰、空の型、大域定義、不正な環境、共有と捕捉、旧上限を超える項も含む。比較試験は全入力での互換性を保証しない。

今後、本番と接続するときに必要なのは、成功した本番の導出を `Admits` に移せるか、十分な上限のもとで逆方向を示せるかの検証である。実行時間とメモリの評価も残る。
