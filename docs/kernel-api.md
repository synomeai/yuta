# Kernel 公開 API 第1版　型付き要求と置換

> この文書で使うコマンド(`yuta-old`、`yuta-gen`)とファイルの一部は、以前の構文と一緒に 2026-12-25 に外した。タグ `archive/yuta-old` で読める。[外したものと代わり](removed-commands.md)

> この文書で使うファイルやコマンドの一部は、旧核と一緒に 2026-12-25 に外した。タグ `archive/old-kernel` で読める。[外したものと失われた機能](removed-commands.md)

[KB 設計](kb-boundaries.md) ／ [KB1〜19](kb-results.md) ／ [KB20〜26](kb20-26.md) ／ 実行例(`Tests/KernelAPI.lean`)

## 対象

Lean から `import YutaCheck.Kernel` で利用する。公開名は `YutaKernel`。この版の対象は YutaCore.Term の項、期待型、文脈、型付き置換。既存の帰納族と case の専用 API、Rows の記号実行、未解決の探索変数、VM との意味保存はこの版に含めない。

`YutaCore/Requirement.lean` が数学的な対象と合成則を定義し、`YutaCheck/Kernel.lean` が判定する。両方とも YutaLink や研究用モジュールを import しない。提供元の選択、リビジョン、依存宣言、共有キー、全要求の網羅性は上位層が検査する。

## 一件の要求

`Requirement n` は長さ n の文脈 ctx と、その文脈での期待型 expected を持つ。構文を組み立てただけの段階では型の成立を仮定しない。候補なしでも checkRequirement で Formed を得られる。候補がある場合は check を直接使えばよい。成功時の Solution は候補 t と要求 q に依存し、計画 p と Accepted の証拠を返す。使用量は p.demand。同じ要求に対する別の候補への流用は型が一致しない限りできない。

~~~lean
import YutaCheck.Kernel
open YutaCore

def request : Requirement 0 := ⟨.nil, .univ 1⟩
#guard (YutaKernel.checkRequirement 8 request).isOk
#guard (YutaKernel.check 8 request (.univ 0)).isOk
#guard !(YutaKernel.check 8 request (.univ 1)).isOk
~~~

| 公開名 | 入力 | 成功結果 |
|---|---|---|
| checkContext | fuel、文脈 g | WellFormed と ValidCtx |
| scope | g と checkContext の成功証拠 | スロット数を保持する Interface |
| checkRequirement | fuel、要求 q | q.Formed |
| infer | fuel、g、項 t | 型 a と Typed g t a。線形使用量の確認は未実施 |
| convert | fuel、項 a、b | Join a b。両項の型の成立は別に確認する |
| check | fuel、q、t | q.Solution t。構造・使用量・消去を含む |
| checkSubstitution | fuel、入力 I、出力 O、置換 s | Component I O とその項列が s に等しい証拠 |

判定関数は Except で返す。失敗のうち unknown は簡約予算の枯渇などによる保留、rejected は提出候補の拒否。rejected .budget は線形資源の使用条件違反である。infer が成功しても check が .budget で拒否する例を試験に含めている。check_eq は証拠を除いた計画とエラーの両方が既存 YutaCheck.check に一致することを全入力で示す。

## 複数の要求と置換

互換性のため Interface と Component の名前空間は ModuleBoundary を維持した。Interface は形成済みの依存文脈。Component I O は I の下で O の各要求を埋める。項列は Sub O.n I.n で、O の各スロットに I の項を与える。型付き置換 TypedSub だけでは資源の共同使用を保証しないため、各像の Valid、使用計画、Safe と Supplied を併せて保持する。

- Requirement.specialize は期待型にも置換を適用する。specialize_formed は未解決の要求の適格性を保存する。
- Requirement.fill は検査済みの解を移す。項・型・計画の3つを同時に変換し、Component.fill で Accepted を得る。
- ident と chain は置換の恒等と合成。left_id、right_id、associative が成立する。
- Condition は追加の受理条件を表す述語族。Condition.pull は部分的な補完後の条件を返す。pull_chain と pull_ident は段階補完との一致を保証する。任意の条件の決定可能性は仮定しない。

`YutaLink/Link.lean` は入口と提供項の検査に check を使う。`YutaLink/Component.lean` の従来の certify は checkSubstitution に委譲し、失敗をリンク層のエラーに変換する。`YutaLang/Open.lean` では外部契約付きの項を Requirement.fill で構築する。公開インターフェースだけから提供元の監査結果は復元できないため、リンク時の Product は別に保持する。

## 検査

~~~sh
lake build YutaCoreTests YutaCheckTests YutaLinkTests Tests.Open Tests.Language Tests.Rows YutaLang.Thread
lake build YutaLangTests YutaRunTests YutaAuthorityTests yuta-old
python3 research/KB/run.py
python3 Tests/b62.py
~~~

KB の試作キャッシュは公開 check を利用する。キャッシュ、置換の配列保存、候補列挙を本体に導入する判断は別途行う。
