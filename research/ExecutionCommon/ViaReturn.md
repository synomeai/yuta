# 一つの Walk から使用量と生成結果を取り出す

現行カーネルの `OneContext.Good D S t` は実行結果の型と使用量への写像、追加の値の型を
パラメータに持つ。既定値は `⟨Sparse, Sparse.den⟩` と `Unit` で、従来の `Paid` と同じ。
`Good.ans` と `Good.has` はこの選択に依存しない。

## 現行カーネル

現行の `Visit` は `Good` の追加の値に `Thunk (Output ...)` を指定した略記。
`Visit.reconstruct` は型付け情報と遅延コードから元の値が定義的に復元できることを示す。
親の規則が live を決める前にコードを組み立てられるよう、`Good.withPayload` は
使用量を調べずに値を保持する。参照カーネル向けの PlacedProjection は別実装のまま。

`Good.withResult a` は成功した使用量にだけ値を添える。
`withCode_attach` は、この時点で返る遅延コードが親の指定したものに一致することを示す。
任意の live について `Good.withResult_run` が次を保証する。

```lean
((g.withResult a).use live).run = (g.use live).run.map (fun s => (s,a))
```

`Checked.withCode` は `walkBoth` がすでに作った命令生成の Thunk を添える。
`WalkWith.walkBoth_usage` は第1成分が通常の walk の疎な使用量と一致することを、
型エラー・使用量エラーも含めて示す。証明では既存の `forgetWalk` を使う。
実行時に両方の walk を呼ぶ必要はない。

型付け規則は既存の walk に集約した。各子の使用量を合成するたびに
生成器を渡す旧 ViaReturn の再帰を削除し、走査結果を消費する境界でまとめる。
使用量だけから生成器を復元できるという主張はしない。例えば変数をそのまま
返す場合と反転して返す場合で使用量が同じでも戻り値の依存は異なる。

## 研究経路

参照カーネルには単相の Good がある。`check-static-release.sh` は現行の
Good の宣言と補題を同じソースから Shared 名前空間に読み込み、
`ViaReturn.plain` が既存のフィールドを移す。現行カーネルにはこの変換は不要。
研究用の WalkWith は環境と生成先を選べるため、コードを `Unit → α` として
運び、予算に通ったときだけ要求する。通常の CLI の経路は変えていない。

| 定理 | 保証 |
|---|---|
| projection, returning | 疎な使用量を保存し、有効な改名と消去導出の下で生成結果が BindingFlow の解釈に一致 |
| buy_eq, check_eq | 予算判定を含む Via と開いた項の検査結果が従来の Fused に一致 |
| entry_eq | 任意の生成先とキャッシュで成功・失敗を含む生成結果が一致 |
| open_eq, cached, allRules | BindingRelease の開いた項と BindingFlow のコンパイル結果にそれぞれ一致 |
| parallel | WalkEmit の生成結果から任意の深さで安全な分割を選べる |
| order | UnifiedRelease の独立した実行状態で各列内の順序を守る同じイベント集合の実行結果が一致 |

最後の二つはそれぞれの生成先に対する既存の定理を適用する。
共有ヒープへの任意の並行書き込みやネイティブの並列実行は対象外。

## 検証

ビルド済みの参照カーネルを指定して `sh check-static-release.sh <checkout>` を実行する。
ViaReturnTests は全モードのペア、依存代入、捕捉、再帰、開いた項、拒否例と
分割深さ 0・1・2・8 での列数 1・2・4・4 を検査する。
