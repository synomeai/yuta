> 以下は要求番号を導入する前のレビュー記録。現在の [Review.yuta](scripts/world-requests/review/Review.yuta) では、応答に実際の番号を付けて当時の予測を再検査し、7件の等式の拒否を確認する。[Slow.yuta](scripts/world-requests/review/Slow.yuta) は引き続き適合する。現行版の再現には `python3 research/scripts/world-requests/check.py` を使う。

| 約束 | 判定 | 根拠（Consequences.yuta） |
|---|---|---|
| 1 成功前に読まない | 同名の OK が必要。どの試行への OK かは不明 | loads、Signed |
| 2 本人だけを読む | Name 単位で成立。同名の別人は表せない | loads |
| 3 他人の本文を返さない | 異名の Note は遮断。本文の実際の所有者は不明 | pages、private |
| 4 正しくログインすれば返る | OK・本人の Read・本人名義の Note が続けば成立 | success |

**現行の値だけで4件に反する実装は見つからなかった。** `conversation` は全履歴に Allowed を要求し、`Initial` と `Step` から `unique` が各接頭辞の Turn を一つに決める。途中で列が切れればその時点の Ask まで。正しい鍵の定義や応答が必ず来るという仮定はない。失敗後の Read、Load 待ちの二重 Read に続く Note、異名の Note は Denied と証明した。

**再ログイン時の盲点**　[Review.yuta](scripts/world-requests/review/Review.yuta) では検査用に応答元を付けた。Ann で鍵 A、鍵 B の順に Login し、最初の OK が届いて Read すると `Ask(Load(Ann))`。また Load 待ちに同名で再ログインし、再び Load 待ちになると、前回の本文 w がそのまま `Page(Ann,w)` になる。前回の Failed が新しい確認を消し、その後の OK が拒否される例もある。Protocol の Hear に移すと新旧の区別が消えるため、全実装で同じ結果になる。応答が常に直前の要求に対応するならこの問題は起きない。

最小の対策は Protocol の Check・Load と全 Answer に要求番号を持たせ、履歴内で再利用せず、rule で待機中の番号と照合すること。古い失敗でも待機を続ける場合は不一致時に待機を保つ。同名の別人を扱うなら Name を一意な利用者 ID にする。鍵と本文自体の正しさも求めるなら、別途、正解を定める関係で応答列を制約する。これらは入力の意味を変えるため原仕様には加えていない。

**値に現れない挙動**　[Slow.yuta](scripts/world-requests/review/Slow.yuta) の Impl と Proof は全法則に合格。拒否する Note でも、本文の A ごとに残りを二度、B なら一度たどる。素朴な評価で A が n 個なら末端は 2^n 回。返す Turn は同じなので private にも反しない。計算量まで制限するなら、Spec で評価コストを観測し、拒否時の追加コストに本文と独立な上限を置く。

検査は `Examples/Notes/{Protocol,Spec,Safety,Consequences,Run}.yuta` と `research/AllowedRequests/review/*.yuta` をまとめて yuta に渡し `checked`。同じ組の `run … -- observe 'A(A(End))'` で順に Ann の Load、同本文の Page、Denied 3件を確認した。
