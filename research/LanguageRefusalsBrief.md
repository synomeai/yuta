# yuta が断る規則を、理由で分ける(Codex への依頼)

sanami さんが承認した作業(2026-12-27)。表を作るまでが仕事で、コードは変えない。

1. 断る所を、文面の一覧からではなく受理の判定から集める: 核の規則(Yuta/Kernel/Spec/)、変換(Yuta/Surface/)、照合(Reread)、字句と構文、部品のつなぎ(Link、Check、Names)、compare/exchange/fill/run。同じ規則なら1行にまとめ、1つの文面が複数の規則を隠していれば分ける。
2. 理由を分ける。
   - 外すと矛盾する(反例か、根拠の定理を付ける)
   - 選んだ方針
   - 計算や探索の都合(合否に影響するか)
   - まだ作っていないだけ
   - 規約だけ
   分からないものは「根拠なし」と書き、一番上に出す。推測で「健全性のため」としない。
3. 「規約だけ」と「根拠なし」は、外すと消える場合分けの数で並べる。例を1つずつ許すのでなく、規則ごと消える一般の形を探す。外せるという主張は、反例探しを先にし、残ったものを証明する。
4. 断る表示で「間違い」と「未対応」を分ける案。文面ごとの場合分けでなく、断る理由の値(`Refusal`)が種類を持つ形で。

先に読むもの: docs/one-limits.md、limits/2026-12-27/(README.md、HANDOFF.md §5 と §8、recursion-design.md)、research/ResourcesPath.md と ResourcesSubstitution.md(UK-H70、H71: 破棄と複製の許否は置換だけからは決まらない)、research/Closure の `redundant`、fewer-cases/。
「残っている不要な制限」(LM.4)と同じ人が続けて行うのがよい。表の行と HANDOFF.md §8 の7つを対応させる。

変えないもの: 使い方の印の6つの名前(once/reuse/erase/ghost/index/copied)を減らす、推論する、名前を変える案は出さない。`Proof X : Queue for Chain` の `for` は後回し。
